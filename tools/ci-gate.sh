#!/usr/bin/env bash
# CI gate (.claude/rules/gate.md): the full gate on GitHub for the committed HEAD. Pushes it to
# ci/<unit>, waits for that commit's gate run, and is green only when every shard job of
# tools/gate.sh completed with conclusion success (a missing, skipped, cancelled or timed-out job
# is red). Prints the commit, its tree, each job's conclusion + wall-clock and the fan-out time;
# deletes the branch when green, and only while it still names the tested commit. Never pushes
# main. Before the push: every completed run of the weekly fuzz campaign on main that did not succeed
# holds a ruling row in tests/fuzz/RUNS.tsv (`fuzz_watch`), else nothing is pushed.
# Usage: tools/ci-gate.sh <unit>. rc 0 = green, 1 = red (branch kept) or an unruled red campaign, 2 =
# no run to judge, an unreadable campaign list or ledger, or an invalid call.
set -uo pipefail

# Shards (arguments) without exactly one job `gate (<shard>)` of conclusion success in a
# `gh run view --json jobs` document (stdin-free: the document is $1). Probed with fixtures.
ci_missing() {
    local doc="$1"
    shift
    jq -r --args '
        . as $run | $ARGS.positional[]
        | . as $s | [$run.jobs[] | select(.name == "gate (\($s))" and .conclusion == "success")]
        | if length == 1 then empty else $s end' "$@" <<<"$doc"
}

# Waits for run $1 to complete by status polls (at most CI_GATE_POLLS × CI_GATE_RETRY_SLEEP s):
# `gh run watch` can return while the run still goes (an API error mid-watch; five early returns
# once judged a running gate red). Prints 0 = completed (ci_missing then judges its jobs), 1 = still
# incomplete (its unfinished jobs fail ci_missing: fail closed).
watch_run() {
    local id="$1" status=unread
    for _ in $(seq "${CI_GATE_POLLS:-480}"); do
        status="$(gh run view "$id" --json status --jq .status)" || status=unreadable
        if [[ "$status" == completed ]]; then
            printf '0\n'
            return
        fi
        sleep "${CI_GATE_RETRY_SLEEP:-15}"
    done
    printf 'ci-gate: run %s %s after the last poll\n' "$id" "$status" >&2
    printf '1\n'
}

# The runs of the weekly campaign (.github/workflows/fuzz.yml: schedule + dispatch, from main alone)
# that need a ruling: $1 = the run list as `gh api --paginate` prints it (its pages' JSON objects in a
# row; stdin-free: probed with fixtures), $2 = the ledger (run id, conclusion, ruling). Prints one line
# per completed run on main that did not succeed and has no row of the same conclusion. No complete
# run list (no page, a page without its runs or count, fewer runs than the count) or a ledger row
# outside its format = jq's error (exit ≠ 0: no verdict).
fuzz_unrecorded() {
    jq -r -s --rawfile ledger "$2" '
        if length == 0 or any(.[]; (.workflow_runs | type) != "array" or (.total_count | type) != "number")
        then error("no fuzz.yml run list") else . end
        | [.[].workflow_runs[]] as $runs
        | if ($runs | length) < .[0].total_count
          then error("the run list holds \($runs | length) of \(.[0].total_count) runs") else . end
        | ($ledger | split("\n") | map(select(test("^(#|$)") | not))
            | map(if test("^[0-9]+\t[a-z_]+\t[^\t]+$") then split("\t") | {key: .[0], value: .[1]}
                  else error("tests/fuzz/RUNS.tsv: a row outside its format: \(.)") end)
            | from_entries) as $known
        | $runs[]
        | select(.head_branch == "main" and .status == "completed" and .conclusion != "success")
        | select($known[.id | tostring] != .conclusion)
        | "\(.id) \(.conclusion) \(.event) \(.created_at) \(.head_sha[0:7])"' <<<"$1"
}

# fuzz_unrecorded over GitHub's list (5 tries over transient errors): rc 0 = every red campaign
# ruled, 1 = one without a row (named), 2 = the list or the ledger unreadable (no verdict: never
# clean).
fuzz_watch() {
    local doc="" missing _
    for _ in 1 2 3 4 5; do
        doc="$(gh api --paginate "repos/{owner}/{repo}/actions/workflows/fuzz.yml/runs?branch=main&per_page=100")" && break
        doc=""
        sleep "${CI_GATE_RETRY_SLEEP:-10}"
    done
    if ! missing="$(fuzz_unrecorded "$doc" tests/fuzz/RUNS.tsv)"; then
        printf 'ci-gate: the fuzz.yml run list or tests/fuzz/RUNS.tsv is unreadable; no verdict on the weekly campaigns\n' >&2
        return 2
    fi
    [[ -z $missing ]] && return 0
    printf 'ci-gate: red fuzz.yml campaigns on main without a ruling in tests/fuzz/RUNS.tsv (their inputs: gh run download <id> -n fuzz-<target>; pin + fix them: .claude/rules/fuzz.md):\n%s\n' \
        "$missing" >&2
    return 1
}

main() {
    root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
    cd -- "$root" || exit 2
    [[ $# -eq 1 && "$1" =~ ^[A-Za-z0-9._-]+$ ]] || {
        printf 'usage: tools/ci-gate.sh <unit>   (unit = [A-Za-z0-9._-]+)\n' >&2
        exit 2
    }
    branch="ci/$1"
    # CI checks out the commit alone: an uncommitted edit would go untested yet look tested.
    if [[ -n "$(git status --porcelain)" ]]; then
        printf 'ci-gate: uncommitted changes; commit (or amend) first\n' >&2
        exit 2
    fi
    sha="$(git rev-parse HEAD)" || exit 2
    tree="$(git rev-parse 'HEAD^{tree}')" || exit 2
    mapfile -t shards < <(bash -c 'source tools/gate.sh; shard_names')
    [[ ${#shards[@]} -gt 0 ]] || {
        printf 'ci-gate: tools/gate.sh names no shard\n' >&2
        exit 2
    }
    # A red weekly campaign on main without a ruling stops every unit here (nothing pushed).
    fuzz_watch || exit $?
    git push -f -q origin "HEAD:refs/heads/$branch" || exit 2

    # GitHub's filtered run list can lag behind the run (listed unfiltered for minutes before a
    # branch or commit filter finds it): the recent runs are searched by commit + branch too.
    id=""
    for _ in $(seq 60); do
        id="$(gh run list -b "$branch" -c "$sha" -w gate -L 1 --json databaseId --jq '.[0].databaseId // empty')"
        [[ -z "$id" ]] && id="$(gh run list -L 50 --json databaseId,headSha,headBranch,workflowName |
            jq -r --arg s "$sha" --arg b "$branch" \
                '[.[] | select(.headSha == $s and .headBranch == $b and .workflowName == "gate")][0].databaseId // empty')"
        [[ -n "$id" ]] && break
        sleep 5
    done
    if [[ -z "$id" ]]; then
        printf 'ci-gate: no gate run for %s on %s within 5 min\n' "${sha:0:7}" "$branch" >&2
        exit 2
    fi
    printf 'ci-gate: run %s · commit %s · tree %s\n' "$id" "${sha:0:7}" "$tree"

    watch_rc="$(watch_run "$id")"
    jobs="$(gh run view "$id" --json headSha,conclusion,jobs)" || {
        printf 'ci-gate: run %s unreadable\n' "$id" >&2
        exit 2
    }
    jq -r '
        def secs: if .completedAt and .startedAt then ((.completedAt | fromdate) - (.startedAt | fromdate) | tostring) + "s" else "?" end;
        (.jobs[] | "\(.name) \(.conclusion // .status) \(secs)"),
        ([.jobs[] | select(.name | startswith("gate")) | select(.completedAt and .startedAt)] |
            if length > 0 then "gate fan-out \((map(.completedAt | fromdate) | max) - (map(.startedAt | fromdate) | min))s" else empty end)' <<<"$jobs"
    missing="$(ci_missing "$jobs" "${shards[@]}")"
    head_sha="$(jq -r .headSha <<<"$jobs")"
    if [[ $watch_rc -ne 0 || -n "$missing" || "$head_sha" != "$sha" ]]; then
        printf 'ci-gate: run %s red (watch rc %d; shards without a successful job: %s; run commit %s); %s kept (gh run view %s --log-failed)\n' \
            "$id" "$watch_rc" "${missing//$'\n'/ }" "${head_sha:0:7}" "$branch" "$id" >&2
        exit 1
    fi
    if git push -q --force-with-lease="refs/heads/$branch:$sha" origin ":refs/heads/$branch"; then
        printf 'ci-gate: green; %s deleted\n' "$branch"
    else
        printf 'ci-gate: green, but %s was not deleted (it no longer names %s?)\n' "$branch" "${sha:0:7}" >&2
    fi
}

# Sourcing exposes ci_missing, watch_run + fuzz_watch without pushing (tools/gate-probe.sh).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi

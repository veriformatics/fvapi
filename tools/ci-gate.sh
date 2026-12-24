#!/usr/bin/env bash
# CI gate (.claude/rules/gate.md): the full gate on GitHub for the committed HEAD. Pushes it to
# ci/<unit>, waits for that commit's gate + codeql runs, and is green only when every shard job of
# tools/gate.sh completed with conclusion success (a missing, skipped, cancelled or timed-out job
# is red), the codeql run succeeded and code scanning holds no open alert on ci/<unit>. Prints the
# commit, its tree, each job's conclusion + wall-clock and the fan-out time;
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

# Why code scanning is not clean: $1 = the codeql run's conclusion, $2 = the open-alert count on the
# branch. Nothing printed = clean. Probed with fixtures.
codeql_problem() {
    [[ "$1" == success ]] || printf 'codeql run %s\n' "${1:-unreadable}"
    [[ "$2" == 0 ]] || printf 'open code-scanning alerts: %s\n' "${2:-unreadable}"
}

# The id of workflow $1's run for commit $2 on branch $3, waiting up to 5 min for it to appear.
# GitHub's filtered run list can lag behind the run (listed unfiltered for minutes before a branch or
# commit filter finds it): the recent runs are searched by commit + branch too.
find_run() {
    local id="" _
    for _ in $(seq 60); do
        id="$(gh run list -b "$3" -c "$2" -w "$1" -L 1 --json databaseId --jq '.[0].databaseId // empty')"
        [[ -z "$id" ]] && id="$(gh run list -L 50 --json databaseId,headSha,headBranch,workflowName |
            jq -r --arg w "$1" --arg s "$2" --arg b "$3" \
                '[.[] | select(.headSha == $s and .headBranch == $b and .workflowName == $w)][0].databaseId // empty')"
        [[ -n "$id" ]] && break
        sleep 5
    done
    printf '%s' "$id"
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

    id="$(find_run gate "$sha" "$branch")"
    codeql_id="$(find_run codeql "$sha" "$branch")"
    if [[ -z "$id" || -z "$codeql_id" ]]; then
        printf 'ci-gate: no gate (%s) or codeql (%s) run for %s on %s within 5 min\n' \
            "${id:-none}" "${codeql_id:-none}" "${sha:0:7}" "$branch" >&2
        exit 2
    fi
    printf 'ci-gate: run %s · codeql run %s · commit %s · tree %s\n' "$id" "$codeql_id" \
        "${sha:0:7}" "$tree"

    watch_rc="$(watch_run "$id")"
    codeql_rc="$(watch_run "$codeql_id")"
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
    codeql="$(codeql_problem \
        "$([[ $codeql_rc -eq 0 ]] && gh run view "$codeql_id" --json conclusion --jq .conclusion)" \
        "$(gh api "repos/{owner}/{repo}/code-scanning/alerts?ref=refs/heads/$branch&state=open&per_page=100" --jq length)")"
    printf 'codeql: %s\n' "${codeql:-success, 0 open alerts}"
    if [[ $watch_rc -ne 0 || -n "$missing" || "$head_sha" != "$sha" || -n "$codeql" ]]; then
        printf 'ci-gate: run %s red (watch rc %d; shards without a successful job: %s; run commit %s; codeql: %s); %s kept (gh run view %s --log-failed)\n' \
            "$id" "$watch_rc" "${missing//$'\n'/ }" "${head_sha:0:7}" "${codeql//$'\n'/, }" \
            "$branch" "$id" >&2
        exit 1
    fi
    if git push -q --force-with-lease="refs/heads/$branch:$sha" origin ":refs/heads/$branch"; then
        printf 'ci-gate: green; %s deleted\n' "$branch"
    else
        printf 'ci-gate: green, but %s was not deleted (it no longer names %s?)\n' "$branch" "${sha:0:7}" >&2
    fi
}

# Sourcing exposes the functions above without pushing (tools/gate-probe.sh).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi

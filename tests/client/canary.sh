#!/usr/bin/env bash
# The false theorem that every kernel of a re-check has to refuse (contract U9 D6), as an export:
# False by True.intro. Prints what Fvapi/Client/canary.ndjson holds.
set -euo pipefail
cd -- "$(dirname -- "$0")/../.."
bin="$(lean --print-prefix)/bin"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cat > "$work/Canary.lean" <<'LEAN'
prelude
inductive True : Prop where
  | intro : True
inductive False : Prop
theorem fvapi.canary : True := True.intro
LEAN
cd "$work"
export PATH="$bin:$PATH"  # leanexport asks the `lean` of PATH where it lies: here no toolchain is chosen
lean -o Canary.olean Canary.lean
LEAN_PATH="$work" leanexport Canary -- False True fvapi.canary > good.ndjson
python3 -I - <<'PYTHON'
import json
lines = [json.loads(line) for line in open("good.ndjson")]
names = {0: ""}
for line in lines:
    if "in" in line and "str" in line:
        names[line["in"]] = (names[line["str"]["pre"]] + "." + line["str"]["str"]).lstrip(".")
false = next(place for place, name in names.items() if name == "False")
fresh = max(line["ie"] for line in lines if "ie" in line) + 1
for line in lines:
    if "thm" in line:
        print(json.dumps({"ie": fresh, "const": {"name": false, "us": []}}, sort_keys=True, separators=(",", ":")))
        line["thm"]["type"] = fresh
    print(json.dumps(line, sort_keys=True, separators=(",", ":")))
PYTHON

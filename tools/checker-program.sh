#!/usr/bin/env bash
# checker-program.sh PACKAGE MODULE CHECKER OUT: the program of an entry's checker (docs/contracts/U10-check.md B1) out of
# the entry's package as its archive has it + our own `main`, by the package's toolchain. PACKAGE stays as it is but for its
# build directory; its kit has to be this repository's.
set -euo pipefail
package="$(cd "$1" && pwd)" module="$2" checker="$3" out="$4"
top="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cmp "$package/FvapiKit.lean" "$top/FvapiKit.lean"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
# What our main needs of this repository, module by module.
seen=" " list=(Fvapi.Check.Main)
while ((${#list[@]})); do
  one="${list[0]}" list=("${list[@]:1}")
  [[ "$seen" == *" $one "* ]] && continue
  seen+="$one "
  file="${one//.//}.lean"
  mkdir -p "$work/$(dirname "$file")"
  cp "$top/$file" "$work/$file"
  while read -r next; do list+=("$next"); done < <(sed -n 's/^import \(Fvapi\.[A-Za-z0-9_.]*\)$/\1/p' "$top/$file")
done
name="$(sed -n 's/^name = "\(.*\)"$/\1/p' "$package/lakefile.toml" | head -1)"
cp "$package/lean-toolchain" "$work/"
printf 'import %s\nimport Fvapi.Check.Main\ndef main : IO UInt32 := Fvapi.Check.main %s\n' "$module" "$checker" >"$work/Program.lean"
cat >"$work/lakefile.toml" <<END
name = "program"

[[require]]
name = "$name"
path = "$package"

[[lean_lib]]
name = "Fvapi"

[[lean_exe]]
name = "program"
root = "Program"
END
(cd "$work" && lake build --quiet program)
install -m 0555 "$work/.lake/build/bin/program" "$out"

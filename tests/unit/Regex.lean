import tests.unit.Harness
import Fvapi.Verify.Regex

open Fvapi.Verify

def main : IO UInt32 := report [
    -- Replay's pure adapters: exit maps decide accept/reject; stderr only names mapped declines.
    check "regex: fixture anchors, exact capture, empty/space declines, per-line matching" fun _ =>
      Regex.search "^UNSUPPORTED:(.*)$" "noise\nUNSUPPORTED:x\n" == some "x" &&
        Regex.search "^UNSUPPORTED:(.*)$" "UNSUPPORTED:" == some "" &&
        Regex.search "^UNSUPPORTED:(.*)$" "UNSUPPORTED: \t" == some " \t" &&
        Regex.search "^UNSUPPORTED:(.*)$" "prefix UNSUPPORTED:x" == none,
    check "regex: lean4lean optional quote, ranges + greedy capture, crash literal" fun _ =>
      Regex.search "unknown constant '?([A-Za-z0-9_.']+)" "error: unknown constant 'Nat.missing" ==
        some "Nat.missing" &&
        Regex.search "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant Foo_2" ==
          some "Foo_2" &&
        Regex.search "deep recursion detected" "error: deep recursion detected" == some "",
    check "regex: quantified groups, negated classes, escaped literals + malformed subset" fun _ =>
      Regex.search "^(ab)+$" "abab" == some "ab" &&
        Regex.search "^([a-c]*[^0-9]?)\\.$" "abcx." == some "abcx" &&
        ["(", "[", "[z-a]", "(a)(b)", "*x", "a|b", "\\"].all fun s =>
          (Regex.compile s).toOption.isNone,
    check "regex G1: greedy tied parse gives the first star its repetitions" fun _ =>
      Regex.search "^a*(a*)$" "aaa" == some "",
    check "regex G1: nullable repeat captures its last empty iteration" fun _ =>
      Regex.search "^(a*)*$" "a" == some "",
    check "regex: repetition stays in its own atom, never re-enters an earlier piece" fun _ =>
      Regex.search "(a*b+)" "bab" == some "b" &&
        Regex.search "(b+a*)" "bab" == some "ba",
    check "regex G1: first line, leftmost start, longest whole span" fun _ =>
      Regex.search "^U:(.*)$" "noise\nU: \t\nU:named" == some " \t" &&
        Regex.search "U:([a-z]+)" "U:a U:longer" == some "a" &&
        Regex.search "a?(ab)?" "ab" == some "ab" &&
        Regex.search "^U:(.*)$" "U:\nU:named" == some "",
    check "regex Rescape: CR/TAB, literal escaped hyphen, inclusive equal range" fun _ =>
      Regex.search "^(\\r)$" "\r" == some "\r" &&
        Regex.search "^(\\t)$" "\t" == some "\t" &&
        Regex.search "^([a\\-z])$" "-" == some "-" &&
        Regex.search "^([a\\-z])$" "b" == none &&
        Regex.search "^([a-a])$" "a" == some "a" &&
        Regex.search "^([a-a])$" "b" == none &&
        Regex.search "^(\\n)$" "\n" == none,
    check "regex S6: plus needs one repetition" fun _ =>
      Regex.search "^(a+)$" "" == none && Regex.search "^(a+)$" "a" == some "a",
    check "regex S7/S10: terminal positive and negative classes compile and match" fun _ =>
      (Regex.compile "(x)[^a]").toOption.isSome &&
        Regex.search "(x)[^a]" "xb" == some "x" && Regex.search "(x)[^a]" "xa" == none &&
        (Regex.compile "(x)[a]").toOption.isSome &&
        Regex.search "(x)[a]" "xa" == some "x" && Regex.search "(x)[a]" "xb" == none,
    check "regex S17/S19: nullable closure is matched-empty, not absent" fun _ =>
      Regex.search "^a*a*(b?)$" "aa" == some "" &&
        Regex.search "a*a*a*a*(b?)$" "" == some "",
    check "regex S21/S22: last scalar and end boundary starts" fun _ =>
      Regex.search "(b)" "ab" == some "b" && Regex.search "(a*)$" "b" == some "" &&
        Regex.search "^(a*)$" "" == some ""]

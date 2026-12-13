import FvaRecheck.Identity

/-! The canary status cache (contract C9): one file per key (the run's identity + the canary's
sha256), holding a completed status (accept, reject, decline, crash; never a timeout or an
infrastructure end), written atomically. A malformed, partial, other-version or other-key entry
reads as a miss. Pins + canary files are checked every run, and coverage is recomputed from the
statuses: a hit skips the launch alone. -/

namespace FvaRecheck.Cache

/-- The entry format's version. -/
def version : Nat := 1

private def header (v : Nat) : String := s!"fvaRecheck canary cache {v}"

/-- A status's word. -/
def word : Status → String
  | .accept => "accept"
  | .reject => "reject"
  | .decline _ => "decline"
  | .crash => "crash"
  | .timeout => "timeout"

/-- A completed status: one a cache may hold. -/
def cacheable : Status → Bool
  | .timeout => false
  | _ => true

/-- The entry for `s` under `key` in format `v`: four header lines, then the decline detail's
UTF-8 bytes (their count on line 4). -/
def encodeWith (v : Nat) (key : String) (s : Status) : ByteArray :=
  let detail := match s with
    | .decline d => d
    | _ => ""
  (s!"{header v}\n{key}\n{word s}\n{detail.utf8ByteSize}\n").toUTF8 ++ detail.toUTF8

/-- The entry for `s` under `key`. -/
def encode (key : String) (s : Status) : ByteArray := encodeWith version key s

/-- The bytes before the first line feed + the rest. -/
private def line (b : ByteArray) (from_ : Nat) : Option (String × Nat) := do
  let mut i := from_
  while i < b.size && b[i]! != 10 do i := i + 1
  if i ≥ b.size then none
  else some (← String.fromUTF8? (b.extract from_ i), i + 1)

/-- The status `b` holds for `key`: `none` = a miss (malformed, partial, another version, another
key, or a status no cache holds). -/
def decode (key : String) (b : ByteArray) : Option Status := do
  let (h, i) ← line b 0
  let (k, i) ← line b i
  let (w, i) ← line b i
  let (n, i) ← line b i
  guard (h == header version && k == key)
  let n ← n.toNat?
  guard (b.size == i + n)
  let d ← String.fromUTF8? (b.extract i b.size)
  match w with
  | "accept" => guard (n == 0); pure .accept
  | "reject" => guard (n == 0); pure .reject
  | "crash" => guard (n == 0); pure .crash
  | "decline" => pure (.decline d)
  | _ => none

/-- The entry file of `key` in `dir`. -/
def path (dir : System.FilePath) (key : String) : System.FilePath := dir / key

/-- Write `bytes` to `p` atomically: a private temporary file in its directory, then a rename. -/
def writeAtomic (p : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let some dir := p.parent | throw (IO.userError s!"{p}: no directory")
  IO.FS.createDirAll dir
  let tmp := dir / s!".{p.fileName.getD "entry"}.{← IO.monoNanosNow}.tmp"
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp p

end FvaRecheck.Cache

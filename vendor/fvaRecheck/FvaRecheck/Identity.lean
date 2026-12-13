import FvaRecheck.Profile
import FvaRecheck.Sha256

/-! Run identity (contract C9 + v2.1): everything that decides a kernel's status on a given input,
encoded canonically and hashed. Every leaf is length-prefixed, every list counted, every variant
tagged ⇒ two prepared runs share an encoding only when every field agrees. The canary cache keys
on the identity + the canary's sha256; the bundle names it. -/

namespace FvaRecheck

/-- A canonical encoder: an append-only buffer. -/
structure Canon where
  buf : ByteArray := .empty

namespace Canon

/-- `n` as 8 big-endian bytes. -/
def u64 (c : Canon) (n : Nat) : Canon :=
  { buf := (List.range 8).foldl (fun b i => b.push ((n >>> (8 * (7 - i))) % 256).toUInt8) c.buf }

def bytes (c : Canon) (b : ByteArray) : Canon := { buf := (c.u64 b.size).buf ++ b }

def str (c : Canon) (s : String) : Canon := c.bytes s.toUTF8

def bl (c : Canon) (b : List UInt8) : Canon := c.bytes ⟨b.toArray⟩

def nat (c : Canon) (n : Nat) : Canon := c.str (toString n)

def list {α : Type} (f : Canon → α → Canon) (c : Canon) (xs : List α) : Canon :=
  xs.foldl f (c.u64 xs.length)

def opt {α : Type} (f : Canon → α → Canon) (c : Canon) : Option α → Canon
  | none => c.str "none"
  | some x => f (c.str "some") x

def pair (c : Canon) (p : String × String) : Canon := (c.str p.1).str p.2

def which (c : Canon) : Which → Canon
  | .out => c.str "out"
  | .err => c.str "err"

def select (c : Canon) : Select → Canon
  | .whole => c.str "whole"
  | .firstLine => c.str "firstLine"
  | .lastWith p m => opt bl ((c.str "lastWith").bl p) m

def test (c : Canon) : Test → Canon
  | .eq s sel lit => (((c.str "eq").which s).select sel).bl lit
  | .prefixAny s sel lits => list bl (((c.str "prefixAny").which s).select sel) lits
  | .digitsBetween s sel pre suf => ((((c.str "digitsBetween").which s).select sel).bl pre).bl suf
  | .complete s => (c.str "complete").which s
  | .regex s pat => ((c.str "regex").which s).str pat

def source (c : Canon) : Source → Canon
  | .none => c.str "none"
  | .select s sel => ((c.str "select").which s).select sel
  | .capture s pat => ((c.str "capture").which s).str pat

def detail (c : Canon) (d : Detail) : Canon := opt nat (opt str (c.source d.source) d.cutLast) d.cap

def yields (c : Canon) : Yield → Canon
  | .accept => c.str "accept"
  | .reject => c.str "reject"
  | .decline d => (c.str "decline").detail d
  | .crash => c.str "crash"

def rule (c : Canon) (r : Rule) : Canon :=
  (list test (list nat (c.str "rule") r.exits) r.tests).yields r.yields

def limits (c : Canon) (l : Limits) : Canon :=
  let c := opt nat ((c.str "limits").nat l.deadlineMs) l.graceMs
  let c := (c.nat l.asBytes).str (match l.stack with
    | .default => "default"
    | .unlimited => "unlimited")
  (((c.nat l.outputBytes).nat l.keepBytes).nat l.tmpBytes)

end Canon

/-- A launcher tool as identities record it. -/
structure ToolInfo where
  name : String
  path : String
  version : String
  sha256 : String
deriving Repr, DecidableEq, Inhabited

/-- What decides a kernel run's status on an input (C9): paths symbolic (`<sysroot>/…`,
`<stage>/export`, `<stage>/<id>.config`), so the identity holds across hosts + work dirs. -/
structure Prepared where
  runnerVersion : String
  sourceKey : String
  kernel : String
  lineage : String
  exe : String
  pins : List (String × String)
  argv : List String
  configBytes : Option ByteArray
  env : List (String × String)
  limits : Limits
  capture : Capture
  mode : Mode
  launcher : List ToolInfo
  rules : List Rule

instance : Inhabited Prepared := ⟨ { runnerVersion := "", sourceKey := "", kernel := "",
                                     lineage := "", exe := "", pins := [], argv := [],
                                     configBytes := none, env := [], limits := default,
                                     capture := .split, mode := .full, launcher := [],
                                     rules := [] }⟩

/-- A mode's name. -/
def Mode.name : Mode → String
  | .full => "full"
  | .nested => "nested"
  | .noNet => "noNet"
  | .off => "off"

/-- A capture's name. -/
def Capture.name : Capture → String
  | .split => "split"
  | .merged => "merged"

/-- The canonical encoding. -/
def Prepared.encode (p : Prepared) : ByteArray :=
  let c : Canon := {}
  let c := (((c.str "fvaRecheck-identity 1").str p.runnerVersion).str p.sourceKey).str p.kernel
  let c := ((c.str p.lineage).str p.exe)
  let c := Canon.list Canon.pair c p.pins
  let c := Canon.list Canon.str c p.argv
  let c := Canon.opt Canon.bytes c p.configBytes
  let c := Canon.list Canon.pair c p.env
  let c := ((c.limits p.limits).str p.capture.name).str p.mode.name
  let tool (c : Canon) (t : ToolInfo) := (((c.str t.name).str t.path).str t.version).str t.sha256
  let c := Canon.list tool
    c p.launcher
  (Canon.list Canon.rule c p.rules).buf

/-- The identity: sha256 of the canonical encoding. -/
def Prepared.identity (p : Prepared) : String := Sha256.hexDigest p.encode

/-- A canary cache key: the run's identity + the canary's sha256 (its name, the known pairs and
the work dir never enter it). -/
def cacheKey (identity canarySha : String) : String := identity ++ "-" ++ canarySha

end FvaRecheck

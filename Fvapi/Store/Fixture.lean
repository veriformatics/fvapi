import Fvapi.Store.Persistence

namespace Fvapi.Store

structure FixtureNode where
  path : String
  kind : NodeKind
  bytes : Bytes
  deriving Repr, DecidableEq

structure Acknowledgment where
  ticket : String
  generation : Nat
  deriving Repr, DecidableEq

private def temporaryComponent (name : String) : Bool :=
  match name.splitOn ".fvapi-tmp-" with
  | ["", id] => decide (Hex 32 id)
  | _ => false

/-- `/`-separated components by core `String.split` (its lemmas give
`String.intercalate "/" (pathParts s) = s`, which fixture uniqueness rests on; Legacy `splitOn` has
none); `N22Fixture.pathParts_splitOn` proves it equal to the former `splitOn "/"`. -/
def pathParts (path : String) : List String := (path.split '/').toList.map (·.copy)

/-- Only fixed controls, hash-addressed objects and owned temporary names cross this seam. -/
def fixturePath (path : String) : Bool :=
  match pathParts path with
  | [name] => name ∈ ["CURRENT", "LOCK", "records", "blobs", "tmp"] ||
      temporaryComponent name
  | ["tmp", name] => temporaryComponent name
  | [space, shard] => space ∈ ["records", "blobs"] && decide (Hex 2 shard)
  | [space, shard, name] => space ∈ ["records", "blobs"] && decide (Hex 2 shard) &&
      (decide (Hex 62 name) || temporaryComponent name)
  | _ => false

def objectPath (key : ObjectKey) : String :=
  let hex := key.digest.hex.toList
  let space := if key.space = .blob then "blobs" else "records"
  space ++ "/" ++ String.ofList (hex.take 2) ++ "/" ++ String.ofList (hex.drop 2)

private def pathParent (path : String) : String :=
  String.intercalate "/" (pathParts path).dropLast

private def pathName (path : String) : String := ((pathParts path).getLast?).getD ""

private def nodeId (nodes : List FixtureNode) (used : Nat) (path : String) : Option Nat :=
  ((nodes.zipIdx).find? (fun (node, _) => node.path == path)).map fun (_, index) => index + used + 2

/-- Import is a namespace construction, not recovery. Selected malformed bytes remain data. `used` =
the last identity the run has given: the root + its nodes take the next ones (E-A74). -/
def fixturePersistence (nodes : List FixtureNode) (used : Nat := 0) : Except Unit Persistence := do
  if ¬ (nodes.map FixtureNode.path).Nodup ∨ ¬ nodes.all (fun node => fixturePath node.path) then
    throw ()
  for (node, index) in nodes.zipIdx do
    let parent := pathParent node.path
    if parent ≠ "" ∧ ¬ (nodes.take index).any (fun candidate =>
        candidate.path == parent && candidate.kind == .directory) then throw ()
    if node.path = "LOCK" ∧ node.kind = .regular ∧ node.bytes ≠ .empty then throw ()
  let root := used + 1
  let parents : List Inode := [⟨0, 1, .directory, .empty⟩, ⟨root, 1, .directory, .empty⟩]
  let inodes := parents ++ (nodes.zipIdx).map fun (node, index) =>
    ⟨index + used + 2, 1, node.kind, node.bytes⟩
  let bindings : List Binding := [⟨0, "store", root⟩] ++ (nodes.map fun node =>
    ⟨(nodeId nodes used (pathParent node.path)).getD root, pathName node.path,
      (nodeId nodes used node.path).getD 0⟩)
  let image : Image := ⟨inodes, bindings⟩
  let directories := (inodes.filter fun inode => inode.kind == .directory).map fun inode =>
    DirectoryWindow.mk inode.id (bindings.filter fun binding => binding.parent == inode.id) []
  let selected := do
    let inode ← image.binding root "CURRENT"
    let node ← image.inode inode
    if node.kind ≠ .regular then none else do
      let control ← (decodeCurrent node.bytes).toOption
      let some (.record reference) := objectRefOf (field control "generation") | none
      some (Selector.mk inode ⟨reference.digest, reference.bytes⟩ (numberAt control "number"))
  let selector : SelectorWindow := ⟨selected.isSome, selected, none, false, true⟩
  return ⟨image, inodes.map (fun inode => ⟨inode.id, some inode, []⟩), directories,
    selector, root, 0, (nodeId nodes used "LOCK").getD 0⟩

/-- A path's node over first-match lookups (the image's, or the keyed model tables', SW-N22). -/
def imageNodeWith (inode : Nat → Option Inode) (binding : Nat → String → Option Nat) (root : Nat)
    (path : String) : Option Inode := do
  let id ← (path.splitOn "/").foldlM (fun parent component => do
    let node ← inode parent
    if node.kind ≠ .directory then none else binding parent component) root
  inode id

def sourceWith (inode : Nat → Option Inode) (binding : Nat → String → Option Nat) (root : Nat)
    (path : String) : SourceRead :=
  match imageNodeWith inode binding root path with
  | none => .missing
  | some inode => if inode.kind = .regular then .bytes inode.bytes else .wrongNode

def sourceFromImage (root : Nat) (image : Image) (path : String) : SourceRead :=
  sourceWith image.inode image.binding root path

/-- Namespace/digest is the lookup key. Recovery validates every acquired object afterward. -/
def observationsFromImage (root : Nat) (image : Image) : ObjectObservations :=
  fun key => sourceFromImage root image (objectPath key)

private def enumerate : Nat → Image → Nat → String → List FixtureNode
  | 0, _, _, _ => []
  | fuel + 1, image, parent, pathPrefix =>
    let children := (image.bindings.filter fun binding => binding.parent == parent).mergeSort
      (fun a b => a.name ≤ b.name)
    children.flatMap fun binding =>
      let path := if pathPrefix = "" then binding.name else pathPrefix ++ "/" ++ binding.name
      match image.inode binding.inode with
      | none => []
      | some inode =>
        if ¬ fixturePath path then [] else
        ⟨path, inode.kind, inode.bytes⟩ ::
          (if inode.kind = .directory then enumerate fuel image inode.id path else [])

def imageFixture (root : Nat) (image : Image) : List FixtureNode := enumerate 4 image root ""

end Fvapi.Store

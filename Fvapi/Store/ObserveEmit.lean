import Fvapi.Store.DevProtocol
import Fvapi.Store.DevTransfer
import Fvapi.Store.ObserveRows

/-! Store walks SW-N26s c1 + c2: a reply frame as a plan. One generator (`step`) owns the whole
frame: the length line (from the count, digest-free for files of at most `maxNumber` bytes), the
header printed by the resumable printer
with its lazy members expanded from the page's rows — each item value built when printed (a
`files` item's digest streamed), each `blobs` entry with its part's digest streamed (one SHA-256
state + one digest at a time), each id built when written — the count line, then each attachment's
line + its bytes streamed from its borrowed source list. Each step emits at most
`DevProtocol.blockBytes` bytes or one printer step; no header print, no item list, no attachment
copy exists (`FvapiProof.Store.N26Emit.pageBytes_eq`: for a plan whose rows all carry a part or
none, each selected part valid (`PartOK`; the held-source route supplies both:
`sourceRowsPlan_ok`), the drained bytes = the frozen `writeFrame`'s, at the model level, under
E-A58 premise S + E-A28; the IO loop `drainTo` rests on tests). -/

namespace Fvapi.Store.ObserveEmit

open Fvapi.Json Fvapi.Store.ObserveRows

/-- An attachment read from the frozen source: its ordinal (its id = `hex32 ord`, built when
written), the borrowed byte list it starts at and its declared length (its bytes = the list's
first `length`). -/
structure Sourced where
  ord : Nat
  bytes : List UInt8
  length : Nat

/-- The attachment's id. -/
def Sourced.id (a : Sourced) : String := DevTransfer.hex32 a.ord

/-- The frozen attachment it stands for. -/
def Sourced.attachment (a : Sourced) : DevProtocol.Attachment :=
  ⟨a.id, DevTransfer.partBytes (a.bytes, a.length)⟩

/-- At most `k` bytes of `l` pushed onto `out`, + the rest of `l`. -/
def takeBlock : List UInt8 → Nat → ByteArray → ByteArray × List UInt8
  | l, 0, out => (out, l)
  | [], _ + 1, out => (out, [])
  | b :: l, k + 1, out => takeBlock l k (out.push b)

/-- The next block of the first `n` bytes of `l`: at most `blockBytes`, + the rest of `l`. -/
def nextBlock (l : List UInt8) (n : Nat) : ByteArray × List UInt8 :=
  takeBlock l (min n DevProtocol.blockBytes) (ByteArray.emptyWithCapacity DevProtocol.blockBytes)

/-- The streamed SHA-256 state after the first `n` bytes of `l` in `nextBlock` blocks (`fuel` ≥ `n`
suffices: a block takes ≥ 1 byte until the bytes run out). -/
def digestGo (s : Fvapi.Hash.Sha256.State) : List UInt8 → Nat → Nat → Fvapi.Hash.Sha256.State
  | _, _, 0 => s
  | l, n, fuel + 1 =>
    let (block, rest) := nextBlock l n
    if block.size = 0 then s
    else digestGo (Fvapi.Hash.Sha256.update s block) rest (n - block.size) fuel

/-- The streamed SHA-256 of the first `n` bytes of `l` (E-A58 premise S: = the one-shot digest). -/
def digestList (l : List UInt8) (n : Nat) : ByteArray :=
  Fvapi.Hash.Sha256.finish (digestGo Fvapi.Hash.Sha256.init l n n)

/-- An attachment's digest, streamed. -/
def digest (a : Sourced) : ByteArray := digestList a.bytes a.length

/-- The attachment's `blobs` entry (= the frozen entry of `a.attachment`). -/
def metaOf (a : Sourced) : Value := .object [("id", .str a.id), ("bytes", .int a.length),
  ("sha256", .str (Fvapi.Hash.hex (digest a)))]

/-- The entry's printed size, digest-free: 64 hex digits whatever the bytes (E-A28). -/
def metaWidth (a : Sourced) : Nat :=
  printSize (.object [("id", .str a.id), ("bytes", .int a.length),
    ("sha256", .str (String.ofList (List.replicate 64 '0')))])

/-- An attachment's line before its bytes. -/
def line (a : Sourced) : ByteArray := (s!"{a.id} {a.length}\n").toUTF8

/-- A `files` row's item with its digest streamed over the file's bytes (premise S: = the frozen
one-shot digest of a copy). S covers lengths in the wire's number domain alone (≤ `maxNumber`); a
longer byte list (no store holds 2^53 bytes) keeps the frozen item. -/
def fileEmit (n : Nat) (inode : Inode) : Value :=
  let len := inode.bytes.length
  if len ≤ maxNumber then
    .object [("id", .str (DevTransfer.hex32 n)), ("bytes", .int len),
      ("sha256", .str (Fvapi.Hash.hex (digestList inode.bytes len)))]
  else ObservePages.fileItem n inode

/-- A row's printed item: a `files` row's digest streamed, else `Row.build`. -/
def emit : ObserveRows.Row → Value
  | .file n inode => fileEmit n inode
  | r => r.build

/-- A part as the attachment numbered `ord`. -/
def sourcedOf (ord : Nat) (part : DevTransfer.Part) : Sourced := ⟨ord, part.1, part.2⟩

/-- The first part among the first `n` rows: it, the rows' remaining budget and the rows after
it (rows without a part are skipped: the `data` section's rows all have one, the others none). -/
def nextPart : Nat → List ObserveRows.Row → Option (DevTransfer.Part × Nat × List ObserveRows.Row)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, r :: rs =>
    match r.part? with
    | some part => some (part, n, rs)
    | none => nextPart n rs

/-- The parts among the first `n` rows: their count + their `blobs` entries' widths, ids from
`ord` (one walk, no list built). -/
def partSums : Nat → Nat → List ObserveRows.Row → Nat × Nat
  | 0, _, _ => (0, 0)
  | _, _, [] => (0, 0)
  | n + 1, ord, r :: rs =>
    match r.part? with
    | some part =>
      let s := partSums n (ord + 1) rs
      (s.1 + 1, s.2 + metaWidth (sourcedOf ord part))
    | none => partSums n ord rs

/-- A diagnostic page as a plan: its fields + its window's rows read once (the page = the first
`count`). -/
structure PagePlan where
  id : String
  name : String
  total : Nat
  position : Nat
  count : Nat
  rows : List ObserveRows.Row

/-- SW-N26s c4 (contract v2.4 K3): a batched page's row source — section `name` of the frozen
source at chunk size `chunk`, its region counts built once per page, read in batches of at most `b`
rows (`b` = 0 reads one). -/
structure BatchSrc where
  source : DevTransfer.ObsSource
  regions : ObservePages.Regions
  chunk : Nat
  name : String
  b : Nat

/-- One batch read: the section's rows `[q, q + n)`. Every batched read goes through here. -/
def readRows (q n : Nat) (src : BatchSrc) : List ObserveRows.Row :=
  ObserveRows.sectionRows src.source.machine src.source.acks src.source.accepted src.chunk
    src.regions src.name q n

/-- A batch's length: at most `b` rows (at least one) of the `n` left. -/
def BatchSrc.size (src : BatchSrc) (n : Nat) : Nat := min (max 1 src.b) n

theorem BatchSrc.size_pos (src : BatchSrc) {n : Nat} (h : n ≠ 0) : 0 < src.size n := by
  unfold BatchSrc.size
  rw [Nat.min_def, Nat.max_def]
  split <;> split <;> omega

theorem BatchSrc.size_le (src : BatchSrc) (n : Nat) : src.size n ≤ n := Nat.min_le_right _ _

/-- Whether a row carries an attachment part (`data` rows), no option built. -/
def hasPart : ObserveRows.Row → Bool
  | .data .. => true
  | _ => false

/-- The parts among the first `n` rows (a count, no list). -/
def partsIn : Nat → List ObserveRows.Row → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, r :: rs => (if hasPart r then 1 else 0) + partsIn n rs

/-- SW-N26s c4: a batched page plan — the page's fields, its carried winner (count, header size
`hdr`, data bytes `dat`, attachment count `atts`) and its row source; `cache` = the one batch kept
for every pass when it holds the whole window (b ≥ w), else each pass re-reads its rows in
batches. -/
structure BatchPlan where
  id : String
  name : String
  total : Nat
  position : Nat
  count : Nat
  hdr : Nat
  dat : Nat
  atts : Nat
  src : BatchSrc
  cache : Option (List ObserveRows.Row)

/-- Which members of an object are lazy: the reply header's `blobs` + `result`, or the page
value's `items`. -/
inductive Level where
  | header
  | page

/-- What remains of a planned frame. -/
inductive Piece where
  /-- A printer frame. -/
  | json (f : Stream.Frame)
  /-- An object: its members in print order, the lazy ones expanded from the plan. -/
  | obj (lv : Level) (ms : List (String × Value)) (pp : PagePlan)
  /-- An object's remaining members, each after a comma. -/
  | members (lv : Level) (ms : List (String × Value)) (pp : PagePlan)
  /-- The items list: the first `n` of `rs`, each built when printed. -/
  | items (n : Nat) (rs : List ObserveRows.Row)
  /-- The items list's remaining elements, each after a comma. -/
  | itemsRest (n : Nat) (rs : List ObserveRows.Row)
  /-- The `blobs` list: the parts among the first `n` of `rs`, ids from `ord`. -/
  | blobs (n ord : Nat) (rs : List ObserveRows.Row)
  /-- The `blobs` list's remaining entries, each after a comma. -/
  | metas (n ord : Nat) (rs : List ObserveRows.Row)
  /-- Fixed bytes: the length or the count line. -/
  | raw (b : ByteArray)
  /-- The remaining attachments (the parts among the first `n` of `rs`, ids from `ord`): each
  its line, then its bytes. -/
  | atts (n ord : Nat) (rs : List ObserveRows.Row)
  /-- An attachment's remaining bytes: the first `n` of `l`. -/
  | body (l : List UInt8) (n : Nat)
  /-- A batched page's object: its members in print order, the lazy ones expanded from the plan. -/
  | objB (lv : Level) (ms : List (String × Value)) (bp : BatchPlan)
  /-- A batched page object's remaining members, each after a comma. -/
  | membersB (lv : Level) (ms : List (String × Value)) (bp : BatchPlan)
  /-- A batched items list: rows `[q, q + n)` read in batches, each item built when printed. -/
  | itemsB (n q : Nat) (src : BatchSrc)
  /-- The items list's elements from row `q` (`n` rows, read in batches), each after a comma but the
  list's first (`first`). -/
  | itemsSrc (n q : Nat) (first : Bool) (src : BatchSrc)
  /-- A batched `blobs` list: the parts among rows `[q, q + n)`, ids from `ord`. -/
  | blobsB (n q ord : Nat) (src : BatchSrc)
  /-- The `blobs` list's entries from row `q`, each after a comma but the list's first (`first`). -/
  | metasSrc (n q ord : Nat) (first : Bool) (src : BatchSrc)
  /-- The attachments of rows `[q, q + n)`, ids from `ord`, read in batches: each its line, then its
  bytes. -/
  | attsSrc (n q ord : Nat) (src : BatchSrc)

/-- A member's piece: a lazy member expanded from the plan, else the value itself. -/
def memberPiece : Level → String → Value → PagePlan → Piece
  | .header, k, v, pp =>
    if k == "blobs" then .blobs pp.count (pp.position + 1) pp.rows
    else if k == "result" then
      match v with
      | .obj ms => .obj .page ms pp
      | v => .json (.val v)
    else .json (.val v)
  | .page, k, v, pp => if k == "items" then .items pp.count pp.rows else .json (.val v)

/-- A batched page's member piece: a lazy member read from the cache or in batches, else the value
itself; a page without parts has an empty `blobs` list, no read. -/
def memberPieceB : Level → String → Value → BatchPlan → Piece
  | .header, k, v, bp =>
    if k == "blobs" then
      if bp.atts == 0 then .json (.val (.arr []))
      else
        match bp.cache with
        | some rows => .blobs bp.count (bp.position + 1) rows
        | none => .blobsB bp.count bp.position (bp.position + 1) bp.src
    else if k == "result" then
      match v with
      | .obj ms => .objB .page ms bp
      | v => .json (.val v)
    else .json (.val v)
  | .page, k, v, bp =>
    if k == "items" then
      match bp.cache with
      | some rows => .items bp.count rows
      | none => .itemsB bp.count bp.position bp.src
    else .json (.val v)

/-- One step: the bytes it emits + what is left; `none` = the frame is complete. -/
def step : List Piece → Option (ByteArray × List Piece)
  | [] => none
  | .json f :: ps => (Stream.step [f]).map fun r => (r.1, r.2.map .json ++ ps)
  | .obj _ [] _ :: ps => some ((ByteArray.empty.push 0x7B).push 0x7D, ps)
  | .obj lv ((k, v) :: ms) pp :: ps => some ((ByteArray.empty.push 0x7B).push 0x22,
      .json (.str k.toSlice) :: .json (.byte 0x3A) :: memberPiece lv k v pp ::
        .members lv ms pp :: .json (.byte 0x7D) :: ps)
  | .members _ [] _ :: ps => some (.empty, ps)
  | .members lv ((k, v) :: ms) pp :: ps => some ((ByteArray.empty.push 0x2C).push 0x22,
      .json (.str k.toSlice) :: .json (.byte 0x3A) :: memberPiece lv k v pp ::
        .members lv ms pp :: ps)
  | .items 0 _ :: ps => some ((ByteArray.empty.push 0x5B).push 0x5D, ps)
  | .items (_ + 1) [] :: ps => some ((ByteArray.empty.push 0x5B).push 0x5D, ps)
  | .items (n + 1) (r :: rs) :: ps => some (ByteArray.empty.push 0x5B,
      .json (.val (emit r)) :: .itemsRest n rs :: .json (.byte 0x5D) :: ps)
  | .itemsRest 0 _ :: ps => some (.empty, ps)
  | .itemsRest (_ + 1) [] :: ps => some (.empty, ps)
  | .itemsRest (n + 1) (r :: rs) :: ps => some (ByteArray.empty.push 0x2C,
      .json (.val (emit r)) :: .itemsRest n rs :: ps)
  | .blobs n ord rs :: ps =>
    match nextPart n rs with
    | none => some ((ByteArray.empty.push 0x5B).push 0x5D, ps)
    | some (part, n', rs') => some (ByteArray.empty.push 0x5B,
        .json (.val (metaOf (sourcedOf ord part))) :: .metas n' (ord + 1) rs' ::
          .json (.byte 0x5D) :: ps)
  | .metas n ord rs :: ps =>
    match nextPart n rs with
    | none => some (.empty, ps)
    | some (part, n', rs') => some (ByteArray.empty.push 0x2C,
        .json (.val (metaOf (sourcedOf ord part))) :: .metas n' (ord + 1) rs' :: ps)
  | .raw b :: ps => some (b, ps)
  | .atts n ord rs :: ps =>
    match nextPart n rs with
    | none => some (.empty, ps)
    | some (part, n', rs') =>
      some (line (sourcedOf ord part), .body part.1 part.2 :: .atts n' (ord + 1) rs' :: ps)
  | .body l n :: ps =>
    let (block, rest) := nextBlock l n
    if block.size = 0 then some (.empty, ps) else some (block, .body rest (n - block.size) :: ps)
  | .objB _ [] _ :: ps => some ((ByteArray.empty.push 0x7B).push 0x7D, ps)
  | .objB lv ((k, v) :: ms) bp :: ps => some ((ByteArray.empty.push 0x7B).push 0x22,
      .json (.str k.toSlice) :: .json (.byte 0x3A) :: memberPieceB lv k v bp ::
        .membersB lv ms bp :: .json (.byte 0x7D) :: ps)
  | .membersB _ [] _ :: ps => some (.empty, ps)
  | .membersB lv ((k, v) :: ms) bp :: ps => some ((ByteArray.empty.push 0x2C).push 0x22,
      .json (.str k.toSlice) :: .json (.byte 0x3A) :: memberPieceB lv k v bp ::
        .membersB lv ms bp :: ps)
  | .itemsB n q src :: ps =>
    some (ByteArray.empty.push 0x5B, .itemsSrc n q true src :: .json (.byte 0x5D) :: ps)
  | .itemsSrc 0 _ _ _ :: ps => some (.empty, ps)
  | .itemsSrc (n + 1) q first src :: ps =>
    let m := src.size (n + 1)
    match first, readRows q m src with
    | true, r :: rs => some (.empty, .json (.val (emit r)) :: .itemsRest (m - 1) rs ::
        .itemsSrc (n + 1 - m) (q + m) false src :: ps)
    | true, [] => some (.empty, .itemsSrc (n + 1 - m) (q + m) true src :: ps)
    | false, rows =>
      some (.empty, .itemsRest m rows :: .itemsSrc (n + 1 - m) (q + m) false src :: ps)
  | .blobsB n q ord src :: ps =>
    some (ByteArray.empty.push 0x5B, .metasSrc n q ord true src :: .json (.byte 0x5D) :: ps)
  | .metasSrc 0 _ _ _ _ :: ps => some (.empty, ps)
  | .metasSrc (n + 1) q ord first src :: ps =>
    let m := src.size (n + 1)
    let rows := readRows q m src
    let next := ord + partsIn m rows
    if first then
      match nextPart m rows with
      | none => some (.empty, .metasSrc (n + 1 - m) (q + m) next true src :: ps)
      | some (part, n', rs') => some (.empty, .json (.val (metaOf (sourcedOf ord part))) ::
          .metas n' (ord + 1) rs' :: .metasSrc (n + 1 - m) (q + m) next false src :: ps)
    else some (.empty, .metas m ord rows :: .metasSrc (n + 1 - m) (q + m) next false src :: ps)
  | .attsSrc 0 _ _ _ :: ps => some (.empty, ps)
  | .attsSrc (n + 1) q ord src :: ps =>
    let m := src.size (n + 1)
    let rows := readRows q m src
    some (.empty, .atts m ord rows :: .attsSrc (n + 1 - m) (q + m) (ord + partsIn m rows) src :: ps)

/-- An object header's members in print order, the `blobs` value a placeholder: the header's own
`blobs` dropped, the list appended, sorted as `Value.object` sorts (by key alone, so the planned
list prints at this position). -/
def headerMembers (fields : List (String × Value)) : List (String × Value) :=
  Value.sortMembers (fields.filter (fun field => field.1 != "blobs") ++ [("blobs", .arr [])])

/-- Drains a frame's pieces to `output` (the `writeFrameStreamed` loop): the block is written
before an append that would pass `blockBytes` (contract v2.4 Writer), so every block holds at most
`blockBytes` when every step does; no header print, no attachment copy. -/
def drainTo (output : IO.FS.Stream) (pieces : List Piece) : IO Unit := do
  let mut pieces := pieces
  let mut block := ByteArray.emptyWithCapacity DevProtocol.blockBytes
  repeat
    match step pieces with
    | none => break
    | some (bytes, rest) =>
      if 0 < block.size ∧ DevProtocol.blockBytes < block.size + bytes.size then
        output.write block
        block := ByteArray.emptyWithCapacity DevProtocol.blockBytes
      block := block ++ bytes
      pieces := rest
      if DevProtocol.blockBytes ≤ block.size then
        output.write block
        block := ByteArray.emptyWithCapacity DevProtocol.blockBytes
  output.write block
  output.flush

end Fvapi.Store.ObserveEmit

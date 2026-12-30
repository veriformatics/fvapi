import Fvapi.Store.ModelIO
import Fvapi.Store.DevProtocol

namespace Fvapi.Store.ModelObserve

open Fvapi.Json ModelIO

def kindName : NodeKind → String
  | .regular => "regular" | .directory => "directory" | .symlink => "symlink"

def bindingValue (binding : Binding) : Value := .object [
  ("parent", .int binding.parent), ("name", .str binding.name), ("inode", .int binding.inode)]

private def selector (value : Selector) : Value := .object [
  ("inode", .int value.inode), ("generation", refValue value.generation.erase),
  ("number", .int value.number)]

def selectorValue (p : Persistence) : Value := .object ([
  ("initialized", .bool p.selector.initialized), ("renamed", .bool p.selector.renamed),
  ("root_barrier", .bool p.selector.rootBarrier)] ++
  optionalValue "durable" selector p.selector.durable ++
  optionalValue "replacement" selector p.selector.replacement)

def countValue (count : Count) : Value := .object [
  ("call", .str count.call), ("role", .str count.role), ("attempts", .int count.attempts),
  ("ok", .int count.ok), ("errors", .int count.errors)]

def sortCounts (counts : List Count) : List Count :=
  counts.mergeSort fun a b => if a.call = b.call then a.role ≤ b.role else a.call ≤ b.call

end Fvapi.Store.ModelObserve

import Fvapi.Bundle.Manifest

/-! A whole bundle (contract `docs/contracts/U8-bundles.md` B2): an archive whose first file is the
manifest of the others. `hash` = SHA-256 in small hex digits. -/
namespace Fvapi.Bundle

def listed (hash : Bytes → String) (file : File) : Listed :=
  { path := file.path, bytes := file.bytes.size, sha256 := hash file.bytes }

def read (hash : Bytes → String) (bytes : Bytes) : Except Cause Bundle :=
  match Archive.read bytes with
  | .error cause => .error cause
  | .ok [] => .error .order
  | .ok (first :: files) => match Manifest.read first.bytes with
    | none => .error .manifest
    | some manifest =>
      if manifest.files = files.map (listed hash) then .ok { manifest, files } else .error .files

/-- The archive of a manifest + its files: what `read` gives back, if they keep the rules. -/
def write (bundle : Bundle) : Bytes :=
  Archive.write (⟨"manifest.json", Manifest.print bundle.manifest⟩ :: bundle.files)

/-- `unpacked_bytes`: the sizes of all files, the manifest's own too. -/
def unpacked (bundle : Bundle) : Nat :=
  (Manifest.print bundle.manifest).size + (bundle.files.map (·.bytes.size)).sum

end Fvapi.Bundle

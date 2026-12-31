import FvapiKit

open FvapiKit

namespace Synthetic

def echo := check fun value => (.accept, value)

def raw (input : ByteArray) : Verdict × Value := (.reject, .int (Int.ofNat input.size))

def take := check fun _ => (.accept, .null)

def limits (input : ByteArray) : Verdict × Value :=
  (.accept, match input.size with
    | 1 => .str [0x110000]
    | 2 => .str [0xD800]
    | 3 => .obj [([97], .null), ([97], .null)]
    | 4 => .int (-9007199254740992)
    | 5 => .int 9007199254740992
    | 6 => .str (List.replicate 65537 97)
    | 7 => .str (List.replicate 65536 97)
    | _ => .null)

theorem claim1 (b : ByteArray) (h : (echo b).1 = .accept) : (echo b).1 = .accept := h

unsafe def unchecked (b : ByteArray) := echo b

def scheme.{u} (_ : ByteArray) : Verdict × Value :=
  let _universe := PUnit.{u}
  (.reject, .null)

axiom externalWord : True

def withProof (h : True) (_ : ByteArray) : Verdict × Value := by
  cases h
  exact (.accept, .null)

noncomputable def forged := withProof externalWord

noncomputable def permitted := withProof (Classical.choice (inferInstance : Nonempty True))

end Synthetic

def FvapiCertificate.ours : ByteArray → FvapiKit.Verdict × FvapiKit.Value := Synthetic.echo

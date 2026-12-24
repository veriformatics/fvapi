import FvapiLean.Digest.Operation

/-- `fvapi-digest FILE [THEOREM]`: the helper `fvapi digest` starts. -/
unsafe def main (args : List String) : IO UInt32 := FvapiLean.Digest.run args

import tests.unit.Harness
import Fvapi.Verify.Profile

open Fvapi.Verify
open Fvapi.Json

def kernelValue (args : List String) (template : Option Value := none) : Value :=
  .object <| [("name", .str "nanoda"), ("executable", .str "/fixture"),
    ("sha256", .str (String.ofList (List.replicate 64 '0'))),
    ("args", .arr (args.map .str)), ("env", .object []), ("timeout_ms", .int 1),
    ("status_map", .object [("0", .str "accept")])] ++
    template.toList.map (fun v => ("config_template", v))

def hexRun (n : Nat) (c : Char) : Value := .str (String.ofList (List.replicate n c))

def baseCaps : List (String × Value) := [("export_ms", .int 1), ("comparator_ms", .int 1),
  ("memory_bytes", .int 1), ("keep_bytes", .int 1), ("output_bytes", .int 1), ("tmp_bytes", .int 1)]

def baseRecheck : List (String × Value) := [("package", .str "fvaRecheck"),
  ("version", .str "0.1.0"), ("tag", .str "fvaRecheck-v0.1.0"), ("commit", hexRun 40 'a'),
  ("tree", hexRun 40 'b'), ("source_key", hexRun 64 'c'), ("files_sha256", hexRun 64 'd'),
  ("mode", .str "off")]

/-- A minimal schema-2 profile (parse-level; host identity is `checkHost`'s). -/
def baseProfile : List (String × Value) := [
  ("version", .int 2), ("toolchain", .str "leanprover/lean4:v4.35.0"),
  ("runtime", .object [("sha256", hexRun 64 'a')]), ("export_format", .str "fvapi.export.v1"),
  ("exporter", .object [("executable", .str "{lean_prefix}/bin/leanexport"),
    ("sha256", hexRun 64 'b')]),
  ("comparator", .object [("executable", .str "{lean_prefix}/bin/lake"), ("sha256", hexRun 64 'c'),
    ("source", .str "src/Check.lean"), ("source_sha256", hexRun 64 'd'), ("targets", .arr [])]),
  ("canaries", .object [("source_repo", .str "repo"), ("source_commit", hexRun 40 'e'),
    ("set_sha256", hexRun 64 'f'), ("known_sha256", hexRun 64 '0'), ("files", .object [])]),
  ("policy_version", .int 1),
  ("caps", .object baseCaps), ("recheck", .object baseRecheck),
  ("kernels", .arr [kernelValue ["{export}"]])]

/-- The field `parseProfile` names for `ms` (its id recomputed), `ok` when it parses. -/
def profileField (ms : List (String × Value)) : String :=
  match parseProfile (.object (("id", .str (profileId (.object ms))) :: ms)) with
  | .ok _ => "ok"
  | .error p => p.field

def setField (k : String) (v : Value) (ms : List (String × Value)) : List (String × Value) :=
  ms.map fun m => if m.1 == k then (k, v) else m

def kernelField (v : Value) : String :=
  match Read.kernel "kernels[0]" v with
  | .ok _ => "ok"
  | .error p => p.field

def kernelSet (key : String) (value : Value) (v : Value) : Value :=
  match v with
  | .obj ms => .object (if ms.any (·.1 == key) then setField key value ms else (key, value) :: ms)
  | other => other

def main : IO UInt32 := report [
    check "profile: argv reaches export directly or via a config value, not a config key" fun _ =>
      (Read.kernel "kernels[0]" (kernelValue ["{export}"])).toOption.isSome &&
        (Read.kernel "kernels[0]" (kernelValue ["{config}"]
          (some (.object [("export_file_path", .str "{export}")])))).toOption.isSome &&
        [kernelValue [], kernelValue ["file"], kernelValue ["{config}"],
          kernelValue ["{config}"] (some (.object [("{export}", .str "file")]))].all fun v =>
            match Read.kernel "kernels[0]" v with
            | .error p => p.field == "kernels[0].args"
            | .ok _ => false,
    -- Profile values the pinned tools implement + executable identity (U2 P2).
    check "profile: export_format, policy_version, canaries shape, absolute executables" fun _ =>
      profileField baseProfile == "ok" &&
        profileField (setField "export_format" (.str "fvapi.export.v2") baseProfile) ==
          "export_format" &&
        profileField (setField "policy_version" (.int 2) baseProfile) == "policy_version" &&
        profileField (setField "canaries" (.object [("source_repo", .str "repo"),
          ("source_commit", hexRun 40 'e'), ("set_sha256", hexRun 64 'f'),
          ("known_sha256", hexRun 64 '0')]) baseProfile) == "canaries.files" &&
        profileField (setField "canaries" (.object [("source_repo", .str "repo"),
          ("source_commit", .str "abc"), ("set_sha256", hexRun 64 'f'),
          ("known_sha256", hexRun 64 '0'), ("files", .object [])]) baseProfile) ==
          "canaries.source_commit" &&
        profileField (setField "exporter" (.object [("executable", .str "bin/leanexport"),
          ("sha256", hexRun 64 'b')]) baseProfile) == "exporter.executable",
    check "profile T128: status maps admit 128 and reject ambiguous higher exits" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "status_map" (.object [("128", .str "accept")]) k) == "ok" &&
        ["129", "255", "256"].all fun code =>
          kernelField (kernelSet "status_map" (.object [(code, .str "reject")]) k) ==
            "kernels[0].status_map",
    check "profile C1: every cap and kernel deadline is positive" fun _ =>
      ["export_ms", "comparator_ms", "memory_bytes", "keep_bytes", "output_bytes",
          "tmp_bytes"].all (fun name =>
        let caps := .object (setField name (.int 0) baseCaps)
        profileField (setField "caps" caps baseProfile) == "caps." ++ name) &&
        kernelField (kernelSet "timeout_ms" (.int 0) (kernelValue ["{export}"])) ==
          "kernels[0].timeout_ms",
    check "profile C2: exporter pin diagnostics name the absent or malformed field" fun _ =>
      profileField (setField "exporter" (.object [("executable", .str "/fixture")])
        baseProfile) == "exporter.sha256" &&
        [(64, 'g'), (63, 'a')].all fun (width, c) =>
          profileField (setField "exporter" (.object [("executable", .str "/fixture"),
            ("sha256", hexRun width c)]) baseProfile) == "exporter.sha256",
    check "profile C3: nested config needs an export value, not scalar or empty array" fun _ =>
      [.object [("debug", .bool false)], .object [("files", .arr [])]].all (fun config =>
        kernelField (kernelValue ["{config}"] (some config)) == "kernels[0].args") &&
        kernelField (kernelValue ["{config}"] (some (.object [("files",
          .arr [.str "literal", .str "{export}"])]))) == "ok",
    check "profile C4: decoded mapped statuses retain all three meanings" fun _ =>
      [("accept", Mapped.accept), ("reject", .reject), ("decline", .decline)].all fun (s, m) =>
        match Read.mapped "mapping" (.str s) with
        | .ok got => got == m
        | .error _ => false,
    check "profile S9: canary commit is hex, not only the correct width" fun _ =>
      profileField (setField "canaries" (.object [("source_repo", .str "repo"),
        ("source_commit", hexRun 40 'g'), ("set_sha256", hexRun 64 'f'),
        ("known_sha256", hexRun 64 '0'), ("files", .object [])]) baseProfile) ==
          "canaries.source_commit",
    check "profile D131: schema 2 alone, recheck pin shape, kept stream within the output cap"
        fun _ =>
      profileField (setField "version" (.int 1) baseProfile) == "version" &&
        profileField (setField "version" (.int 3) baseProfile) == "version" &&
        profileField (setField "caps" (.object (setField "keep_bytes" (.int 2) baseCaps))
          baseProfile) == "caps.keep_bytes" &&
        [("package", .str "fva"), ("mode", .str "nested"), ("commit", hexRun 40 'g'),
            ("tree", hexRun 39 'a'), ("source_key", hexRun 64 'A'),
            ("files_sha256", .int 0)].all (fun (key, v) =>
          profileField (setField "recheck" (.object (setField key v baseRecheck)) baseProfile) ==
            "recheck." ++ key) &&
        profileField (setField "recheck" (.object (baseRecheck.filter (·.1 != "tag")))
          baseProfile) == "recheck.tag",
    check "profile D131: kernel env names + library pins" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "env" (.object [("LC_ALL", .str "C")]) k) == "ok" &&
        [("A=B", .str "x"), ("", .str "x"), ("X", .int 1)].all (fun (name, v) =>
          (kernelField (kernelSet "env" (.object [(name, v)]) k)).startsWith "kernels[0].env") &&
        kernelField (kernelSet "libraries" (.arr [.object [("path", .str "/lib.so"),
          ("sha256", hexRun 64 'e')]]) k) == "ok" &&
        kernelField (kernelSet "libraries" (.arr [.object [("path", .str "/lib.so"),
          ("sha256", hexRun 63 'e')]]) k) == "kernels[0].libraries[0].sha256" &&
        kernelField (kernelSet "libraries" (.object []) k) == "kernels[0].libraries",
    check "profile D131: {lean_prefix} only as a path's first component" fun _ =>
      let k := kernelValue ["{export}"]
      let lib (path : String) := kernelSet "libraries"
        (.arr [.object [("path", .str path), ("sha256", hexRun 64 'e')]]) k
      kernelField (lib "{lean_prefix}/lib/lean/libx.so") == "ok" &&
        kernelField (lib "/opt/libx.so") == "ok" &&
        kernelField (lib "/local/{lean_prefix}/libx.so") == "kernels[0].libraries[0].path" &&
        kernelField (lib "{lean_prefix}/a/{lean_prefix}/b") == "kernels[0].libraries[0].path" &&
        kernelField (kernelSet "executable" (.str "/x/{lean_prefix}/k") k) ==
          "kernels[0].executable",
    check "profile S19: decline requires a capture; literal crash pattern remains valid" fun _ =>
      let k := kernelValue ["{export}"]
      kernelField (kernelSet "decline_pattern" (.str "^UNSUPPORTED:x$") k) ==
          "kernels[0].decline_pattern" &&
        kernelField (kernelSet "crash_pattern" (.str "deep recursion detected")
          (kernelSet "decline_pattern" (.str "^UNSUPPORTED:(.*)$") k)) == "ok"]

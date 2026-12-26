/-! The native test driver's own calls on a directory it holds as a fixture (`c/fvapi_fixture.c`):
outside the store's (E-A67), paths and all. -/
namespace Fvapi.Sys.Fixture

/-- Its errno, 0 = the link is made; `target` + `path` hold no NUL. -/
@[extern "fvapi_fixture_symlink"]
opaque symlink (target path : @& String) : IO UInt32

@[extern "fvapi_fixture_readlink"]
opaque readlink (path : @& String) : IO ByteArray

/-- SIGKILL to this process. -/
@[extern "fvapi_fixture_kill"]
opaque kill : IO Unit

end Fvapi.Sys.Fixture

import FvapiSpec.Store.Formats

namespace FvapiProof.Store.Formats

open FvapiSpec.Store.Formats

@[simp] theorem kind_roundtrip_prod (v : Fvapi.Store.Kind) :
    Convert.kindBack (Convert.kind v) = v := by cases v <;> rfl

@[simp] theorem kind_roundtrip_spec (v : FvapiSpec.Store.Kind) :
    Convert.kind (Convert.kindBack v) = v := by cases v <;> rfl

@[simp] theorem scalar_roundtrip_prod (v : Fvapi.Store.Scalar) :
    Convert.scalarBack (Convert.scalar v) = v := by cases v <;> rfl

@[simp] theorem scalar_roundtrip_spec (v : FvapiSpec.Store.Scalar) :
    Convert.scalar (Convert.scalarBack v) = v := by cases v <;> rfl

mutual
@[simp] theorem schema_roundtrip_prod (v : Fvapi.Store.Schema) :
    Convert.schemaBack (Convert.schema v) = v := by
  cases v with
  | scalar _ => simp [Convert.schema, Convert.schemaBack]
  | array _ _ item => simp [Convert.schema, Convert.schemaBack, schema_roundtrip_prod item]
  | record fields => simp [Convert.schema, Convert.schemaBack, fields_roundtrip_prod fields]
  | union branches => simp [Convert.schema, Convert.schemaBack, branches_roundtrip_prod branches]
  | object => rfl

@[simp] theorem fields_roundtrip_prod (v : List Fvapi.Store.Field) :
    Convert.fieldsBack (Convert.fieldsOf v) = v := by
  cases v with
  | nil => rfl
  | cons field rest =>
    obtain ⟨name, needed, item⟩ := field
    simp only [Convert.fieldsOf, Convert.fieldsBack, schema_roundtrip_prod item,
      fields_roundtrip_prod rest]

@[simp] theorem branches_roundtrip_prod (v : List Fvapi.Store.Schema) :
    Convert.branchesBack (Convert.branchesOf v) = v := by
  cases v with
  | nil => rfl
  | cons item rest =>
    simp only [Convert.branchesOf, Convert.branchesBack, schema_roundtrip_prod item,
      branches_roundtrip_prod rest]
end

mutual
@[simp] theorem schema_roundtrip_spec (v : FvapiSpec.Store.Schema) :
    Convert.schema (Convert.schemaBack v) = v := by
  cases v with
  | scalar _ => simp [Convert.schema, Convert.schemaBack]
  | array _ _ item => simp [Convert.schema, Convert.schemaBack, schema_roundtrip_spec item]
  | record fields => simp [Convert.schema, Convert.schemaBack, fields_roundtrip_spec fields]
  | union branches => simp [Convert.schema, Convert.schemaBack, branches_roundtrip_spec branches]
  | object => rfl

@[simp] theorem fields_roundtrip_spec (v : List FvapiSpec.Store.Field) :
    Convert.fieldsOf (Convert.fieldsBack v) = v := by
  cases v with
  | nil => rfl
  | cons field rest =>
    obtain ⟨name, needed, item⟩ := field
    simp only [Convert.fieldsOf, Convert.fieldsBack, schema_roundtrip_spec item,
      fields_roundtrip_spec rest]

@[simp] theorem branches_roundtrip_spec (v : List FvapiSpec.Store.Schema) :
    Convert.branchesOf (Convert.branchesBack v) = v := by
  cases v with
  | nil => rfl
  | cons item rest =>
    simp only [Convert.branchesOf, Convert.branchesBack, schema_roundtrip_spec item,
      branches_roundtrip_spec rest]
end

@[simp] theorem declaration_roundtrip_prod (v : Fvapi.Store.Declaration) :
    Convert.declarationBack (Convert.declaration v) = v := by cases v <;> rfl

@[simp] theorem declaration_roundtrip_spec (v : FvapiSpec.Store.Declaration) :
    Convert.declaration (Convert.declarationBack v) = v := by cases v <;> rfl

@[simp] theorem stage_roundtrip_prod (v : Fvapi.Store.CorruptStage) :
    Convert.stageBack (Convert.stage v) = v := by cases v <;> rfl

@[simp] theorem stage_roundtrip_spec (v : FvapiSpec.Store.CorruptStage) :
    Convert.stage (Convert.stageBack v) = v := by cases v <;> rfl

@[simp] theorem error_roundtrip_prod (v : Fvapi.Store.ReadError) :
    Convert.errorBack (Convert.error v) = v := by
  cases v <;> simp [Convert.error, Convert.errorBack]

@[simp] theorem error_roundtrip_spec (v : FvapiSpec.Store.ReadError) :
    Convert.error (Convert.errorBack v) = v := by
  cases v <;> simp [Convert.error, Convert.errorBack]

@[simp] theorem digest_roundtrip_prod (v : Fvapi.Store.Digest) :
    Convert.digestBack (Convert.digest v) = v := rfl

@[simp] theorem digest_roundtrip_spec (v : FvapiSpec.Store.Digest) :
    Convert.digest (Convert.digestBack v) = v := rfl

@[simp] theorem blob_roundtrip_prod (v : Fvapi.Store.BlobRef) :
    Convert.blobBack (Convert.blob v) = v := rfl

@[simp] theorem blob_roundtrip_spec (v : FvapiSpec.Store.BlobRef) :
    Convert.blob (Convert.blobBack v) = v := rfl

@[simp] theorem record_roundtrip_prod (v : Fvapi.Store.AnyRecordRef) :
    Convert.recordBack (Convert.record v) = v := by
  cases v
  simp [Convert.record, Convert.recordBack]

@[simp] theorem record_roundtrip_spec (v : FvapiSpec.Store.AnyRecordRef) :
    Convert.record (Convert.recordBack v) = v := by
  cases v
  simp [Convert.record, Convert.recordBack]

@[simp] theorem object_roundtrip_prod (v : Fvapi.Store.ObjectRef) :
    Convert.objectBack (Convert.object v) = v := by
  cases v <;> simp [Convert.object, Convert.objectBack]

@[simp] theorem object_roundtrip_spec (v : FvapiSpec.Store.ObjectRef) :
    Convert.object (Convert.objectBack v) = v := by
  cases v <;> simp [Convert.object, Convert.objectBack]

@[simp] theorem source_roundtrip_prod (v : Fvapi.Store.SourceRead) :
    Convert.sourceBack (Convert.source v) = v := by cases v <;> rfl

@[simp] theorem source_roundtrip_spec (v : FvapiSpec.Store.SourceRead) :
    Convert.source (Convert.sourceBack v) = v := by cases v <;> rfl

@[simp] theorem value_roundtrip_prod (v : Fvapi.Store.ObjectValue) :
    Convert.valueBack (Convert.value v) = v := by
  cases v <;> simp [Convert.value, Convert.valueBack]

@[simp] theorem value_roundtrip_spec (v : FvapiSpec.Store.ObjectValue) :
    Convert.value (Convert.valueBack v) = v := by
  cases v <;> simp [Convert.value, Convert.valueBack]

@[simp] theorem hash_roundtrip_prod (v : Fvapi.Store.Hash) :
    Convert.hashBack (Convert.hash v) = v := by funext bytes; rfl

@[simp] theorem hash_roundtrip_spec (v : FvapiSpec.Store.Hash) :
    Convert.hash (Convert.hashBack v) = v := by funext bytes; rfl

@[simp] theorem space_roundtrip_prod (v : Fvapi.Store.Space) :
    Convert.spaceBack (Convert.space v) = v := by cases v <;> rfl

@[simp] theorem space_roundtrip_spec (v : FvapiSpec.Store.Space) :
    Convert.space (Convert.spaceBack v) = v := by cases v <;> rfl

@[simp] theorem key_roundtrip_prod (v : Fvapi.Store.ObjectKey) :
    Convert.keyBack (Convert.key v) = v := by
  cases v
  simp [Convert.key, Convert.keyBack]

@[simp] theorem key_roundtrip_spec (v : FvapiSpec.Store.ObjectKey) :
    Convert.key (Convert.keyBack v) = v := by
  cases v
  simp [Convert.key, Convert.keyBack]

@[simp] theorem shade_roundtrip_prod (v : Fvapi.Store.Shade) :
    Convert.shadeBack (Convert.shade v) = v := by cases v <;> rfl

@[simp] theorem shade_roundtrip_spec (v : FvapiSpec.Store.Shade) :
    Convert.shade (Convert.shadeBack v) = v := by cases v <;> rfl

@[simp] theorem cache_entry_roundtrip_prod (v : Fvapi.Store.CacheEntry) :
    Convert.cacheEntryBack (Convert.cacheEntry v) = v := by
  cases v
  simp [Convert.cacheEntry, Convert.cacheEntryBack]

@[simp] theorem cache_entry_roundtrip_spec (v : FvapiSpec.Store.CacheEntry) :
    Convert.cacheEntry (Convert.cacheEntryBack v) = v := by
  cases v
  simp [Convert.cacheEntry, Convert.cacheEntryBack]

@[simp] theorem cache_roundtrip_prod (v : Fvapi.Store.ReadCache) :
    Convert.cacheBack (Convert.cache v) = v := by
  induction v with
  | nil => rfl
  | cons head rest ih =>
    change Convert.cacheEntryBack (Convert.cacheEntry head) ::
      Convert.cacheBack (Convert.cache rest) = head :: rest
    rw [cache_entry_roundtrip_prod, ih]

@[simp] theorem cache_roundtrip_spec (v : FvapiSpec.Store.ReadCache) :
    Convert.cache (Convert.cacheBack v) = v := by
  induction v with
  | nil => rfl
  | cons head rest ih =>
    change Convert.cacheEntry (Convert.cacheEntryBack head) ::
      Convert.cache (Convert.cacheBack rest) = head :: rest
    rw [cache_entry_roundtrip_spec, ih]

@[simp] theorem world_roundtrip_prod (v : Fvapi.Store.World) :
    Convert.worldBack (Convert.world v) = v := by
  cases v
  simp [Convert.world, Convert.worldBack, Function.comp_def]

@[simp] theorem world_roundtrip_spec (v : FvapiSpec.Store.World) :
    Convert.world (Convert.worldBack v) = v := by
  cases v
  simp [Convert.world, Convert.worldBack, Function.comp_def]

/-- The adapter changes only its five named format/read fields. -/
theorem bind_formats_preserves (base : FvapiSpec.Store.PureSurface) :
    (bindFormats base).privateApply = base.privateApply ∧
    (bindFormats base).privateBatch = base.privateBatch ∧
    (bindFormats base).decide = base.decide ∧
    (bindFormats base).decideBatch = base.decideBatch ∧
    (bindFormats base).startup = base.startup ∧
    (bindFormats base).index = base.index ∧
    (bindFormats base).checkpoint = base.checkpoint ∧
    (bindFormats base).adoptCheckpoint = base.adoptCheckpoint ∧
    (bindFormats base).appendDirectory = base.appendDirectory ∧
    (bindFormats base).seek = base.seek ∧
    (bindFormats base).cursor = base.cursor ∧
    (bindFormats base).page = base.page ∧
    (bindFormats base).readSnapshot = base.readSnapshot ∧
    (bindFormats base).pageSnapshot = base.pageSnapshot ∧
    (bindFormats base).bindCollection = base.bindCollection ∧
    (bindFormats base).releasePin = base.releasePin ∧
    (bindFormats base).readPinned = base.readPinned ∧
    (bindFormats base).pagePinned = base.pagePinned ∧
    (bindFormats base).installCursor = base.installCursor ∧
    (bindFormats base).expireCursors = base.expireCursors ∧
    (bindFormats base).emitPage = base.emitPage ∧
    (bindFormats base).allocateCursor = base.allocateCursor ∧
    (bindFormats base).reserve = base.reserve ∧
    (bindFormats base).counter = base.counter := by
  simp [bindFormats]

#print axioms schema_roundtrip_prod
#print axioms schema_roundtrip_spec
#print axioms error_roundtrip_prod
#print axioms error_roundtrip_spec
#print axioms object_roundtrip_prod
#print axioms object_roundtrip_spec
#print axioms value_roundtrip_prod
#print axioms value_roundtrip_spec
#print axioms hash_roundtrip_prod
#print axioms hash_roundtrip_spec
#print axioms bind_formats_preserves
#print axioms key_roundtrip_prod
#print axioms key_roundtrip_spec
#print axioms cache_roundtrip_prod
#print axioms cache_roundtrip_spec
#print axioms world_roundtrip_prod
#print axioms world_roundtrip_spec

end FvapiProof.Store.Formats

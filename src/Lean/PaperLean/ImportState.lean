/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
import all Lean.Meta.DiscrTree.Basic
public import Lean.Meta.Tactic.Simp.SimpTheorems
public import Lean.Meta.Instances
import Lean.PaperLean.GraphDiff

-- (no `SizeOf` instances for PaperLean's types: an instance of a module of `Lean` would be one of
-- every environment that imports it, which Lean's searches would try)
set_option genSizeOf false
set_option genInjectivity false

/-!
The imported states of simp sets and of the instance extension, replayed by
`paperlean/import_state.cpp` instead of folded, which `ScopedEnvExtension.addImportedFn` calls
through a hook. The functions exported here are those the replay calls for entries that no import
image (`writeImportImage`) describes.
-/

namespace Lean.PaperLean
open Meta

@[export lean_paperlean_discr_tree_key_lt]
def keyLtForImport (a b : DiscrTree.Key) : Bool := a < b
@[export lean_paperlean_discr_tree_key_hash]
def keyHashForImport (k : DiscrTree.Key) : UInt64 := k.hash
@[export lean_paperlean_discr_tree_key_beq]
def keyBEqForImport (a b : DiscrTree.Key) : Bool := a == b
/-!
Probes of the trie shapes the replay (`import_state.cpp`, `trie_builder`) builds; it checks them before it
relies on them. Since Lean v4.36.0 `createNodes` makes `.chain` nodes, and an inner node stays a chain
until it gets a second child (it splits into `.node #[] ...`) or a value (`.node #[v] #[(k, c)]`).
-/

/-- `createNodes #[.star, .star] v 1 = .chain .star (.node #[v] #[])`: the leaf's `#[]` children. -/
@[export lean_paperlean_discr_tree_create_nodes_probe]
def createNodesProbe (v : Nat) : DiscrTree.Trie Nat :=
  DiscrTree.createNodes #[.star, .star] v 1

/--
The tries under `.star` that the folds' own `addEntry` builds from two entries with keys `#[.star, .other]`
and `#[.star, .arrow]`: the chain splits into `.node #[] #[(.other, _), (.arrow, _)]`. The `#[]` is a static
constant of each specialization of `insertAux` (by the entries' type and call site), so the replay takes it
from the code the fold runs: the extensions' `addEntry` closures (not inlined here). In this order: the
`pre` and `post` trees of the simp sets (every registered simp extension must give the same tries' `#[]`,
else none), the instances'. Empty if any is missing.
-/
def trieUnderStar {α : Type} (d : DiscrTree α) : DiscrTree.Trie α :=
  (d.root.find? .star).getD (.node #[] #[])

def splitNodeValues {α : Type} : DiscrTree.Trie α → Option NonScalar
  | .node vs _ => some (unsafe unsafeCast vs)
  | .chain .. => none

@[export lean_paperlean_discr_tree_split_probes]
def splitProbes (_ : Unit) : BaseIO (Array NonScalar) := do
  let keys (k : DiscrTree.Key) : Array DiscrTree.Key := #[.star, k]
  let mut simp : Option (NonScalar × NonScalar × NonScalar × NonScalar) := none
  for (_, ext) in ← simpExtensionMapRef.get do
    let .ok s0 ← ext.descr.mkInitial.toBaseIO | return #[]
    let thm (post : Bool) (k : DiscrTree.Key) : SimpEntry :=
      .thm { keys := keys k, proof := .bvar 0, post, origin := .decl `PaperLean.splitProbe, rfl := false }
    let add (post : Bool) := ext.descr.addEntry (ext.descr.addEntry s0 (thm post .other)) (thm post .arrow)
    let pre := trieUnderStar (add false).pre
    let post := trieUnderStar (add true).post
    let (some preVs, some postVs) := (splitNodeValues pre, splitNodeValues post) | return #[]
    match simp with
    | none => simp := some (unsafe unsafeCast pre, unsafe unsafeCast post, preVs, postVs)
    | some (_, _, preVs', postVs') =>
      unless unsafe ptrEq preVs preVs' && unsafe ptrEq postVs postVs' do return #[]
  let some (pre, post, _, _) := simp | return #[]
  let .ok i0 ← instanceExtension.descr.mkInitial.toBaseIO | return #[]
  let inst (k : DiscrTree.Key) : InstanceEntry :=
    { keys := keys k, val := .bvar 0, priority := 0, synthOrder := #[], attrKind := .global }
  let i := instanceExtension.descr.addEntry (instanceExtension.descr.addEntry i0 (inst .other)) (inst .arrow)
  return #[pre, post, unsafe unsafeCast (trieUnderStar i.discrTree)]

/-- The trie under `.star` after inserting `#[.star, .other]`, then `#[.star]`: the chain gets a value,
`.node #[v] #[(.other, _)]`. -/
@[export lean_paperlean_discr_tree_value_probe]
def valueProbe (v : Nat) : DiscrTree.Trie Nat :=
  (((DiscrTree.empty.insertKeyValue #[.star, .other] v).insertKeyValue #[.star] v).root.find? .star).getD
    (.node #[] #[])

@[export lean_paperlean_simp_theorem_keys]
def simpTheoremKeysForImport (t : SimpTheorem) : Array SimpTheoremKey := t.keys
@[export lean_paperlean_simp_theorem_post]
def simpTheoremPostForImport (t : SimpTheorem) : Bool := t.post
@[export lean_paperlean_simp_theorem_proof]
def simpTheoremProofForImport (t : SimpTheorem) : Expr := t.proof
@[export lean_paperlean_simp_theorem_origin]
def simpTheoremOriginForImport (t : SimpTheorem) : Origin := t.origin
@[export lean_paperlean_origin_hash]
def originHashForImport (o : Origin) : UInt64 := hash o
/-- With `Origin.key`, what `==` on origins compares: 1 or 2 for `.decl` with `inv` false or true. -/
@[export lean_paperlean_origin_kind]
def originKindForImport (o : Origin) : UInt8 :=
  match o with
  | .decl _ _ false => 1
  | .decl _ _ true => 2
  | _ => 0
@[export lean_paperlean_origin_key]
def originKeyForImport (o : Origin) : Name := o.key
@[export lean_paperlean_origin_converse]
def originConverseForImport (o : Origin) : Option Origin := o.converse
/-- The origins that `SimpTheorems.eraseCore` erases for the equation theorems of a declaration. -/
@[export lean_paperlean_origin_mk_eqn]
def mkEqnOriginForImport (n : Name) : Origin := .decl n true (inv := false)

@[export lean_paperlean_instance_entry_keys]
def instanceEntryKeysForImport (e : InstanceEntry) : Array InstanceKey := e.keys
@[export lean_paperlean_instance_entry_val]
def instanceEntryValForImport (e : InstanceEntry) : Expr := e.val
@[export lean_paperlean_instance_entry_global_name]
def instanceEntryGlobalNameForImport (e : InstanceEntry) : Option Name := e.globalName?

/-- The kinds of the extensions whose states are replayed: 0 for simp sets, 1 for instances. -/
def importedStateKinds : BaseIO (Array (Name × UInt8)) := do
  let mut kinds := #[(instanceExtension.ext.name, (1 : UInt8))]
  for (_, ext) in ← simpExtensionMapRef.get do
    kinds := kinds.push (ext.ext.name, 0)
  return kinds

/-- The kind of the extension named `extName` for the replay, 255 if it is not replayed. -/
@[export lean_paperlean_imported_state_kind]
def importedStateKind (extName : Name) : BaseIO UInt8 := do
  return (← importedStateKinds).find? (·.1 == extName) |>.map (·.2) |>.getD 255

def runInitial {σ : Type} (mkInitial : IO σ) : BaseIO (Option NonScalar) := do
  match ← mkInitial.toBaseIO with
  | .ok s => return some (unsafe unsafeCast s)
  | .error _ => return none

/--
The initial state of the extension named `extName`, from its description's `mkInitial`, if its
state is replayed.
-/
@[export lean_paperlean_imported_state_initial]
def importedStateInitial (extName : Name) : BaseIO (Option NonScalar) := do
  if extName == instanceExtension.ext.name then
    return ← runInitial instanceExtension.descr.mkInitial
  for (_, ext) in ← simpExtensionMapRef.get do
    if ext.ext.name == extName then
      return ← runInitial ext.descr.mkInitial
  return none

/-- Lets `ScopedEnvExtension.addImportedFn` use the replay, which needs this module's state. -/
@[extern "lean_paperlean_enable_imported_state_replay"]
opaque enableImportedStateReplay : BaseIO Unit

builtin_initialize enableImportedStateReplay

-- monomorphic, as exported functions keep erased parameters in their signature
@[export lean_paperlean_check_imported_state]
def checkImportedStateImpl (extName : Name) (fast fold : NonScalar) : IO Unit := do
  -- (`PAPERLEAN_IMPORT_CHECK_FAULT=state`: a defect, for the tests to see that it is reported)
  let fast : NonScalar := if (← IO.getEnv "PAPERLEAN_IMPORT_CHECK_FAULT") == some "state" then
    unsafe unsafeCast #[fast] else fast
  if let some d := unsafe graphDiff fast fold true then
    throw <| IO.userError s!"PAPERLEAN_IMPORT=check: the imported state of {extName} differs from the fold: {d}"

@[extern "lean_paperlean_write_import_image"]
opaque writeImportImageCore (out : @& String) (exts : @& Array (Name × UInt8)) : IO Nat

/--
Writes an import image of the olean packs in use (`LEAN_OLEAN_PACK`) to `out` and returns the
number of entries in it: the entries of every packed module for the simp sets registered so far (for
example by importing the modules that define them) and for the instance extension, in the form in
which importing builds their states. Setting `LEAN_IMPORT_IMAGE` to the image makes imports use it
for the entries of packed modules; when loaded directly by `lean`, the loader verifies that every
pack referenced by the image is currently mapped at its matching checksum and address range (while
`paperlean` also validates the exact active pack list via `.checked.json`), ignoring a mismatched or
damaged image with a warning.
-/
public def writeImportImage (out : System.FilePath) : IO Nat := do
  writeImportImageCore out.toString (← importedStateKinds)

end Lean.PaperLean

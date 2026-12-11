import Lean.Util.CollectAxioms
import Lean.Elab.Command
import LatticeGrowth

/-! Run from the repository root with `lake env lean scripts/Audit.lean`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames
  let sources ← System.FilePath.walkDir "LatticeGrowth"
  for path in sources do
    if path.extension == some "lean" then
      let modName := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless modules.contains modName do
        throwError "Project source {path} is missing from the LatticeGrowth import closure"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `LatticeGrowth |>.isPrefixOf modules[idx]! do continue
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} depends on unapproved axiom {axiomName}"
    count := count + 1
  if count == 0 then throwError "No project declarations were audited"
  logInfo m!"Audited {count} project declarations and the library import closure"

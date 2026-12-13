module

meta import Lean
import all Solution

/-!
Run after building Solution. Check the transitive axioms of every exported
declaration with Lean. For private declarations we also load the full library
and traverse the kernel dependency graph, sharing the visited set across roots.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let visible ← getEnv
  let mut wrappers : Nat := 0
  for (decl, _) in visible.constants.toList do
    let some idx := visible.getModuleIdxFor? decl | continue
    let mod := visible.header.moduleNames[idx]!
    unless (`LatticeGrowth).isPrefixOf mod || mod == `Solution do continue
    if mod == `Solution then wrappers := wrappers + 1
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on unapproved axiom {ax}"
  if wrappers == 0 then throwError "No Solution declarations were audited"

  let env ← Lean.importModules #[{module := `LatticeGrowth}] {} (level := .private)
  let modules := env.header.moduleNames
  for path in ← System.FilePath.walkDir "LatticeGrowth" do
    if path.extension == some "lean" then
      let modName := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless modules.contains modName do
        throwError "Project source {path} is missing from the LatticeGrowth import closure"
  let mut todo : Array Name := #[]
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    if (`LatticeGrowth).isPrefixOf modules[idx]! then todo := todo.push decl
  let count := todo.size
  if count == 0 then throwError "No project declarations were audited"
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let decl := todo.back!
    todo := todo.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.checked.get.find? decl | throwError "Cannot inspect {decl}"
    if let .axiomInfo _ := info then
      unless allowed.contains decl do throwError "Unapproved axiom {decl} in library closure"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  logInfo m!"Audited {count} project declarations, {wrappers} Solution declarations and the library import closure"

import Lean.Elab.Command
import Lean.Util.CollectAxioms
import SpanningTrees

/- Run from the repository root. Visit shared dependencies once, using
Lean's own axiom collector and the declarations in the imported modules. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut modules := 0
  for file in ← System.FilePath.readDir "Proofs" do
    if file.path.extension != some "lean" then continue
    let some stem := file.path.fileStem | throwError "Invalid file name: {file.path}"
    let some idx := env.getModuleIdx? stem.toName
      | throwError "Module {stem} is missing from the imports of SpanningTrees"
    modules := modules + 1
    for decl in env.header.moduleData[idx]!.constants do
      match decl with
      | .axiomInfo a =>
        -- Lean emits unsafe code-generator stubs. They cannot justify a proof.
        -- All axioms reached from theorems are checked below, without exceptions.
        unless a.isUnsafe do throwError "Project axiom: {a.name}"
      | .thmInfo t => names := names.push t.name
      | _ => pure ()
  unless names.contains ``AKSChecks.Trees.alon_krivelevich_sudakov do
    throwError "The quantitative spanning-tree theorem is missing"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom: {ax}"
  logInfo m!"AXIOMS PASS: {modules} modules (including auxiliary theorems), {state.axioms}"

#print axioms AKSChecks.Trees.alon_krivelevich_sudakov
#print axioms AKSChecks.Trees.manuscript_statement
#print axioms AKSChecks.Trees.fixed_degree_conjecture

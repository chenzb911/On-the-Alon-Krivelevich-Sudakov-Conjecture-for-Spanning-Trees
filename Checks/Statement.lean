import Lean.Elab.Command
import Lean.Util.FoldConsts
import SpanningTrees

-- No project definitions appear in the expected type.
#check (show
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        (∀ f : Fin n → ℝ, (∑ i, f i) = 0 →
          (∑ i, (∑ j, G.adjMatrix ℝ i j * f j)^2) ≤
            ((d:ℝ)/(C*(Δ:ℝ)^4))^2 * ∑ i, (f i)^2) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ i, T.degree i ≤ Δ) →
        ∃ σ : Equiv.Perm (Fin n), ∀ ⦃i j⦄, T.Adj i j → G.Adj (σ i) (σ j)
    from AKSChecks.Trees.alon_krivelevich_sudakov)

-- The centered matrix in the current paper.
#check (show
    ∃ C : ℝ, 0 < C ∧ ∀ Δ : ℕ, 2 ≤ Δ → ∀ n d : ℕ, 0 < d →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        (∀ f : Fin n → ℝ,
          (∑ i, (∑ j, (G.adjMatrix ℝ i j - (d:ℝ)/n) * f j)^2) ≤
            ((d:ℝ)/(C*(Δ:ℝ)^4))^2 * ∑ i, (f i)^2) →
      ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree → (∀ i, T.degree i ≤ Δ) →
        ∃ σ : Equiv.Perm (Fin n), ∀ ⦃i j⦄, T.Adj i j → G.Adj (σ i) (σ j)
    from AKSChecks.Trees.manuscript_statement)

-- Check dependencies of the proof term, not just the list of imported
-- modules. Compiled alternative proofs must not discharge the new steps.
open Lean Elab Command
open AKSChecks

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  for file in ← System.FilePath.readDir "Proofs" do
    if file.path.extension != some "lean" then continue
    if let some stem := file.path.fileStem then project := project.insert stem.toName
  let mut todo := [``Trees.manuscript_statement]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    let some i := env.getModuleIdxFor? c | continue
    unless project.contains env.header.moduleNames[i]! do continue
    seen := seen.insert c
    let some info := env.find? c | throwError "Missing declaration {c}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do todo := dep :: todo
  let required := #[
    ``Trees.alon_krivelevich_sudakov, ``Trees.centered_iff,
    ``Reduction.from_host_by_integral, ``Sampling.integral_identity, ``Sampling.integral_count,
    ``Singletons.factorial_integral, ``Singletons.integral_positive,
    ``Sampling.poly_deletion, ``Singletons.small_bound, ``Singletons.ratio_bound,
    ``Layers.cancellation, ``Sampling.Forest.layer_formula, ``Reduction.witness_expansion,
    ``Ports.paired_exposure, ``Paired.Process.normalized_histories,
    ``Paired.Process.restore_histories, ``Coefficient.choose_point, ``Routes.distinct_return,
    ``Arcs.Tilt.Setup.mass, ``Arcs.Tilt.Setup.stable, ``Arcs.Tilt.edges,
    ``Arcs.Tilt.Free.variance, ``Arcs.Tilt.rootcycles, ``Arcs.Tilt.trees_sum,
    ``Arcs.Tilt.cut_tail, ``Arcs.Tilt.cuts, ``Arcs.Tilt.light_cost, ``Arcs.Tilt.sampling,
    ``Arcs.precise_factor, ``Arcs.regular_factor]
  for c in required do
    unless seen.contains c do throwError "Main proof does not use {c}"
  let excluded := #[
    ``Reduction.from_host_and_witnesses, ``Sampling.Components.zero_free,
    ``Polar.coefficient_lift, ``Arcs.sampling_of_halving_and_cuts, ``Arcs.Thin.halving_exists,
    ``Arcs.sampling_of_pair, ``Arcs.PairSample.sample, ``Arcs.Draw.all_cuts]
  for c in excluded do
    if seen.contains c then throwError "Main proof still uses {c}"
  logInfo m!"ROUTE PASS: {required.size} required and {excluded.size} excluded declarations"

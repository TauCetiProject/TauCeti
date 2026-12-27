/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Statistics.Bayes.HamiltonianFlow
import TauCeti.Analysis.ODE.OneStep.Consistency
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.MeasurePreservingLimit
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Liouville's theorem for a separable Hamiltonian

Hamilton's equations `q' = p`, `p' = -∇U q` preserve volume in phase space. Here this is proved for
the field `(q, p) ↦ (p, -g q)` on `E × E`, for any `g : E → E` for which the field is Lipschitz: `g`
need not be a gradient, nor differentiable.

The proof avoids the derivative of the flow. Every leapfrog step is a composition of shears, so it
preserves volume. Since `n` steps of size `t / n` converge pointwise to the flow for time `t`, and
the inverse steps converge to the inverse of the flow, the flow preserves volume as well, by
`TauCeti.measurePreserving_of_tendsto_of_rightInverse`. Convergence alone would only show that the
flow does not increase volume.

## Main results

* `TauCeti.tendsto_iterate_leapfrogStep`: the leapfrog method converges to the flow, in any real
  Banach space.
* `TauCeti.measurePreserving_globalSolution_separableHamiltonianField`: **Liouville's theorem**.
* `TauCeti.measurePreserving_globalSolution_withDensity_hamiltonian`: if `g` is the gradient of `U`,
  the flow preserves every measure whose density is a function of the energy `U q + ‖p‖² / 2`, for
  instance the canonical ensemble with density `exp (-β H)`.
* The same holds for the flow followed by the momentum flip, the reversible map used by Hamiltonian
  Monte Carlo: `TauCeti.measurePreserving_momentumFlip_comp_globalSolution` and
  `TauCeti.measurePreserving_momentumFlip_comp_globalSolution_withDensity_hamiltonian`.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Proposition 2.1, Theorems 2.1 and 2.3.
* R. M. Neal, *MCMC using Hamiltonian dynamics*, in *Handbook of Markov Chain Monte Carlo*,
  Chapman & Hall/CRC (2011), §2.2.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {K : ℝ≥0}

/-- The increment function of the leapfrog method. -/
private noncomputable def leapfrogIncrement (g : E → E) (z : E × E) (s : ℝ) : E × E :=
  (z.2 - (s / 2) • g z.1, -(2⁻¹ : ℝ) • (g z.1 + g (z.1 + s • (z.2 - (s / 2) • g z.1))))

private theorem leapfrogStep_eq_add_smul (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g h z = z + h • leapfrogIncrement g z h := by
  ext
  · simp [leapfrogStep_apply, leapfrogIncrement]
  · simp only [leapfrogStep_apply, leapfrogIncrement, Prod.snd_add, Prod.smul_snd]
    module

private theorem exists_lipschitzWith_leapfrogIncrement (hg : LipschitzWith K g) :
    ∃ L : ℝ≥0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → LipschitzWith L fun z ↦ leapfrogIncrement g z s := by
  -- The position after the drift is Lipschitz in the state, with a constant for all steps `≤ 1`.
  have hsmul {c : ℝ} (hc : |c| ≤ 1) {A : ℝ≥0} {f : E × E → E} (hf : LipschitzWith A f) :
      LipschitzWith A fun z ↦ c • f z := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_smul₀, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left dist_nonneg hc).trans (hf.dist_le_mul x y)
  have h₁ : LipschitzWith K fun z : E × E ↦ g z.1 := by
    simpa [Function.comp_def] using hg.comp LipschitzWith.prod_fst
  have hsub {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
      LipschitzWith (1 + K) fun z : E × E ↦ z.2 - (s / 2) • g z.1 :=
    LipschitzWith.prod_snd.sub (hsmul (by rw [abs_of_nonneg] <;> linarith) h₁)
  refine ⟨max (1 + K) (K + K * (1 + (1 + K))), fun s hs hs1 ↦ (hsub hs hs1).prodMk ?_⟩
  refine hsmul (by norm_num [abs_of_pos]) (h₁.add (hg.comp ?_))
  exact LipschitzWith.prod_fst.add (hsmul (by rwa [abs_of_nonneg hs]) (hsub hs hs1))

variable [CompleteSpace E]

private theorem tendsto_iterate_leapfrogStep_of_nonneg
    (hv : LipschitzWith K (separableHamiltonianField g)) {t : ℝ} (ht : 0 ≤ t) (z : E × E) :
    Tendsto (fun n : ℕ ↦ (leapfrogStep g (t / n))^[n] z) atTop
      (𝓝 (ODE.globalSolution (separableHamiltonianField g) hv z t)) := by
  have hg : LipschitzWith K g := hv.of_separableHamiltonianField
  have hgc : Continuous g := hg.continuous
  obtain ⟨L, hL⟩ := exists_lipschitzWith_leapfrogIncrement hg
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := exists_forall_norm_sub_oneStepSeq_le_of_consistent
    (f := fun _ ↦ separableHamiltonianField g) (Φ := fun _ ↦ leapfrogIncrement g)
    (y := ODE.globalSolution _ hv z) (a := 0) (b := t) one_pos
    ((ODE.isIntegralCurve_globalSolution _ hv z).isIntegralCurveOn _)
    (by unfold leapfrogIncrement; fun_prop)
    (fun _ u ↦ by ext <;> simp [leapfrogIncrement, ← two_smul ℝ]) (fun _ ↦ hL) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have hstep : t / n ≤ δ := by
    rw [div_le_iff₀ hn0, ← div_le_iff₀' hδ]
    exact hN.le.trans (by exact_mod_cast (Nat.le_succ N).trans hn)
  have hnode : meshNode 0 (fun _ ↦ t / n) n = t := by
    rw [meshNode_const, zero_add, mul_div_cancel₀ _ hn0.ne']
  have hseq (k : ℕ) : oneStepSeq (fun _ ↦ leapfrogIncrement g) 0 (fun _ ↦ t / n) z k =
      (leapfrogStep g (t / n))^[k] z := by
    induction k with
    | zero => simp
    | succ k ih => rw [oneStepSeq_succ, ih, Function.iterate_succ_apply', leapfrogStep_eq_add_smul]
  have := h (fun _ ↦ t / n) n (fun _ _ ↦ ⟨by positivity, hstep⟩) hnode.le n le_rfl
  rw [hnode, ODE.globalSolution_zero, hseq] at this
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **The leapfrog method converges to the flow of Hamilton's equations.** If the field
`(q, p) ↦ (p, -g q)` is Lipschitz, then `n` leapfrog steps with step size `t / n` converge to the
flow for time `t`, from every state and for every real `t`. -/
theorem tendsto_iterate_leapfrogStep (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ)
    (z : E × E) :
    Tendsto (fun n : ℕ ↦ (leapfrogStep g (t / n))^[n] z) atTop
      (𝓝 (ODE.globalSolution (separableHamiltonianField g) hv z t)) := by
  rcases le_total 0 t with ht | ht
  · exact tendsto_iterate_leapfrogStep_of_nonneg hv ht z
  · -- Reverse the time: the momentum flip conjugates the step and the flow to their inverses.
    have hflip : Continuous (momentumFlip (E := E)) := by
      rw [funext momentumFlip_apply]
      fun_prop
    have h := (hflip.tendsto _).comp
      (tendsto_iterate_leapfrogStep_of_nonneg hv (neg_nonneg.2 ht) (momentumFlip z))
    rw [globalSolution_separableHamiltonianField_momentumFlip, neg_neg,
      momentumFlip_momentumFlip] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, momentumFlip_iterate_leapfrogStep, momentumFlip_momentumFlip, neg_div,
      neg_neg]

end Convergence

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {g : E → E} {K : ℝ≥0}

/-- **Liouville's theorem.** The flow of Hamilton's equations preserves volume in phase space: if
the field `(q, p) ↦ (p, -g q)` is Lipschitz, then its flow for every time `t` preserves `μ.prod μ`
for every additive Haar measure `μ` on the finite-dimensional space `E`. The map `g` need not be a
gradient, nor differentiable. -/
theorem measurePreserving_globalSolution_separableHamiltonianField {μ : Measure E}
    [μ.IsAddHaarMeasure] (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    MeasurePreserving (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
      (μ.prod μ) (μ.prod μ) := by
  have hg : Measurable g := hv.of_separableHamiltonianField.continuous.measurable
  have hΦ (t : ℝ) : Measurable fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t :=
    ((ODE.continuous_globalSolution _ hv).comp (by fun_prop : Continuous fun z ↦ (t, z))).measurable
  refine measurePreserving_of_tendsto_of_rightInverse (l := atTop)
    (f := fun n : ℕ ↦ (leapfrogStep g (t / n))^[n]) (g := fun n : ℕ ↦ (leapfrogStep g (-t / n))^[n])
    (.of_forall fun n ↦ (measurePreserving_leapfrogStep hg _).iterate n)
    (.of_forall fun n ↦ (measurePreserving_leapfrogStep hg _).iterate n) (hΦ t)
    (hΦ (-t)).aemeasurable (.of_forall fun z ↦ ?_)
    (.of_forall fun z ↦ tendsto_iterate_leapfrogStep hv t z)
    (.of_forall fun z ↦ tendsto_iterate_leapfrogStep hv (-t) z)
  rw [Function.comp_apply, id_eq, ← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]

/-- The flow of Hamilton's equations followed by the momentum flip preserves volume in phase
space. By `TauCeti.involutive_momentumFlip_comp_globalSolution` it is an involution. -/
theorem measurePreserving_momentumFlip_comp_globalSolution {μ : Measure E} [μ.IsAddHaarMeasure]
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    MeasurePreserving
      (fun z ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t))
      (μ.prod μ) (μ.prod μ) :=
  measurePreserving_momentumFlip.comp
    (measurePreserving_globalSolution_separableHamiltonianField hv t)

end Volume

section Canonical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {g : E → E} {K : ℝ≥0}

/-- **The flow preserves the canonical ensemble.** If `g` is the gradient of `U`, then the flow of
Hamilton's equations preserves every measure whose density is a function `ρ` of the energy, for
instance the canonical one, `ρ E = exp (-β E)`. -/
theorem measurePreserving_globalSolution_withDensity_hamiltonian {μ : Measure E}
    [μ.IsAddHaarMeasure] (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) {ρ : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    MeasurePreserving (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z)) := by
  have hH : Measurable (hamiltonian U) :=
    measurable_hamiltonian (continuous_iff_continuousAt.2 fun q ↦ (hU q).continuousAt).measurable
  have h := (measurePreserving_globalSolution_separableHamiltonianField (μ := μ)
    hv t).withDensity_comp
    (hρ.comp hH).aemeasurable
  simpa only [Function.comp_def, hamiltonian_globalSolution hU] using h

/-- If `g` is the gradient of `U`, then the flow of Hamilton's equations followed by the momentum
flip preserves every measure whose density is a function `ρ` of the energy. -/
theorem measurePreserving_momentumFlip_comp_globalSolution_withDensity_hamiltonian {μ : Measure E}
    [μ.IsAddHaarMeasure] (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) {ρ : ℝ → ℝ≥0∞}
    (hρ : Measurable ρ) :
    MeasurePreserving
      (fun z ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z)) := by
  have hH : Measurable (hamiltonian U) :=
    measurable_hamiltonian (continuous_iff_continuousAt.2 fun q ↦ (hU q).continuousAt).measurable
  have h := (measurePreserving_momentumFlip_comp_globalSolution (μ := μ) hv t).withDensity_comp
    (hρ.comp hH).aemeasurable
  simpa only [Function.comp_def, hamiltonian_momentumFlip, hamiltonian_globalSolution hU] using h

end Canonical

end TauCeti

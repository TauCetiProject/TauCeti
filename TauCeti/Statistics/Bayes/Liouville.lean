/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.HamiltonianFlow
import TauCeti.Dynamics.Ergodic.MeasurePreserving.Limit
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Statistics.Bayes.Leapfrog.Convergence

/-!
# Liouville's theorem for a separable Hamiltonian

Hamilton's equations `q' = p`, `p' = -∇U q` preserve volume in phase space. Here this is proved for
the field `(q, p) ↦ (p, -g q)` on `E × E`, for any `g : E → E` for which the field is Lipschitz: `g`
need not be a gradient, nor differentiable.

The proof avoids the derivative of the flow. Every leapfrog step is a composition of shears, so it
preserves volume. Since `n` steps of size `t / n` converge pointwise to the flow for time `t`, and
the inverse steps converge to the inverse of the flow, the flow preserves volume as well, by
`Filter.Eventually.measurePreserving_of_tendsto_of_rightInverse`. Convergence alone would only show
that the flow does not increase volume.

## Main results

* `LipschitzWith.measurePreserving_globalSolution_separableHamiltonianField`: **Liouville's
  theorem**.
* `TauCeti.measurePreserving_globalSolution_withDensity_hamiltonian`: if `g` is the gradient of `U`,
  the flow preserves every measure whose density is a function of the energy `U q + ‖p‖² / 2`,
  measurable or not, for instance the canonical ensemble with density `exp (-β H)`.
* The same holds for the flow followed by the momentum flip, the reversible map used by Hamiltonian
  Monte Carlo: `LipschitzWith.measurePreserving_momentumFlip_comp_globalSolution` and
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

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {g : E → E} {K : ℝ≥0}

/-- **Liouville's theorem.** The flow of Hamilton's equations preserves volume in phase space: if
the field `(q, p) ↦ (p, -g q)` is Lipschitz, then its flow for every time `t` preserves `μ.prod μ`
for every additive Haar measure `μ` on the finite-dimensional space `E`. The map `g` need not be a
gradient, nor differentiable. -/
theorem _root_.LipschitzWith.measurePreserving_globalSolution_separableHamiltonianField
    {μ : Measure E} [μ.IsAddHaarMeasure] (hv : LipschitzWith K (separableHamiltonianField g))
    (t : ℝ) :
    MeasurePreserving (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
      (μ.prod μ) (μ.prod μ) := by
  have hg : Measurable g := hv.of_separableHamiltonianField.continuous.measurable
  have hΦ (t : ℝ) : Measurable fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t :=
    ((ODE.continuous_globalSolution _ hv).comp (by fun_prop : Continuous fun z ↦ (t, z))).measurable
  have hstep (s : ℝ) : ∀ᶠ n : ℕ in atTop,
      MeasurePreserving (leapfrogStep g (s / n))^[n] (μ.prod μ) (μ.prod μ) :=
    .of_forall fun n ↦ (measurePreserving_leapfrogStep hg _).iterate n
  refine (hstep t).measurePreserving_of_tendsto_of_rightInverse (hstep (-t)) (hΦ t)
    (.of_forall fun z ↦ ?_) (.of_forall (hv.tendsto_iterate_leapfrogStep t))
    (.of_forall (hv.tendsto_iterate_leapfrogStep (-t)))
  rw [Function.comp_apply, id_eq, ← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]

/-- The flow of Hamilton's equations followed by the momentum flip preserves volume in phase
space. By `TauCeti.involutive_momentumFlip_comp_globalSolution` it is an involution. -/
theorem _root_.LipschitzWith.measurePreserving_momentumFlip_comp_globalSolution {μ : Measure E}
    [μ.IsAddHaarMeasure]
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    MeasurePreserving
      (fun z ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t))
      (μ.prod μ) (μ.prod μ) :=
  measurePreserving_momentumFlip.comp
    (hv.measurePreserving_globalSolution_separableHamiltonianField t)

end Volume

section Canonical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {g : E → E} {K : ℝ≥0}

/-- The flow for time `t` is a measurable embedding, since the flow for time `-t` inverts it. -/
private theorem measurableEmbedding_globalSolution
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) :
    MeasurableEmbedding fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t := by
  have hΦ (t : ℝ) : Measurable fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t :=
    ((ODE.continuous_globalSolution _ hv).comp (by fun_prop : Continuous fun z ↦ (t, z))).measurable
  let e : E × E ≃ᵐ E × E :=
    { toFun z := ODE.globalSolution (separableHamiltonianField g) hv z t
      invFun z := ODE.globalSolution (separableHamiltonianField g) hv z (-t)
      left_inv z := by
        beta_reduce
        rw [← ODE.globalSolution_add, add_neg_cancel, ODE.globalSolution_zero]
      right_inv z := by
        beta_reduce
        rw [← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]
      measurable_toFun := hΦ t
      measurable_invFun := hΦ (-t) }
  exact e.measurableEmbedding

/-- **The flow preserves the canonical ensemble.** If `g` is the gradient of `U`, then the flow of
Hamilton's equations preserves every measure whose density is a function `ρ` of the energy, for
instance the canonical one, `ρ E = exp (-β E)`. The function `ρ` need not be measurable. -/
theorem measurePreserving_globalSolution_withDensity_hamiltonian {μ : Measure E}
    [μ.IsAddHaarMeasure] (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) (ρ : ℝ → ℝ≥0∞) :
    MeasurePreserving (fun z ↦ ODE.globalSolution (separableHamiltonianField g) hv z t)
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z)) := by
  have h := (hv.measurePreserving_globalSolution_separableHamiltonianField
    (μ := μ) t).withDensity_comp_of_measurableEmbedding (measurableEmbedding_globalSolution hv t)
    (ρ ∘ hamiltonian U)
  simpa only [Function.comp_def, hamiltonian_globalSolution hU] using h

/-- If `g` is the gradient of `U`, then the flow of Hamilton's equations followed by the momentum
flip preserves every measure whose density is a function `ρ` of the energy, measurable or not. -/
theorem measurePreserving_momentumFlip_comp_globalSolution_withDensity_hamiltonian {μ : Measure E}
    [μ.IsAddHaarMeasure] (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) (ρ : ℝ → ℝ≥0∞) :
    MeasurePreserving
      (fun z ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z))
      ((μ.prod μ).withDensity fun z ↦ ρ (hamiltonian U z)) := by
  have hm := hv.measurePreserving_momentumFlip_comp_globalSolution (μ := μ) t
  have h := hm.withDensity_comp_of_measurableEmbedding (MeasurableEquiv.ofInvolutive _
    (involutive_momentumFlip_comp_globalSolution hv t) hm.measurable).measurableEmbedding
    (ρ ∘ hamiltonian U)
  simpa only [Function.comp_def, hamiltonian_momentumFlip, hamiltonian_globalSolution hU] using h

end Canonical

end TauCeti

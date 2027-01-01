/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.InProbability
import TauCeti.Analysis.Convex.PointwiseConvergence

/-!
# Minimizers of random convex functions

Let `Zₙ` be random convex functions on a finite-dimensional real inner product space, defined on
finite measure spaces that vary with `n`, with `Zₙ(h) = -⟪Uₙ, h⟫ + ⟪A h, h⟫ / 2 + o_P(1)` for every
fixed `h`, where `A` is symmetric and invertible and `Uₙ` is bounded in probability. Then the
minimizers `αₙ` of `Zₙ` satisfy `αₙ = A⁻¹ Uₙ + o_P(1)`. Convexity replaces the uniform control of
the criterion that is needed for general M-estimators.

No measurability of `Zₙ`, `Uₙ` or `αₙ` is assumed: probabilities of events are outer measures.

## Main statements

* `TauCeti.tendstoInProbability_sub_symm_of_convexOn`.

## References

* N. L. Hjort and D. Pollard, *Asymptotics for minimisers of convex processes*, 1993,
  arXiv:1107.3806, Basic Corollary.

The statement is adapted from B. Braams, `lean-CKSD`, `CKSD/Asymptotics/ConvexArgmin/Basic.lean`
(`tendstoInMeasure_sub_of_convexOn_of_isMinOn`), <https://github.com/bjbraams/lean-CKSD>, which
works on one measure space.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace TauCeti

/-- **Minimizers of random convex functions with a quadratic approximation.** Let `Z n ω` be random
convex functions on a finite-dimensional real inner product space, on finite measure spaces that may
vary with `n`. Suppose that `U n` is bounded in probability, that `A` is a symmetric invertible
operator, and that `Z n h + ⟪U n, h⟫ → ⟪A h, h⟫ / 2` in probability for every `h`. If almost surely
`Z n (α n) ≤ Z n (A⁻¹ (U n))` eventually, in particular if `α n` minimizes `Z n`, then
`α n - A⁻¹ (U n) → 0` in probability. -/
theorem tendstoInProbability_sub_symm_of_convexOn {κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {l : Filter κ} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Z : ∀ n, Ω n → E → ℝ} {U α : ∀ n, Ω n → E} {A : E ≃L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hZ : ∀ᶠ n in l, ∀ᵐ ω ∂P n, ConvexOn ℝ univ (Z n ω)) (hU : IsBoundedInProbabilityAlong P U l)
    (hlim : ∀ h, TendstoInProbability P (fun n ω ↦ Z n ω h + ⟪U n ω, h⟫_ℝ) l (⟪A h, h⟫_ℝ / 2))
    (hα : ∀ᶠ n in l, ∀ᵐ ω ∂P n, Z n ω (α n ω) ≤ Z n ω (A.symm (U n ω))) :
    TendstoInProbability P (fun n ω ↦ α n ω - A.symm (U n ω)) l 0 := by
  refine hU.tendstoInProbability_of_tendsto_measure_norm_le fun ε hε C _ ↦ ?_
  have hV := eventually_nhdsWithin_iff.1 (eventually_forall_norm_sub_symm_lt_of_convexOn hA C hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Topology.IsInducing.id.tendsto_measure_notMem_nhds_iff P
      (fun n ω h ↦ Z n ω h + ⟪U n ω, h⟫_ℝ) l (fun h ↦ ⟪A h, h⟫_ℝ / 2)).2
      (fun h ε hε ↦ tendstoInProbability_iff_dist.1 (hlim h) ε hε) _ hV)
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hZ, hα] with n hZn hαn
  refine measure_mono_ae ?_
  filter_upwards [hZn, hαn] with ω hω hαω ⟨hUC, hfar⟩ hmem
  have hconv : ConvexOn ℝ univ fun h ↦ Z n ω h + ⟪U n ω, h⟫_ℝ :=
    hω.add ((innerₗ E (U n ω)).convexOn convex_univ)
  rw [dist_zero_right] at hfar
  exact (hmem hconv (U n ω) hUC (α n ω) (by simpa using hαω)).not_ge hfar

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Eval
import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Newton
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.PairOfDefinition

/-!
# Newton's method with power-bounded data

`TauCeti.Huber.existsUnique_weightedEval_tateSeries_eq_zero` solves a system `F = 0` of restricted
power series over a chosen ring of definition. This file gives a form which does not mention a ring
of definition: the coefficients of `F`, the approximate solution `t` and the error terms are only
assumed to be power-bounded, and the solution is characterised by its images in other rings.

## Main results

* `TauCeti.Huber.exists_weightedEval_eq_zero_of_isPowerBounded`: an approximate solution `t` of
  `F = 0` with invertible Jacobian can be corrected to a solution `u`, and every continuous
  homomorphism to a complete Hausdorff Huber ring which sends `t` to a solution sends `u` and `t`
  to the same tuple.

## References

* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg (1996),
  Proposition 1.7.1.
-/

public section

open Filter Topology

namespace TauCeti.Huber

/-- **Newton's method with power-bounded data.** Let `F₁, …, F_N` be restricted power series in `N`
variables over a complete Hausdorff Huber ring `E` with a pseudouniformiser `ϖ`, and let `t` be a
tuple in `E`, with the coefficients of `F` and the entries of `t` power-bounded. Suppose that the
Jacobian of `F` at `t` has an inverse `w` with `ϖ ^ m * w` power-bounded, and that every `Fᵢ(t)` is
a power-bounded multiple of `ϖ ^ e` with `2 * m + 1 ≤ e`. Then there is a power-bounded tuple `u`
with `F(u) = 0`. Moreover `r u = r t` for every continuous homomorphism `r` from `E` to a complete
Hausdorff Huber ring such that `r (F(t)) = 0`. -/
theorem exists_weightedEval_eq_zero_of_isPowerBounded {E : Type*} [CommRing E] [UniformSpace E]
    [IsUniformAddGroup E] [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T0Space E]
    {ϖ : E} (hϖ : IsPseudoUniformizer ϖ) {N : ℕ} (F : Fin N → tateSeries N E)
    (hF : ∀ i ν, IsPowerBounded (MvPowerSeries.coeff ν (F i : MvPowerSeries (Fin N) E)))
    {t : Fin N → E} (ht : ∀ i, IsPowerBounded (t i)) {m e : ℕ} (hme : 2 * m + 1 ≤ e) {w : E}
    (hw : IsPowerBounded (ϖ ^ m * w))
    (hwJ : w * weightedEval (RingHom.id E) t
      (tateSeries.jacobian F : MvPowerSeries (Fin N) E) = 1)
    {s : Fin N → E} (hs : ∀ i, IsPowerBounded (s i))
    (hFt : ∀ i, weightedEval (RingHom.id E) t (F i : MvPowerSeries (Fin N) E) = ϖ ^ e * s i) :
    ∃ u : Fin N → E, (∀ i, IsPowerBounded (u i)) ∧
      (∀ i, weightedEval (RingHom.id E) u (F i : MvPowerSeries (Fin N) E) = 0) ∧
      ∀ {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
        [IsHuberRing C] [CompleteSpace C] [T0Space C] {r : E →+* C}, Continuous r →
        (∀ i, r (weightedEval (RingHom.id E) t (F i : MvPowerSeries (Fin N) E)) = 0) →
        ∀ l, r (u l) = r (t l) := by
  have _ : IsTateRing E := ⟨⟨ϖ, hϖ⟩⟩
  -- a ring of definition of `E` containing all the data
  obtain ⟨Q₀, hQ₀⟩ := exists_pairOfDefinition_forall_mem_tateSeriesPlus F hF
  let G : Set E := {ϖ, ϖ ^ m * w} ∪ (Set.range t ∪ Set.range s)
  have hG : IsBounded (Subring.closure G : Set E) := by
    refine isBounded_subringClosure ((Set.toFinite _).union
      ((Set.finite_range t).union (Set.finite_range s))) ?_
    rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [.of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent, hw, ht i, hs i]
  let Q := Q₀.enlargeSup _ hG
  have hGQ : G ⊆ Q.ringOfDefinition :=
    Subring.subset_closure.trans (Q₀.le_enlargeSup_right _ hG)
  have hFQ (i : Fin N) : F i ∈ tateSeriesPlus N E Q.ringOfDefinition :=
    mem_tateSeriesPlus_iff.mpr fun ν ↦
      Q₀.le_enlargeSup_left _ hG (mem_tateSeriesPlus_iff.mp (hQ₀ i) ν)
  let ϖQ : Q.ringOfDefinition := ⟨ϖ, hGQ (.inl (.inl rfl))⟩
  let tQ (l : Fin N) : Q.ringOfDefinition := ⟨t l, hGQ (.inr (.inl ⟨l, rfl⟩))⟩
  -- the scaled inverse of the Jacobian matrix at `t`
  have hwQ : ϖ ^ m * w ∈ Q.ringOfDefinition := hGQ (.inl (.inr rfl))
  have hJ (i j : Fin N) : weightedEval (RingHom.id E) t
      (MvPowerSeries.pderiv j (F i : MvPowerSeries (Fin N) E)) ∈ Q.ringOfDefinition := by
    rw [← tateSeries.coe_pderiv]
    exact weightedEval_mem Q.isClosed_ringOfDefinition
      (mem_tateSeriesPlus_iff.mp (tateSeries.pderiv_mem_tateSeriesPlus (hFQ i) j))
      fun l ↦ (tQ l).property
  have hM := tateSeries.adjugateJacobianMatrixInv_mul (φ := RingHom.id E)
    continuous_id.continuousAt ht F hJ hwQ
  rw [mul_assoc, hwJ, mul_one] at hM
  obtain ⟨u, ⟨hu_mod, hu_zero, -⟩, -⟩ := existsUnique_weightedEval_tateSeries_eq_zero Q ϖQ hϖ N F
    hFQ tQ m e hme _ hM fun i ↦ ⟨⟨s i, hGQ (.inr (.inr ⟨i, rfl⟩))⟩, hFt i⟩
  refine ⟨fun l ↦ u l, fun l ↦ Q.isBounded_ringOfDefinition.isPowerBounded_of_mem (u l).property,
    hu_zero, ?_⟩
  intro C _ _ _ _ _ _ _ r hr hrF l
  -- `r u` and `r t` are both solutions in `C` near `r t`, so they agree
  have hQr : IsBounded (Q.ringOfDefinition.map r : Set C) := by
    rw [Subring.coe_map]
    exact Q.isBounded_ringOfDefinition.image_of_isTateRing hr.continuousAt
  obtain ⟨QC⟩ := IsHuberRing.nonempty_pairOfDefinition (A := C)
  have hrQ : ∀ a ∈ Q.ringOfDefinition, r a ∈ (QC.enlargeSup _ hQr).ringOfDefinition :=
    fun a ha ↦ QC.le_enlargeSup_right _ hQr (Subring.mem_map.mpr ⟨a, ha, rfl⟩)
  have huniq := (map_weightedEval_tateSeries_eq_zero Q ϖQ hϖ (QC.enlargeSup _ hQr) hr hrQ F hFQ tQ
    _ hM hu_mod hu_zero).2.2 (fun l ↦ ⟨r (t l), hrQ _ (tQ l).property⟩) (fun l ↦ by simp [tQ])
      fun i ↦ by rw [← map_weightedEval_tateSeries hr ht, hrF]
  exact (congrArg Subtype.val (congrFun huniq l)).symm

end TauCeti.Huber

end

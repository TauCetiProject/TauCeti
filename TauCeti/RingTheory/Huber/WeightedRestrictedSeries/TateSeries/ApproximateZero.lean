/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
import TauCeti.RingTheory.Huber.AdicHom.Basic
import TauCeti.RingTheory.Huber.RingOfDefinition
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Eval
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Newton

/-!
# Approximate zeros of systems of restricted power series

Let `A` be a Tate ring, `φ : A → C` a continuous homomorphism to a complete Huber ring, and
`G₁, …, G_N` restricted power series in `N` variables with coefficients in a ring of definition of
`A`. This file states Newton's method for the zeros of the system `G` in `C` in terms of
power-bounded elements of `C`, without fixing a ring of definition of `C`: an approximate zero `t`
at which the Jacobian determinant divides a power of a pseudouniformiser, and at which the values
`Gᵢ(t)` are divisible by a sufficiently high power, is close to a zero, and to only one.

## Main results

* `TauCeti.Huber.continuousAt_weightedEval_tateSeries`: the value of a restricted series depends
  continuously on the point.
* `TauCeti.Huber.exists_weightedEval_tateSeries_eq_zero`: existence of a zero near an approximate
  zero.
* `TauCeti.Huber.eq_of_weightedEval_tateSeries_eq_zero`: its uniqueness.
* `TauCeti.Huber.map_weightedEval_tateSeries_comp`, `weightedEval_smul_tateSeries` and
  `tateSeries.jacobian_smul`: evaluation commutes with continuous homomorphisms and with
  multiplication by constants, and rescaling the equations rescales the Jacobian determinant.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of Mathematics
  E30, Vieweg (1996), §1.7.
* TauCetiRoadmap, AdicEtaleGeometry, A1.5, *etale-composition*.
-/

public section

open Topology Filter Pointwise

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsHuberRing C] [CompleteSpace C] [T2Space C]
  {φ : A →+* C} (hφ : Continuous φ) (P : PairOfDefinition A)

omit [CompleteSpace C] [T2Space C] [IsUniformAddGroup C] in
include hφ in
/-- A ring of definition of `C` containing the image of a given one of `A` and finitely many given
power-bounded elements. -/
private theorem exists_pairOfDefinition_map_mem {ι : Type*} [Finite ι] {t : ι → C}
    (ht : ∀ i, IsPowerBounded (t i)) :
    ∃ Q : PairOfDefinition C, (∀ a ∈ P.ringOfDefinition, φ a ∈ Q.ringOfDefinition) ∧
      ∀ i, t i ∈ Q.ringOfDefinition := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨Q, hQ, -⟩ := (IsAdicHom.of_isTateRing hφ).exists_pairOfDefinition_map_eq P
  refine ⟨Q.adjoin (Finset.univ.image t) (by simpa using ht), fun a ha ↦ ?_, fun i ↦ ?_⟩
  · rw [PairOfDefinition.adjoin_ringOfDefinition]
    exact Subring.subset_closure (.inl (hQ a ha))
  · rw [PairOfDefinition.adjoin_ringOfDefinition]
    exact Subring.subset_closure (.inr (by simp))

variable {N : ℕ}

omit [T2Space C] in
include hφ in
/-- **Evaluation of a restricted series is continuous in the point**, at a point with power-bounded
coordinates. -/
theorem continuousAt_weightedEval_tateSeries {g : tateSeries N A}
    (hg : g ∈ tateSeriesPlus N A P.ringOfDefinition) {x : Fin N → C}
    (hx : ∀ i, IsPowerBounded (x i)) :
    ContinuousAt (fun t ↦ weightedEval φ t (g : MvPowerSeries (Fin N) A)) x := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨Q, hPQ, hxQ⟩ := exists_pairOfDefinition_map_mem hφ P (t := fun o ↦ o.elim (φ ϖ) x)
    (Option.forall.mpr ⟨.of_isTopologicallyNilpotent (hϖ.map hφ).isTopologicallyNilpotent, hx⟩)
  have hϖQ : φ ϖ ∈ Q.ringOfDefinition := hxQ none
  have hu := (hϖ.map hφ).isUnit
  rw [ContinuousAt, tendsto_def]
  intro U hU
  have hU' : (weightedEval φ x (g : MvPowerSeries (Fin N) A) + ·) ⁻¹' U ∈ 𝓝 (0 : C) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨m, hm⟩ := Q.isBounded_ringOfDefinition.exists_pow_mul_subset
    (hϖ.map hφ).isTopologicallyNilpotent hU'
  have hmem (i : Fin N) : ∀ᶠ t in 𝓝 x, ↑(hu.unit⁻¹ ^ m) * (t i - x i) ∈ Q.ringOfDefinition := by
    have : Tendsto (fun t : Fin N → C ↦ ↑(hu.unit⁻¹ ^ m) * (t i - x i)) (𝓝 x) (𝓝 0) := by
      have : Continuous fun t : Fin N → C ↦ ↑(hu.unit⁻¹ ^ m) * (t i - x i) := by fun_prop
      simpa using this.tendsto x
    exact this.eventually_mem (Q.isOpen_ringOfDefinition.mem_nhds (zero_mem _))
  filter_upwards [eventually_all.mpr hmem] with t ht
  have hsub (i) : t i - x i = φ ϖ ^ m * (↑(hu.unit⁻¹ ^ m) * (t i - x i)) := by
    rw [← mul_assoc]; simp [← mul_pow]
  have htQ (i) : t i ∈ Q.ringOfDefinition := by
    rw [← sub_add_cancel (t i) (x i), hsub]
    exact add_mem (mul_mem (pow_mem hϖQ m) (ht i)) (hxQ (some i))
  obtain ⟨r, hr, h⟩ := Set.mem_smul_set.mp (weightedEval_sub_mem_pow_smul Q (ϖ := ⟨φ ϖ, hϖQ⟩) hu
    (mem_weightedRestrictedSubring.mp (tateSeries.mapRingHom hφ g).property)
    (mem_tateSeriesPlus_iff.mp (tateSeries.mapRingHom_mem_tateSeriesPlus hφ hPQ hg))
    (t := fun i ↦ ⟨x i, hxQ (some i)⟩) (u := fun i ↦ ⟨t i, htQ i⟩) (m := m)
    fun i ↦ ⟨⟨_, ht i⟩, Subtype.ext (hsub i)⟩)
  simp only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq] at h
  have := hm (Set.mul_mem_mul rfl hr)
  rw [Set.mem_preimage, ← sub_add_cancel (weightedEval φ t _) (weightedEval φ x _), add_comm, ← h]
  exact this

omit [IsTateRing A] [T2Space C] in
/-- Continuous ring homomorphisms commute with the evaluation of restricted series at tuples of
power-bounded elements, along any continuous homomorphism on coefficients. -/
theorem map_weightedEval_tateSeries_comp [IsHuberRing A]
    {C' : Type*} [CommRing C'] [TopologicalSpace C'] [NonarchimedeanRing C'] [T2Space C']
    {ψ : C →+* C'} (hφ : Continuous φ) (hψ : Continuous ψ) {x : Fin N → C}
    (hx : ∀ i, IsPowerBounded (x i)) (g : tateSeries N A) :
    ψ (weightedEval φ x (g : MvPowerSeries (Fin N) A)) =
      weightedEval (ψ.comp φ) (fun i ↦ ψ (x i)) (g : MvPowerSeries (Fin N) A) := by
  simpa only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq,
    RingHom.id_comp] using map_weightedEval_tateSeries hψ hx (tateSeries.mapRingHom hφ g)

omit [IsTateRing A] in
/-- Evaluation of restricted series is linear over the coefficient ring. -/
theorem weightedEval_smul_tateSeries [IsHuberRing A] (hφ : Continuous φ) {x : Fin N → C}
    (hx : ∀ i, IsPowerBounded (x i)) (a : A) (g : tateSeries N A) :
    weightedEval φ x (↑(a • g) : MvPowerSeries (Fin N) A) =
      φ a * weightedEval φ x (g : MvPowerSeries (Fin N) A) := by
  have hb := (isWeightBounded_one_weight_iff_forall_isPowerBounded φ x).mpr hx
  rw [← coe_weightedEvalHom isWeightFamily_one_weight hφ.continuousAt hb, Algebra.smul_def,
    map_mul, coe_weightedEvalHom, coe_weightedEvalHom, tateSeries.coe_algebraMap, weightedEval_C]

omit [IsTateRing A] in
/-- Rescaling the equations rescales the Jacobian determinant by the product of the factors. -/
theorem tateSeries.jacobian_smul [IsHuberRing A] (a : Fin N → A) (F : Fin N → tateSeries N A) :
    tateSeries.jacobian (fun i ↦ a i • F i) = (∏ i, a i) • tateSeries.jacobian F := by
  rw [tateSeries.jacobian_def, tateSeries.jacobian_def, Algebra.smul_def, map_prod,
    ← Matrix.det_mul_column]
  congr 1
  ext1 i j
  rw [tateSeries.jacobianMatrix_apply, map_smul, Matrix.of_apply, tateSeries.jacobianMatrix_apply,
    Algebra.smul_def]

variable {P} {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {G : Fin N → tateSeries N A}
  (hG : ∀ i, G i ∈ tateSeriesPlus N A P.ringOfDefinition)

include hφ hG in
/-- The data of Newton's method over a ring of definition of `C`. -/
private theorem adjugate_mul_jacobian {Q : PairOfDefinition C}
    (hPQ : ∀ a ∈ P.ringOfDefinition, φ a ∈ Q.ringOfDefinition) {t : Fin N → C}
    (ht : ∀ i, t i ∈ Q.ringOfDefinition) {d : C} (hd : d ∈ Q.ringOfDefinition) {k : ℕ}
    (hJ : d * weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = φ ϖ ^ k) :
    ∃ M : Matrix (Fin N) (Fin N) Q.ringOfDefinition, M.map Subtype.val *
        Matrix.of (fun i j ↦ weightedEval (RingHom.id C) (fun l ↦ t l)
          (MvPowerSeries.pderiv j
            (tateSeries.mapRingHom hφ (G i) : MvPowerSeries (Fin N) C))) =
      φ ϖ ^ k • (1 : Matrix (Fin N) (Fin N) C) := by
  have hmem (i j) : weightedEval φ t
      (MvPowerSeries.pderiv j (G i : MvPowerSeries (Fin N) A)) ∈ Q.ringOfDefinition := by
    rw [← tateSeries.coe_pderiv]
    exact weightedEval_mem Q.isClosed_ringOfDefinition (fun ν ↦ hPQ _
      (mem_tateSeriesPlus_iff.mp (tateSeries.pderiv_mem_tateSeriesPlus (hG i) j) ν)) ht
  refine ⟨tateSeries.adjugateJacobianMatrixInv Q.ringOfDefinition φ t G hmem hd, ?_⟩
  have h := tateSeries.adjugateJacobianMatrixInv_mul hφ.continuousAt
    (fun i ↦ Q.isBounded_ringOfDefinition.isPowerBounded_of_mem (ht i)) G hmem hd
  rw [hJ] at h
  rw [← h]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, ← tateSeries.coe_pderiv, ← tateSeries.coe_pderiv,
    tateSeries.pderiv_mapRingHom, tateSeries.coe_mapRingHom, weightedEval_map,
    RingHomCompTriple.comp_eq]

include hφ hϖ hG in
/-- **Newton's method at an approximate zero.** -/
theorem exists_weightedEval_tateSeries_eq_zero {t : Fin N → C} (ht : ∀ i, IsPowerBounded (t i))
    {d : C} (hd : IsPowerBounded d) {k e : ℕ} (hke : 2 * k + 1 ≤ e)
    (hJ : d * weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = φ ϖ ^ k)
    {r : Fin N → C} (hr : ∀ i, IsPowerBounded (r i))
    (hGt : ∀ i, weightedEval φ t (G i : MvPowerSeries (Fin N) A) = φ ϖ ^ e * r i) :
    ∃ s : Fin N → C, (∀ i, IsPowerBounded (s i)) ∧
      ∀ i, weightedEval φ (fun j ↦ t j + φ ϖ ^ (e - k) * s j)
        (G i : MvPowerSeries (Fin N) A) = 0 := by
  have hϖ' := hϖ.map hφ
  obtain ⟨Q, hPQ, hQ⟩ := exists_pairOfDefinition_map_mem hφ P
    (t := Sum.elim (Sum.elim t r) ![φ ϖ, d]) (by
      simp [ht, hr, hd, Fin.forall_fin_two,
        IsPowerBounded.of_isTopologicallyNilpotent hϖ'.isTopologicallyNilpotent])
  have hϖQ : φ ϖ ∈ Q.ringOfDefinition := hQ (.inr 0)
  obtain ⟨M, hM⟩ := adjugate_mul_jacobian hφ hG hPQ (fun i ↦ hQ (.inl (.inl i))) (hQ (.inr 1)) hJ
  obtain ⟨u, ⟨-, hu0, hu⟩, -⟩ := existsUnique_weightedEval_tateSeries_eq_zero Q ⟨φ ϖ, hϖQ⟩ hϖ' N
    (fun i ↦ tateSeries.mapRingHom hφ (G i))
    (fun i ↦ tateSeries.mapRingHom_mem_tateSeriesPlus hφ hPQ (hG i))
    (fun i ↦ ⟨t i, hQ (.inl (.inl i))⟩) k e hke M hM
    (fun i ↦ ⟨⟨r i, hQ (.inl (.inr i))⟩, by
      simpa only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq] using
        hGt i⟩)
  choose s hs using hu
  refine ⟨fun i ↦ s i, fun i ↦ Q.isBounded_ringOfDefinition.isPowerBounded_of_mem (s i).property,
    fun i ↦ ?_⟩
  have hus : (fun j ↦ (u j : C)) = fun j ↦ t j + φ ϖ ^ (e - k) * s j := funext fun j ↦ by
    have := congrArg Subtype.val (hs j)
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_pow] at this
    rw [← this, add_sub_cancel]
  have := hu0 i
  simpa only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq, hus] using
    this

include hφ hϖ hG in
/-- **Local uniqueness of zeros near a point with invertible Jacobian.** -/
theorem eq_of_weightedEval_tateSeries_eq_zero {t : Fin N → C} (ht : ∀ i, IsPowerBounded (t i))
    {d : C} (hd : IsPowerBounded d) {k : ℕ}
    (hJ : d * weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = φ ϖ ^ k)
    {u v r s : Fin N → C} (hr : ∀ i, IsPowerBounded (r i)) (hs : ∀ i, IsPowerBounded (s i))
    (hu : ∀ i, u i = t i + φ ϖ ^ (k + 1) * r i) (hv : ∀ i, v i = t i + φ ϖ ^ (k + 1) * s i)
    (hu0 : ∀ i, weightedEval φ u (G i : MvPowerSeries (Fin N) A) = 0)
    (hv0 : ∀ i, weightedEval φ v (G i : MvPowerSeries (Fin N) A) = 0) : u = v := by
  have hϖ' := hϖ.map hφ
  obtain ⟨Q, hPQ, hQ⟩ := exists_pairOfDefinition_map_mem hφ P
    (t := Sum.elim (Sum.elim t (Sum.elim r s)) ![φ ϖ, d]) (by
      simp [ht, hr, hs, hd, Fin.forall_fin_two,
        IsPowerBounded.of_isTopologicallyNilpotent hϖ'.isTopologicallyNilpotent])
  have hϖQ : φ ϖ ∈ Q.ringOfDefinition := hQ (.inr 0)
  have huQ (i) : u i ∈ Q.ringOfDefinition := hu i ▸ add_mem (hQ (.inl (.inl i)))
    (mul_mem (pow_mem hϖQ _) (hQ (.inl (.inr (.inl i)))))
  have hvQ (i) : v i ∈ Q.ringOfDefinition := hv i ▸ add_mem (hQ (.inl (.inl i)))
    (mul_mem (pow_mem hϖQ _) (hQ (.inl (.inr (.inr i)))))
  obtain ⟨M, hM⟩ := adjugate_mul_jacobian hφ hG hPQ (fun i ↦ hQ (.inl (.inl i))) (hQ (.inr 1)) hJ
  have h0 {w : Fin N → C} (h : ∀ i, weightedEval φ w (G i : MvPowerSeries (Fin N) A) = 0) (i) :
      weightedEval (RingHom.id C) (fun l ↦ w l)
        (tateSeries.mapRingHom hφ (G i) : MvPowerSeries (Fin N) C) = 0 := by
    simpa only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq] using h i
  have := eq_of_weightedEval_eq_zero Q (ϖ := ⟨φ ϖ, hϖQ⟩) hϖ'
    (F := fun i ↦ (tateSeries.mapRingHom hφ (G i) : MvPowerSeries (Fin N) C))
    (fun i ↦ mem_weightedRestrictedSubring.mp (tateSeries.mapRingHom hφ (G i)).property)
    (fun i ↦ mem_tateSeriesPlus_iff.mp (tateSeries.mapRingHom_mem_tateSeriesPlus hφ hPQ (hG i)))
    (t := fun i ↦ ⟨t i, hQ (.inl (.inl i))⟩) hM (u := fun i ↦ ⟨u i, huQ i⟩)
    (u' := fun i ↦ ⟨v i, hvQ i⟩)
    (fun i ↦ ⟨⟨r i, hQ (.inl (.inr (.inl i)))⟩, Subtype.ext (by simp [hu i])⟩)
    (h0 hu0)
    (fun i ↦ ⟨⟨s i, hQ (.inl (.inr (.inr i)))⟩, Subtype.ext (by simp [hv i])⟩)
    (h0 hv0)
  exact funext fun i ↦ congrArg Subtype.val (congrFun this i)

end TauCeti.Huber

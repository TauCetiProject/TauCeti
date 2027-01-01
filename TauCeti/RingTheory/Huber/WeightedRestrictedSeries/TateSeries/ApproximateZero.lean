/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
import TauCeti.RingTheory.Huber.AdicHom.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Eval
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Newton

/-!
# Approximate zeros of systems of restricted power series

Let `A` be a Tate ring, `φ : A → C` a continuous homomorphism to a complete Hausdorff Huber ring,
and `G₁, …, G_N` restricted power series in `N` variables with coefficients in a ring of definition
of `A`. This file states Newton's method for the zeros of the system `G` in `C` in terms of
power-bounded elements of `C`, without fixing a ring of definition of `C`: an approximate zero `t`
at which the Jacobian determinant divides a power of a pseudouniformiser, and at which the values
`Gᵢ(t)` are divisible by a sufficiently high power, is close to a zero, and to only one.

## Main results

* `TauCeti.Huber.continuousAt_weightedEval_tateSeries`: the value of a restricted series depends
  continuously on the point.
* `TauCeti.Huber.exists_weightedEval_tateSeries_eq_zero`: existence of a zero near an approximate
  zero.
* `TauCeti.Huber.eq_of_weightedEval_tateSeries_eq_zero`: its uniqueness.
* `TauCeti.Huber.exists_approximateZero_mem_of_dense`: a zero with values in a complete Hausdorff
  field, at which the Jacobian determinant does not vanish, is approximated by approximate zeros
  with coordinates in a given dense subset.
* `TauCeti.Huber.exists_weightedEval_tateSeries_eq_zero_and_map_eq`: a field-valued zero close to
  the image of an approximate zero in a Huber pair is the image of a zero in this pair.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of Mathematics
  E30, Vieweg (1996), §1.7.
-/

public section

open Topology Filter Pointwise

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsHuberRing C] [CompleteSpace C] [T2Space C]
  {φ : A →+* C} (hφ : Continuous φ) (P : PairOfDefinition A)

variable {N : ℕ}

omit [T2Space C] in
include hφ in
/-- Evaluation along `φ : A → C` of a restricted series with coefficients in a ring of definition of
the Tate ring `A` is continuous at a point of the complete Huber ring `C` with power-bounded
coordinates. -/
private theorem continuousAt_weightedEval_of_mem_tateSeriesPlus {g : tateSeries N A}
    (hg : g ∈ tateSeriesPlus N A P.ringOfDefinition) {x : Fin N → C}
    (hx : ∀ i, IsPowerBounded (x i)) :
    ContinuousAt (fun t ↦ weightedEval φ t (g : MvPowerSeries (Fin N) A)) x := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨Q, hPQ, hxQ⟩ := (IsAdicHom.of_isTateRing hφ).exists_pairOfDefinition_map_mem P
    (t := fun o ↦ o.elim (φ ϖ) x)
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
  simp only [tateSeries.coe_mapRingHom, weightedEval_map, RingHomCompTriple.comp_eq,
    smul_eq_mul] at h
  have := hm (Set.mul_mem_mul rfl hr)
  rw [Set.mem_preimage, ← sub_add_cancel (weightedEval φ t _) (weightedEval φ x _), add_comm, ← h]
  simpa only [Set.mem_preimage] using this

include hφ in
/-- **Evaluation of a restricted series is continuous in the point.** Let `φ : A → C` be a
continuous homomorphism from a Tate ring to a complete Hausdorff Huber ring. Evaluation along `φ` of
a restricted series over `A` is continuous at every tuple of power-bounded elements of `C`. -/
theorem continuousAt_weightedEval_tateSeries (g : tateSeries N A) {x : Fin N → C}
    (hx : ∀ i, IsPowerBounded (x i)) :
    ContinuousAt (fun t ↦ weightedEval φ t (g : MvPowerSeries (Fin N) A)) x := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := exists_pow_smul_mem_tateSeriesPlus P.isOpen_ringOfDefinition
    hϖ.isTopologicallyNilpotent g
  have hu : IsUnit (φ (ϖ ^ n)) := (hϖ.isUnit.pow n).map φ
  refine ((continuousAt_const (y := (↑hu.unit⁻¹ : C))).mul
    (continuousAt_weightedEval_of_mem_tateSeriesPlus hφ P hn hx)).congr ?_
  filter_upwards [eventually_all.mpr fun i ↦ (continuous_apply i).continuousAt.eventually_mem
    ((isOpen_powerBoundedSubring C).mem_nhds
      (mem_powerBoundedSubring.mpr (hx i)))] with t ht
  rw [Pi.mul_apply, weightedEval_smul_tateSeries hφ fun i ↦ mem_powerBoundedSubring.mp (ht i),
    ← mul_assoc, IsUnit.val_inv_mul, one_mul]

variable {P} {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {G : Fin N → tateSeries N A}
  (hG : ∀ i, G i ∈ tateSeriesPlus N A P.ringOfDefinition)

include hφ hG in
/-- The data of Newton's method over a ring of definition `C₀` of `C` which contains the image of a
ring of definition `A₀` of `A`. Let `G` have coefficients in `A₀`, let `t` be a tuple in `C₀` and
`d ∈ C₀`, and suppose that `d * J(t) = φ(ϖ) ^ k` for the Jacobian determinant `J` of `G`. Then the
Jacobian matrix of `G` at `t` has a left inverse over `C₀` up to the factor `φ(ϖ) ^ k`. -/
private theorem exists_mul_jacobianMatrix_eq_pow_smul_one {Q : PairOfDefinition C}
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
/-- **Newton's method at an approximate zero.** Let `φ : A → C` be a continuous homomorphism from a
Tate ring to a complete Hausdorff Huber ring, `ϖ` a pseudouniformiser of `A`, and `G` a system of
`N` restricted series in `N` variables with coefficients in a ring of definition of `A`, evaluated
in `C` along `φ`. Let `t` be a tuple of power-bounded elements of `C` and suppose that
`d * J(t) = φ(ϖ) ^ k` for the Jacobian determinant `J` of `G` and a power-bounded `d`, and that
`Gᵢ(t) = φ(ϖ) ^ e * rᵢ` with `rᵢ` power-bounded and `2 * k + 1 ≤ e`. Then the system `G` has a zero
`t + φ(ϖ) ^ (e - k) * s` with `s` a tuple of power-bounded elements. -/
theorem exists_weightedEval_tateSeries_eq_zero {t : Fin N → C} (ht : ∀ i, IsPowerBounded (t i))
    {d : C} (hd : IsPowerBounded d) {k e : ℕ} (hke : 2 * k + 1 ≤ e)
    (hJ : d * weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = φ ϖ ^ k)
    {r : Fin N → C} (hr : ∀ i, IsPowerBounded (r i))
    (hGt : ∀ i, weightedEval φ t (G i : MvPowerSeries (Fin N) A) = φ ϖ ^ e * r i) :
    ∃ s : Fin N → C, (∀ i, IsPowerBounded (s i)) ∧
      ∀ i, weightedEval φ (fun j ↦ t j + φ ϖ ^ (e - k) * s j)
        (G i : MvPowerSeries (Fin N) A) = 0 := by
  have hϖ' := hϖ.map hφ
  obtain ⟨Q, hPQ, hQ⟩ := (IsAdicHom.of_isTateRing hφ).exists_pairOfDefinition_map_mem P
    (t := Sum.elim (Sum.elim t r) ![φ ϖ, d]) (by
      simp [ht, hr, hd, Fin.forall_fin_two,
        IsPowerBounded.of_isTopologicallyNilpotent hϖ'.isTopologicallyNilpotent])
  have hϖQ : φ ϖ ∈ Q.ringOfDefinition := hQ (.inr 0)
  obtain ⟨M, hM⟩ := exists_mul_jacobianMatrix_eq_pow_smul_one hφ hG hPQ
    (fun i ↦ hQ (.inl (.inl i))) (hQ (.inr 1)) hJ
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
/-- **Local uniqueness of zeros near a point with invertible Jacobian.** Let `φ : A → C` be a
continuous homomorphism from a Tate ring to a complete Hausdorff Huber ring, `ϖ` a pseudouniformiser
of `A`, and `G` a system of `N` restricted series in `N` variables with coefficients in a ring of
definition of `A`, evaluated in `C` along `φ`. Let `t` be a tuple of power-bounded elements of `C`
with `d * J(t) = φ(ϖ) ^ k` for the Jacobian determinant `J` of `G` and a power-bounded `d`. Then the
system `G` has at most one zero of the form `t + φ(ϖ) ^ (k + 1) * r` with `r` a tuple of
power-bounded elements. -/
theorem eq_of_weightedEval_tateSeries_eq_zero {t : Fin N → C} (ht : ∀ i, IsPowerBounded (t i))
    {d : C} (hd : IsPowerBounded d) {k : ℕ}
    (hJ : d * weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = φ ϖ ^ k)
    {u v r s : Fin N → C} (hr : ∀ i, IsPowerBounded (r i)) (hs : ∀ i, IsPowerBounded (s i))
    (hu : ∀ i, u i = t i + φ ϖ ^ (k + 1) * r i) (hv : ∀ i, v i = t i + φ ϖ ^ (k + 1) * s i)
    (hu0 : ∀ i, weightedEval φ u (G i : MvPowerSeries (Fin N) A) = 0)
    (hv0 : ∀ i, weightedEval φ v (G i : MvPowerSeries (Fin N) A) = 0) : u = v := by
  have hϖ' := hϖ.map hφ
  obtain ⟨Q, hPQ, hQ⟩ := (IsAdicHom.of_isTateRing hφ).exists_pairOfDefinition_map_mem P
    (t := Sum.elim (Sum.elim t (Sum.elim r s)) ![φ ϖ, d]) (by
      simp [ht, hr, hs, hd, Fin.forall_fin_two,
        IsPowerBounded.of_isTopologicallyNilpotent hϖ'.isTopologicallyNilpotent])
  have hϖQ : φ ϖ ∈ Q.ringOfDefinition := hQ (.inr 0)
  have huQ (i) : u i ∈ Q.ringOfDefinition := hu i ▸ add_mem (hQ (.inl (.inl i)))
    (mul_mem (pow_mem hϖQ _) (hQ (.inl (.inr (.inl i)))))
  have hvQ (i) : v i ∈ Q.ringOfDefinition := hv i ▸ add_mem (hQ (.inl (.inl i)))
    (mul_mem (pow_mem hϖQ _) (hQ (.inl (.inr (.inr i)))))
  obtain ⟨M, hM⟩ := exists_mul_jacobianMatrix_eq_pow_smul_one hφ hG hPQ
    (fun i ↦ hQ (.inl (.inl i))) (hQ (.inr 1)) hJ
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

/-! ### Approximate zeros and points with values in a field

Let `x` be a zero with values in a complete Hausdorff field. It is approximated by points of a given
dense subset, and it is the image of a zero in any complete Huber pair which contains an approximate
zero close to it. -/

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {L : Type*} [Field L] [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L]
  [IsHuberRing L] [CompleteSpace L] [T2Space L] {V : Pair L}

/-- **Approximating a zero.** Let `A` be a Tate ring, `L` a complete Hausdorff field and `φ : A → L`
continuous. Let `x` be a zero in `L⁺` of a system of restricted series over `A`, at which the
Jacobian determinant does not vanish. In a given dense subset of `L`, there are points `t` which are
close enough to `x` for Newton's method to apply at `t` and to lead back to `x`. -/
theorem exists_approximateZero_mem_of_dense
    {φ : A →+* L} (hφ : Continuous φ) {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    {N : ℕ} {G : Fin N → tateSeries N A} {x : Fin N → L} (hx : ∀ i, x i ∈ V.plus)
    (hx0 : ∀ i, weightedEval φ x (G i : MvPowerSeries (Fin N) A) = 0)
    (hJ : weightedEval φ x (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ≠ 0)
    {D : Set L} (hD : Dense D) :
    ∃ (k : ℕ) (t : Fin N → L), (∀ i, t i ∈ D) ∧ (∀ i, t i ∈ V.plus) ∧
      (∀ i, (x i - t i) / φ ϖ ^ (k + 1) ∈ V.plus) ∧
      weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ≠ 0 ∧
      φ ϖ ^ k / weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ∈ V.plus ∧
      ∀ i, weightedEval φ t (G i : MvPowerSeries (Fin N) A) / φ ϖ ^ (2 * k + 1) ∈ V.plus := by
  have hV := V.isRingOfIntegralElements.isOpen
  have hxb (i) := V.isRingOfIntegralElements.isPowerBounded_of_mem (hx i)
  have hJc := continuousAt_weightedEval_tateSeries hφ (tateSeries.jacobian G) hxb
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hϖ.map hφ).isTopologicallyNilpotent (hV.mem_nhds (zero_mem _))
    (weightedEval φ x (tateSeries.jacobian G : MvPowerSeries (Fin N) A))⁻¹
  have hplus : ∀ᶠ t in 𝓝 x, ∀ i, t i ∈ V.plus := eventually_all.mpr fun i ↦
    (continuous_apply i).continuousAt.eventually_mem (hV.mem_nhds (hx i))
  have hsub : ∀ᶠ t in 𝓝 x, ∀ i, (x i - t i) / φ ϖ ^ (k + 1) ∈ V.plus :=
    eventually_all.mpr fun i ↦ by
      have : Continuous fun t : Fin N → L ↦ (x i - t i) / φ ϖ ^ (k + 1) := by fun_prop
      exact this.continuousAt.eventually_mem (hV.mem_nhds (by simp))
  have hJV : ∀ᶠ t in 𝓝 x,
      φ ϖ ^ k / weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ∈ V.plus :=
    (continuousAt_const.div hJc hJ).eventually_mem
      (hV.mem_nhds (by simpa [div_eq_inv_mul] using hk))
  have hGV : ∀ᶠ t in 𝓝 x, ∀ i,
      weightedEval φ t (G i : MvPowerSeries (Fin N) A) / φ ϖ ^ (2 * k + 1) ∈ V.plus :=
    eventually_all.mpr fun i ↦
      ((continuousAt_weightedEval_tateSeries hφ (G i) hxb).div_const _).eventually_mem
        (hV.mem_nhds (by simp [hx0 i]))
  have hDx : ∃ᶠ t in 𝓝 x, t ∈ Set.univ.pi fun _ : Fin N ↦ D :=
    mem_closure_iff_frequently.mp (dense_pi Set.univ (fun _ _ ↦ hD) x)
  obtain ⟨t, htD, h1, h2, h3, h4, h5⟩ := (hDx.and_eventually
    (hplus.and (hsub.and ((hJc.eventually_ne hJ).and (hJV.and hGV))))).exists
  exact ⟨k, t, fun i ↦ htD i trivial, h1, h2, h3, h4, h5⟩

/-- **Lifting a zero from an approximation.** Let `x` be a zero in `L` of a system `G` of restricted
series, with coefficients in a ring of definition of the Tate ring `A`, let `η` be an
`(L, L⁺)`-valued point of a complete Hausdorff pair `(W, W⁺)` over `(A, A⁺)`, and let `t` be a tuple
in `W⁺` which is an approximate zero of `G` and whose image under `η` is close to `x`. Then `x` is
the image of a zero of `G` in `W⁺`. -/
theorem exists_weightedEval_tateSeries_eq_zero_and_map_eq {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    {Aplus : Pair A} {W : Type*} [CommRing W] [UniformSpace W] [IsUniformAddGroup W]
    [IsTopologicalRing W] [IsHuberRing W] [CompleteSpace W] [T2Space W] {Wplus : Pair W}
    {P : PairOfDefinition A} {N : ℕ} {G : Fin N → tateSeries N A}
    (hG : ∀ i, G i ∈ tateSeriesPlus N A P.ringOfDefinition) (y : Aplus.Hom Wplus) (η : Wplus.Hom V)
    {x : Fin N → L}
    (hx0 : ∀ i, weightedEval (η.comp y).toRingHom x (G i : MvPowerSeries (Fin N) A) = 0)
    {k : ℕ} {t r : Fin N → W} {j : W} (ht : ∀ i, t i ∈ Wplus.plus) (hj : j ∈ Wplus.plus)
    (hr : ∀ i, r i ∈ Wplus.plus)
    (hxt : ∀ i, (x i - η.toRingHom (t i)) / (η.comp y).toRingHom ϖ ^ (k + 1) ∈ V.plus)
    (hJ : j * weightedEval y.toRingHom t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) =
      y.toRingHom ϖ ^ k)
    (hGt : ∀ i, weightedEval y.toRingHom t (G i : MvPowerSeries (Fin N) A) =
      y.toRingHom ϖ ^ (2 * k + 1) * r i) :
    ∃ v : Fin N → W, (∀ i, v i ∈ Wplus.plus) ∧
      (∀ i, weightedEval y.toRingHom v (G i : MvPowerSeries (Fin N) A) = 0) ∧
        ∀ i, η.toRingHom (v i) = x i := by
  have hy := y.continuous_toRingHom
  have : IsTateRing W := .of_continuous hy
  have hb {a : W} (ha : a ∈ Wplus.plus) : IsPowerBounded a :=
    Wplus.isRingOfIntegralElements.isPowerBounded_of_mem ha
  have hbV {a : L} (ha : a ∈ V.plus) : IsPowerBounded a :=
    V.isRingOfIntegralElements.isPowerBounded_of_mem ha
  obtain ⟨s, hs, hs0⟩ := exists_weightedEval_tateSeries_eq_zero hy hϖ hG (fun i ↦ hb (ht i))
    (hb hj) (Nat.le_refl (2 * k + 1)) hJ (fun i ↦ hb (hr i)) hGt
  rw [show 2 * k + 1 - k = k + 1 by omega] at hs0
  let v (i) := t i + y.toRingHom ϖ ^ (k + 1) * s i
  have hv (i) : v i ∈ Wplus.plus := add_mem (ht i) <|
    Wplus.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent <| by
      rw [mul_comm]
      exact (hs i).isTopologicallyNilpotent_mul
        ((hϖ.map hy).isTopologicallyNilpotent.pow k.succ_ne_zero)
  refine ⟨v, hv, hs0, congrFun ?_⟩
  refine eq_of_weightedEval_tateSeries_eq_zero (k := k) (d := η.toRingHom j)
    (r := fun i ↦ η.toRingHom (s i))
    (s := fun i ↦ (x i - η.toRingHom (t i)) / (η.comp y).toRingHom ϖ ^ (k + 1))
    (η.comp y).continuous_toRingHom hϖ hG (fun i ↦ hbV (η.map_mem_plus _ (ht i)))
    (hbV (η.map_mem_plus _ hj)) ?_
    (fun i ↦ (hs i).map_of_isPseudoUniformizer (hϖ.map hy) η.continuous_toRingHom.continuousAt)
    (fun i ↦ hbV (hxt i)) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) hx0
  · rw [← η.map_weightedEval_tateSeries y ht, ← map_mul, hJ, map_pow,
      Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  · simp only [v, map_add, map_mul, map_pow, Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (hϖ.isUnit.map _).ne_zero), add_sub_cancel]
  · rw [← η.map_weightedEval_tateSeries y hv, hs0 i, map_zero]

end TauCeti.Huber

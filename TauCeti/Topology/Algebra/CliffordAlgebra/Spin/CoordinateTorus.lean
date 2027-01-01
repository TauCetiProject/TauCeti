/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Rotation
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
import TauCeti.Topology.Algebra.Monoid

/-!
# Coordinate rotations in the compact Spin group

For the negative squared norm on a finite family of complex lines, multiply the commuting
Spin circles of the oriented coordinate planes. The resulting torus parametrization has
vector weights twice the coordinate weights. Its kernel is the group of even sign changes.

The convention is `Q v = -‖v‖²`, with each real plane oriented by `(1, I)`. Thus the
positive half-angle projects to the positive rotation. A single full turn lifts to the
central sign, while two simultaneous full turns lift to the identity. For an empty index
type the native Clifford Spin group is trivial.

## Main results

* `CliffordAlgebra.spinVectorAction_spinCoordinateTorus` computes the vector weights
  pulled back to the parameter torus.
* `CliffordAlgebra.spinCoordinateTorus_eq_one_iff` computes the kernel.
* `CliffordAlgebra.mem_range_spinCoordinateTorus_iff` identifies the image with the
  full preimage of the diagonal rotation torus.
-/

public section

noncomputable section

namespace CliffordAlgebra

variable {κ : Type*} [Fintype κ]
variable {Q : QuadraticForm ℝ (EuclideanSpace ℂ κ)} (hQ : ∀ v, Q v = -‖v‖ ^ 2)

section

variable [DecidableEq κ]

include hQ in
private theorem isOrtho_single_one_single_I (i : κ) :
    Q.IsOrtho (EuclideanSpace.single i 1) (EuclideanSpace.single i Complex.I) := by
  rw [QuadraticMap.isOrtho_iff_inner_eq_zero hQ, PiLp.inner_single_left]
  simp [Complex.inner]

include hQ in
private theorem map_single_one_mul_map_single_I (i : κ) :
    Q (EuclideanSpace.single i 1) * Q (EuclideanSpace.single i Complex.I) = 1 := by
  simp [hQ]

private def coordCircle (i : κ) : Circle →* spinGroup Q :=
  spinCircle Q _ _ (isOrtho_single_one_single_I hQ i)
    (map_single_one_mul_map_single_I hQ i)

private theorem spinVectorAction_coordCircle_single_of_ne {i j : κ} (hij : j ≠ i)
    (z : Circle) (x : ℂ) :
    spinVectorAction Q (coordCircle hQ i z) (EuclideanSpace.single j x) =
      EuclideanSpace.single j x := by
  have ho (a : ℂ) : Q.IsOrtho (EuclideanSpace.single i a) (EuclideanSpace.single j x) := by
    rw [QuadraticMap.isOrtho_iff_inner_eq_zero hQ, PiLp.inner_single_left]
    simp [Ne.symm hij]
  exact spinVectorAction_spinCircle_of_isOrtho _ _ (ho _) (ho _) z

private theorem pairwise_commute_coordCircle :
    Pairwise fun i j ↦ ∀ z w, Commute (coordCircle hQ i z) (coordCircle hQ j w) := by
  intro i j hij z w
  have hc (x : ℂ) : Commute (coordCircle hQ i z : CliffordAlgebra Q)
      (CliffordAlgebra.ι Q (EuclideanSpace.single j x)) := by
    have e := ι_spinVectorAction_apply_mul Q (coordCircle hQ i z) (EuclideanSpace.single j x)
    rw [spinVectorAction_coordCircle_single_of_ne hQ hij.symm] at e
    exact e.symm
  refine Subtype.ext ?_
  simp only [Submonoid.coe_mul]
  unfold coordCircle
  rw [coe_spinCircle (isOrtho_single_one_single_I hQ j)]
  exact ((Algebra.commute_algebraMap_right _ _).add_right
    (((hc 1).mul_right (hc Complex.I)).smul_right _)).eq

private theorem spinVectorAction_coordCircle_single (i : κ) (z : Circle) (x : ℂ) :
    spinVectorAction Q (coordCircle hQ i z) (EuclideanSpace.single i x) =
      EuclideanSpace.single i ((z : ℂ) ^ 2 * x) := by
  have hx : (EuclideanSpace.single i x : EuclideanSpace ℂ κ) =
      x.re • EuclideanSpace.single i 1 + x.im • EuclideanSpace.single i Complex.I := by
    ext j
    by_cases hj : j = i <;> simp [hj, Complex.real_smul]
  rw [hx, map_add, map_smul, map_smul]
  unfold coordCircle
  rw [spinVectorAction_spinCircle_left, spinVectorAction_spinCircle_right, hQ, hQ]
  ext j
  by_cases hj : j = i
  · apply Complex.ext <;> simp [hj, Complex.real_smul] <;> ring
  · simp [hj]

end

/-- Multiply the commuting half-angle rotations of the complex coordinate lines. -/
def spinCoordinateTorus : (κ → Circle) →* spinGroup Q := by
  classical
  exact MonoidHom.noncommPiCoprod (coordCircle hQ) (pairwise_commute_coordCircle hQ)

open Classical in
private theorem spinVectorAction_spinCoordinateTorus_single (z : κ → Circle) (j : κ)
    (x : ℂ) :
    spinVectorAction Q (spinCoordinateTorus hQ z) (EuclideanSpace.single j x) =
      EuclideanSpace.single j ((z j : ℂ) ^ 2 * x) := by
  induction z using Pi.mulSingle_induction generalizing x with
  | one => simp [spinVectorAction_one]
  | mul f g hf hg =>
    rw [map_mul, spinVectorAction_mul, mul_apply_eq_comp, hg, hf]
    simp [mul_pow, mul_assoc]
  | mulSingle i w =>
    unfold spinCoordinateTorus
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    by_cases h : j = i
    · subst j
      rw [Pi.mulSingle_eq_same, spinVectorAction_coordCircle_single]
    · rw [Pi.mulSingle_eq_of_ne h, spinVectorAction_coordCircle_single_of_ne hQ h]
      simp

/-- The Spin covering squares each circle coordinate in the vector representation. -/
theorem spinVectorAction_spinCoordinateTorus (z : κ → Circle) (x : EuclideanSpace ℂ κ) (i : κ) :
    spinVectorAction Q (spinCoordinateTorus hQ z) x i = (z i : ℂ) ^ 2 * x i := by
  classical
  conv_lhs => rw [← PiLp.univ_sum_single x, map_sum]
  simp [spinVectorAction_spinCoordinateTorus_single, WithLp.ofLp_sum, Finset.sum_apply]

/-- The torus parametrization is continuous in all coordinates jointly. -/
@[fun_prop]
theorem continuous_spinCoordinateTorus : Continuous (spinCoordinateTorus hQ) := by
  classical
  exact MonoidHom.continuous_noncommPiCoprod (pairwise_commute_coordCircle hQ)
    fun _ ↦ continuous_spinCircle Q _ _

/-- A tuple of signs acts in the Clifford algebra by the parity of the total exponent. -/
theorem coe_spinCoordinateTorus_neg_one_pow (w : κ → ℕ) :
    (spinCoordinateTorus hQ (fun i ↦ (-1) ^ w i) : CliffordAlgebra Q) =
      (-1) ^ ∑ i, w i := by
  classical
  induction w using Pi.single_induction with
  | zero =>
    have h : (fun i ↦ (-1 : Circle) ^ (0 : κ → ℕ) i) = 1 := by
      funext i
      simp
    rw [h, map_one]
    simp
  | add f g hf hg =>
    have h : (fun i ↦ (-1 : Circle) ^ (f + g) i) =
        (fun i ↦ (-1 : Circle) ^ f i) * (fun i ↦ (-1 : Circle) ^ g i) := by
      ext
      simp [pow_add]
    rw [h, map_mul, Submonoid.coe_mul, hf, hg]
    simp [Finset.sum_add_distrib, pow_add]
  | single i n =>
    have h : (fun j ↦ (-1 : Circle) ^ Pi.single i n j) = Pi.mulSingle i ((-1 : Circle) ^ n) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [h, spinCoordinateTorus, MonoidHom.noncommPiCoprod_mulSingle, map_pow]
    simp [coordCircle, Pi.single_apply]

/-- The kernel consists of sign changes with an even number of minus signs. -/
theorem spinCoordinateTorus_eq_one_iff (z : κ → Circle) :
    spinCoordinateTorus hQ z = 1 ↔ (∀ i, z i ^ 2 = 1) ∧ ∏ i, z i = 1 := by
  classical
  have hs (h : spinCoordinateTorus hQ z = 1) (i : κ) : z i ^ 2 = 1 := by
    have e := spinVectorAction_spinCoordinateTorus hQ z (EuclideanSpace.single i 1) i
    rw [h, spinVectorAction_one] at e
    apply Circle.coe_eq_one.mp
    simpa [Circle.coe_pow] using e.symm
  by_cases hz : ∀ i, z i ^ 2 = 1
  · have hh (i : κ) : ∃ n : ℕ, z i = (-1) ^ n := by
      rcases (Circle.sq_eq_one_iff _).1 (hz i) with h | h
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    choose w hw using hh
    rw [and_iff_right hz, show z = _ from funext hw, ← Subtype.coe_inj,
      coe_spinCoordinateTorus_neg_one_pow, Submonoid.coe_one, Finset.prod_pow_eq_pow_sum]
    rw [neg_one_pow_eq_one_iff_even, neg_one_pow_eq_one_iff_even]
    · intro he
      have hn : (-1 : ℂ) = 1 := congrArg (fun x : Circle ↦ (x : ℂ)) he
      norm_num at hn
    · intro he
      apply (by norm_num : (-1 : ℝ) ≠ 1)
      apply algebraMap_injective Q
      simpa using he
  · exact iff_of_false (fun h ↦ hz (hs h)) (fun h ↦ hz h.1)

/-- The parametrization reaches the full inverse image of the diagonal rotation torus
under the Spin covering. -/
theorem mem_range_spinCoordinateTorus_iff (g : spinGroup Q) :
    g ∈ (spinCoordinateTorus hQ).range ↔
      ∃ z : κ → Circle, ∀ (x : EuclideanSpace ℂ κ) (i : κ),
        spinVectorAction Q g x i = (z i : ℂ) * x i := by
  classical
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨fun i ↦ w i ^ 2, fun x i ↦ ?_⟩
    rw [spinVectorAction_spinCoordinateTorus, Circle.coe_pow]
  · rintro ⟨z, hz⟩
    obtain (h | h) := isEmpty_or_nonempty κ
    · have : Subsingleton (EuclideanSpace ℂ κ) :=
        ⟨fun _ _ ↦ PiLp.ext fun i ↦ isEmptyElim i⟩
      refine ⟨1, (spinToSpecialOrthogonal_bijective_of_subsingleton Q).1 ?_⟩
      exact Subsingleton.elim _ _
    choose w hw using fun i ↦ (z i).exists_pow_nat_eq two_ne_zero
    have he : spinToSpecialOrthogonal Q g =
        spinToSpecialOrthogonal Q (spinCoordinateTorus hQ w) := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      ext i
      rw [coe_spinToSpecialOrthogonal_apply, coe_spinToSpecialOrthogonal_apply,
        spinVectorAction_spinCoordinateTorus, hz, ← Circle.coe_pow, hw]
    have hn := QuadraticForm.nondegenerate_of_eq_neg_norm_sq hQ
    rcases eq_or_eq_negOne_mul_of_spinToSpecialOrthogonal_eq Q hn _ _ he with hg | hg
    · exact ⟨w, hg.symm⟩
    obtain ⟨i⟩ := h
    refine ⟨Pi.mulSingle i (-1) * w, ?_⟩
    rw [hg, map_mul]
    congr 1
    rw [spinCoordinateTorus, MonoidHom.noncommPiCoprod_mulSingle, coordCircle,
      spinCircle_neg_one]

end CliffordAlgebra

end

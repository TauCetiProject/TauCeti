/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Order
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Dominance
import TauCeti.Dynamics.PeriodicPts.Basic

/-!
# Newton slopes of the lifts of elements of the Iwahori–Weyl group

Let `σ` be an endomorphism of a field `L` which fixes `u ∈ Lˣ`. The lift of an element `w` of the
Iwahori–Weyl group `ℤ ^ n ⋊ S_n` for `u` is a monomial matrix in `GL_n(L)`
(`TauCeti.GeneralLinear.iwahoriWeylLift`). A power of `w` is a translation, and the Newton slopes of
the lift are read off from it. If `σ` preserves a valuation `v` with `v u ≠ 1`, these slopes
determine the dominant Newton point of `w`, and the Newton order on the classes of the lifts is the
dominance order on the dominant Newton points. It follows that the lifts of two straight elements
are `σ`-conjugate in `GL_n(L)` exactly when the elements are conjugate in the Iwahori–Weyl group.

## Main results

* `TauCeti.GeneralLinear.hasNewtonSlopes_mk_iwahoriWeylLift`: the Newton slopes of the lift of any
  element of the Iwahori–Weyl group.
* `TauCeti.GeneralLinear.dominantNewtonPoint_eq_of_hasNewtonSlopes`: elements whose lifts have the
  same Newton slopes have the same dominant Newton point.
* `TauCeti.GeneralLinear.hasNewtonSlopes_mk_iwahoriWeylLift_neg_dominantNewtonPoint`: the negatives
  of the coordinates of the dominant Newton point of `w` are a tuple of Newton slopes of the lift.
* `TauCeti.GeneralLinear.hasNewtonSlopes_mapIwahoriWeylLiftInv`: the coordinates of the dominant
  Newton point of a class are a tuple of Newton slopes of its image under
  `TauCeti.GeneralLinear.mapIwahoriWeylLiftInv`, the map given by the lifts for `u⁻¹`.
* `TauCeti.GeneralLinear.dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq`: elements whose lifts are
  `σ`-conjugate have the same dominant Newton point.
* `TauCeti.GeneralLinear.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_dominantNewtonPoint_eq`: if
  `σ` preserves a valuation `v` with `v u ≠ 1` and has elements of every minimal period, the lifts
  of two elements are `σ`-conjugate if and only if the elements have the same dominant Newton point.
* `TauCeti.GeneralLinear.newtonLE_mk_iwahoriWeylLift_iff`: the class of the lift of `w` lies
  below that of the lift of `w'` in the Newton order if and only if the dominant Newton point of `w`
  is below that of `w'`.
* `TauCeti.GeneralLinear.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight`: the lifts of
  straight elements are `σ`-conjugate if and only if the elements are conjugate.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 3.3.
-/

public section

open Equiv Function Matrix MonoidHom

namespace TauCeti.GeneralLinear

universe v

section Lift

variable {n : ℕ} {L : Type*} [Field L] {σ : L →+* L} {u : Lˣ} (hu : σ u = u)
  {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}

include hu

/-- **The Newton slopes of the lift of `w`**: if `w ^ m` is the translation by `x`, for some
`m ≠ 0`, then the slopes are the numbers `-x i / m`. Here `σ` fixes the element `u` which defines
the lift. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift {m : ℕ} {x : ULift.{v} (Fin n) → ℤ}
    (h : (diagonalRootDatum.{v} n).extendedAffineWeylGroup.subtype.IsNormTranslation
      (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) m x) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes
      (u : L) fun i ↦ ((-x (.up i) : ℤ) / m : ℚ) := by
  -- the `m`-th power of `w` is the translation by `x`
  have hw : (MonoidHom.id _).twistedNorm m w = .inl fun i ↦ .ofAdd (x (.up i)) := by
    refine (diagonalExtendedAffineWeylGroupMulEquiv.{v} n).injective ?_
    rw [diagonalExtendedAffineWeylGroupMulEquiv_inl]
    exact (map_twistedNorm (diagonalExtendedAffineWeylGroupMulEquiv.{v} n).toMonoidHom
      (τ' := .id _) (fun _ ↦ by simp) m w).trans
        (RootPairing.twistedNorm_eq_cocharacterTranslation h)
  refine TwistedConjClasses.hasNewtonSlopes_mk.2
    (LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal (Pi.basisFun L _) h.ne_zero ?_)
  rw [toMatrix_basisFun_mulVecSemilinear, ← Units.coeHom_apply,
    ← map_twistedNorm (Units.coeHom _) (τ := GeneralLinearGroup.map σ) (fun g ↦ by ext; simp),
    ← map_twistedNorm (iwahoriWeylLift u) (τ := .id _)
      (fun g ↦ by rw [map_iwahoriWeylLift_of_apply_eq hu, id_apply]), hw]
  simp [iwahoriWeylLift_inl]

/-- **Elements whose lifts have the same Newton slopes have the same dominant Newton point.** Here
`σ` fixes the element `u` which defines the lifts and preserves a valuation `v` with `v u ≠ 1`. -/
theorem dominantNewtonPoint_eq_of_hasNewtonSlopes {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x)
    (hvu : v u ≠ 1) (b : (diagonalRootDatum.{v} n).Base) {s : Fin n → ℚ}
    (hs : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes
      (u : L) s)
    (hs' : (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w')).HasNewtonSlopes
      (u : L) s) :
    b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  have := (diagonalRootDatum.{v} n).finite_weylGroup_of_isCrystallographic
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  obtain ⟨m, x, x', hx, hx'⟩ := exists_isNormTranslation_and
    (RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp))
    (RootPairing.exists_isNormTranslation (σ := .id _) (w := e w') (by simp))
  -- the translation vectors for a common exponent agree up to a permutation `τ`
  obtain ⟨ε, rfl⟩ := hs.exists_equiv hv hvu (hasNewtonSlopes_mk_iwahoriWeylLift hu hx)
  obtain ⟨τ, hτ⟩ := ((TwistedConjClasses.hasNewtonSlopes_comp_equiv_iff ε).1 hs').exists_equiv
    hv hvu (hasNewtonSlopes_mk_iwahoriWeylLift hu hx')
  replace hτ (i) : x' (.up (τ i)) = x (.up i) := by
    have := congrFun hτ i
    rw [Function.comp_apply, div_left_inj₀ (Nat.cast_ne_zero.2 hx.ne_zero)] at this
    exact neg_injective (by exact_mod_cast this)
  -- so the conjugate of `w'` by `τ⁻¹` has the same norm as `w`
  have hlin : ((diagonalRootDatum.{v} n).extendedAffineWeylGroup.subtype (e (.inr τ⁻¹))).linear
      x' = x := by
    ext i
    rw [Subgroup.subtype_apply, diagonalExtendedAffineWeylGroupMulEquiv_linear_apply, ← hτ]
    simp
  have ht := hx'.mul_mul_inv (g := e (.inr τ⁻¹)) (by simp [IsPeriodicPt, IsFixedPt])
  rw [hlin] at ht
  rw [← b.dominantNewtonPoint_mul_mul_inv (e w') (g := e (.inr τ⁻¹)) (by simp),
    b.dominantNewtonPoint_eq_tmul hx, b.dominantNewtonPoint_eq_tmul ht]

/-- **Newton slopes of a lift from the dominant Newton point.** The negatives of the coordinates of
the dominant Newton point of `w` are a tuple of Newton slopes of the lift of `w` for `u`. Here `σ`
fixes the element `u`. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift_neg_dominantNewtonPoint
    (b : (diagonalRootDatum.{v} n).Base)
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes
      (u : L) fun i ↦ -TensorProduct.piScalarRight ℤ ℚ ℚ (ULift.{v} (Fin n))
        (b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w)) (.up i) := by
  have := (diagonalRootDatum.{v} n).finite_weylGroup_of_isCrystallographic
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  obtain ⟨m, x, hx⟩ := RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp)
  rw [b.dominantNewtonPoint_eq_tmul hx]
  -- the dominant representative of `x` arises from `x` by a permutation of the coordinates
  obtain ⟨g, hg⟩ := (diagonalRootDatum.{v} n).flip.dominantRepresentative_mem_orbit b.flip x
  obtain ⟨g, rfl⟩ := ((diagonalRootDatum.{v} n).weylGroupFlipEquiv).surjective g
  let f := (diagonalRootDatum.{v} n).weylGroupToExtendedAffine g
  have hτ (i) : x (.up ((e.symm f).right.symm i)) =
      (diagonalRootDatum.{v} n).flip.dominantRepresentative b.flip x (.up i) := by
    rw [← hg]
    refine (diagonalExtendedAffineWeylGroupMulEquiv_symm_apply_right_symm_apply f _ i).trans ?_
    simp [f, RootPairing.weylGroupFlipEquiv_smul]
  convert (TwistedConjClasses.hasNewtonSlopes_comp_equiv_iff (e.symm f).right.symm).2
    (hasNewtonSlopes_mk_iwahoriWeylLift hu hx) using 2 with i
  simp [TensorProduct.piScalarRight_apply, hτ, div_eq_mul_inv, mul_comm]

/-- **Newton slopes of the image of a class.** The coordinates of the dominant Newton point of a
class `c` are a tuple of Newton slopes of the image of `c`. If `σ` preserves a valuation `v` with
`v u ≠ 1`, the image has no other Newton slopes up to order, and so the map on classes preserves
Newton points. -/
theorem hasNewtonSlopes_mapIwahoriWeylLiftInv (b : (diagonalRootDatum.{v} n).Base)
    (c : (MonoidHom.id (diagonalRootDatum.{v} n).extendedAffineWeylGroup).TwistedConjClasses) :
    (mapIwahoriWeylLiftInv n σ hu c).HasNewtonSlopes (u : L) fun i ↦
      TensorProduct.piScalarRight ℤ ℚ ℚ (ULift.{v} (Fin n))
        (b.twistedConjClassesNewtonPoint
          (fun _ ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 _)) c) (.up i) := by
  obtain ⟨f, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  -- the image is the class of the lift for `u⁻¹`
  have hu' : σ (u⁻¹ : Lˣ) = (u⁻¹ : Lˣ) := by simp [hu]
  have h := hasNewtonSlopes_mk_iwahoriWeylLift_neg_dominantNewtonPoint hu' b
    ((diagonalExtendedAffineWeylGroupMulEquiv n).symm f)
  rw [Units.val_inv_eq_inv_val, TwistedConjClasses.hasNewtonSlopes_inv_iff] at h
  simpa using h

/-- **Elements whose lifts are `σ`-conjugate have the same dominant Newton point.** Here `σ` fixes
the element `u` which defines the lifts and preserves a valuation `v` with `v u ≠ 1`. -/
theorem dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x)
    (hvu : v u ≠ 1) (b : (diagonalRootDatum.{v} n).Base)
    (h : TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
      .mk _ (iwahoriWeylLift u w')) :
    b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  have hs := hasNewtonSlopes_mk_iwahoriWeylLift_neg_dominantNewtonPoint hu b w
  exact dominantNewtonPoint_eq_of_hasNewtonSlopes hu hv hvu b hs (h ▸ hs)

/-- **Two lifts are `σ`-conjugate in `GL_n(L)` exactly when the elements have the same dominant
Newton point.** Here `σ` fixes the element `u` which defines the lifts, preserves a valuation `v`
with `v u ≠ 1`, and has elements of every minimal period. -/
theorem mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_dominantNewtonPoint_eq
    (hper : ∀ m ≠ 0, ∃ x, minimalPeriod σ x = m)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvu : v u ≠ 1) (b : (diagonalRootDatum.{v} n).Base) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
        .mk _ (iwahoriWeylLift u w') ↔
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
        b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  have hs := hasNewtonSlopes_mk_iwahoriWeylLift_neg_dominantNewtonPoint hu b
  exact ⟨dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq hu hv hvu b,
    fun h ↦ (hs w).eq_of_hasNewtonSlopes hu hper (by rw [h]; exact hs w')⟩

end Lift

/-- **The Newton order on the lifts is the dominance order on the Newton points.** The class of the
lift of `w` lies below the class of the lift of `w'` in the Newton order if and only if the
difference of the dominant Newton points of `w'` and `w` is a combination of simple coroots with
nonnegative rational coefficients. Here `σ` fixes the element `u` which defines the lifts and
preserves a valuation `v` with `v u ≠ 1`. -/
theorem newtonLE_mk_iwahoriWeylLift_iff {n : ℕ} {L : Type*} [Field L] {σ : L →+* L} {u : Lˣ}
    (hu : σ u = u) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvu : v u ≠ 1)
    {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))} :
    (TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).NewtonLE (u : L)
        (.mk _ (iwahoriWeylLift u w')) ↔
      ((diagonalRootDatum.{v} (n + 1)).flip.baseChange ℚ).rootConeLE
        ((diagonalRootBase n).flip.baseChange ℚ)
        ((diagonalRootBase n).dominantNewtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w))
        ((diagonalRootBase n).dominantNewtonPoint (.id _)
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) w')) := by
  have := (diagonalRootDatum.{v} (n + 1)).finite_weylGroup_of_isCrystallographic
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)
  obtain ⟨m, x, x', hx, hx'⟩ := exists_isNormTranslation_and
    (RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp))
    (RootPairing.exists_isNormTranslation (σ := .id _) (w := e w') (by simp))
  rw [(hasNewtonSlopes_mk_iwahoriWeylLift hu hx).newtonLE_iff hv hvu
    (hasNewtonSlopes_mk_iwahoriWeylLift hu hx'),
    RootPairing.Base.rootConeLE_dominantNewtonPoint_iff _ hx hx',
    ← majorizes_iff_ratLE_dominantRepresentative]
  have hm : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne_zero
  have key (z : ULift.{v} (Fin (n + 1)) → ℤ) : (fun i ↦ ((-z (.up i) : ℤ) / m : ℚ)) =
      (m : ℚ)⁻¹ • -(Int.castAddHom ℚ ∘ fun i ↦ z (.up i)) := by
    ext i
    simp [div_eq_inv_mul]
  rw [key, key, ← StrictMono.majorizes_comp_iff (f := Int.castAddHom ℚ) Int.cast_strictMono,
    ← majorizes_neg_iff (a := Int.castAddHom ℚ ∘ _)]
  refine ⟨fun h ↦ ?_, fun h ↦
    Majorizes.smul (R := ℚ) h (inv_nonneg.2 (Nat.cast_nonneg _))⟩
  have h := Majorizes.smul (R := ℚ) h (Nat.cast_nonneg m)
  simpa only [smul_smul, mul_inv_cancel₀ hm, one_smul] using h

/-- **The straight conjugacy classes embed into the `σ`-conjugacy classes of `GL_n(L)`**: the lifts
of two elements which are straight for a base `b` are `σ`-conjugate if and only if the elements are
conjugate in the Iwahori–Weyl group. Here `σ` fixes the element `u` which defines the lifts and
preserves a valuation `v` with `v u ≠ 1`. -/
theorem mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight {n : ℕ}
    (b : (diagonalRootDatum.{v} n).Base)
    [DecidableEq (diagonalRootDatum.{v} n).rationalRootSystem.Component]
    {L : Type*} [Field L] {σ : L →+* L} {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) {u : Lˣ} (hu : σ u = u) (hvu : v u ≠ 1)
    {w w' : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)}
    (hw : (MonoidHom.id _).IsStraight b.iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w))
    (hw' : (MonoidHom.id _).IsStraight b.iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w')) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
        .mk _ (iwahoriWeylLift u w') ↔
      TwistedConjClasses.mk (.id _) (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w) =
        .mk _ (diagonalExtendedAffineWeylGroupMulEquiv.{v} _ w') := by
  rw [twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight b hw hw']
  exact ⟨dominantNewtonPoint_eq_of_mk_iwahoriWeylLift_eq hu hv hvu b, fun h ↦
    mk_iwahoriWeylLift_eq_of_mk_eq hu
      ((twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight b hw hw').2 h)⟩

end TauCeti.GeneralLinear

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.FundamentalGroup
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.IwahoriWeyl

/-!
# Newton slopes of the lifts of elements of the Iwahori–Weyl group

Let `σ` be an endomorphism of a field `L` which fixes `u ∈ Lˣ`. The lift of an element `w` of the
Iwahori–Weyl group `ℤ ^ n ⋊ S_n` for `u` is a monomial matrix in `GL_n(L)`
(`TauCeti.GeneralLinear.iwahoriWeylLift`). A power of `w` is a translation, and the Newton slopes of
the lift are read off from it. If `σ` preserves a valuation `v` with `v u ≠ 1`, these slopes
determine the dominant Newton point of `w`. It follows that the lifts of two straight elements are
`σ`-conjugate in `GL_n(L)` exactly when the elements are conjugate in the Iwahori–Weyl group.

## Main definitions

* `TauCeti.GeneralLinear.mapIwahoriWeylLift`: the map from the conjugacy classes of the Iwahori–Weyl
  group to the `σ`-conjugacy classes of `GL_n`, over a commutative ring.

## Main results

* `TauCeti.GeneralLinear.hasNewtonSlopes_mk_iwahoriWeylLift`: the Newton slopes of the lift of any
  element of the Iwahori–Weyl group.
* `TauCeti.GeneralLinear.dominantNewtonPoint_eq_of_hasNewtonSlopes`: elements whose lifts have the
  same Newton slopes have the same dominant Newton point.
* `TauCeti.GeneralLinear.hasNewtonSlopes_mapIwahoriWeylLift` and
  `TauCeti.GeneralLinear.kottwitzInvariant_mapIwahoriWeylLift`: the map on classes is compatible, up
  to a sign, with Newton points and, if `u` is a uniformizer, with Kottwitz classes.
* `TauCeti.GeneralLinear.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff`: if `σ` has elements of
  every minimal period, the lifts of two elements are `σ`-conjugate if and only if the elements have
  the same dominant Newton point.
* `TauCeti.GeneralLinear.mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff_of_isStraight`: the lifts of
  straight elements are `σ`-conjugate if and only if the elements are conjugate.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 3.3.
-/

public section

open Equiv Function Matrix MonoidHom
open scoped WithZero

namespace TauCeti.GeneralLinear

universe v

section Map

variable {n : ℕ} {R : Type*} [CommRing R] {σ : R →+* R} {u : Rˣ} (hu : σ u = u)

variable (n σ) in
/-- The map from the conjugacy classes of the Iwahori–Weyl group of `GL_n` to the `σ`-conjugacy
classes of `GL_n(R)` which is given by the lifts for an element `u` fixed by `σ`. -/
noncomputable def mapIwahoriWeylLift :
    (MonoidHom.id (diagonalRootDatum.{v} n).extendedAffineWeylGroup).TwistedConjClasses →
      (GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses :=
  TwistedConjClasses.map ((iwahoriWeylLift u).comp
    (diagonalExtendedAffineWeylGroupMulEquiv.{v} n).symm.toMonoidHom) (by
      ext1 g; simp [-map_iwahoriWeylLift, map_iwahoriWeylLift_of_apply_eq hu])

/-- The class of `f` is sent to the class of its lift. -/
@[simp]
theorem mapIwahoriWeylLift_mk (f : (diagonalRootDatum.{v} n).extendedAffineWeylGroup) :
    mapIwahoriWeylLift n σ hu (.mk _ f) =
      .mk _ (iwahoriWeylLift u ((diagonalExtendedAffineWeylGroupMulEquiv n).symm f)) := by
  simp [mapIwahoriWeylLift]

/-- **The lifts are compatible with Kottwitz classes.** If the Kottwitz class of `c` in
`π₁(GL_n) = ℤ ^ n ⧸ ℤΦ^∨` is that of the cocharacter `x`, the image of `c` for a uniformizer `u` has
the Kottwitz invariant `-∑ i, x i`. -/
theorem kottwitzInvariant_mapIwahoriWeylLift {Γ : Type*} [Monoid Γ] {v : Valuation R ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvu : v u = WithZero.exp (-1))
    {c : (MonoidHom.id (diagonalRootDatum.{v} n).extendedAffineWeylGroup).TwistedConjClasses}
    {x : ULift.{v} (Fin n) → ℤ}
    (h : RootPairing.twistedConjClassesToCoinvariants
      (μ := (1 : Γ →* (diagonalRootDatum.{v} n).Aut)) (fun _ ↦ rfl) c =
        (diagonalRootDatum.{v} n).hodgeSharp 1 x) :
    TwistedConjClasses.kottwitzInvariant hv (mapIwahoriWeylLift n σ hu c) = -∑ i, x i := by
  obtain ⟨f, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  rw [RootPairing.twistedConjClassesToCoinvariants_mk, ← sub_eq_zero, ← map_sub,
    hodgeSharp_diagonalRootDatum_one_eq_zero_iff] at h
  rw [mapIwahoriWeylLift_mk, TwistedConjClasses.kottwitzInvariant_mk_iwahoriWeylLift hv hvu,
    neg_inj, ← sub_eq_zero, ← h, ← Equiv.ulift.{v}.symm.sum_comp]
  simp [Finset.sum_sub_distrib, ← Equiv.ulift.{v}.symm.sum_comp]

end Map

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
  have := (diagonalRootDatum.{v} n).finite_weylGroup_of_base b
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  obtain ⟨m, x, hx⟩ := RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp)
  obtain ⟨m', x', hx'⟩ := RootPairing.exists_isNormTranslation (σ := .id _) (w := e w') (by simp)
  replace hx := hx.mul_right hx'.ne_zero
  replace hx' := mul_comm m m' ▸ hx'.mul_right (left_ne_zero_of_mul hx.ne_zero)
  -- the translation vectors for a common exponent agree up to a permutation `τ`
  obtain ⟨ε, rfl⟩ := hs.exists_equiv hv hvu (hasNewtonSlopes_mk_iwahoriWeylLift hu hx)
  obtain ⟨τ, hτ⟩ := ((TwistedConjClasses.hasNewtonSlopes_comp_equiv_iff ε).1 hs').exists_equiv
    hv hvu (hasNewtonSlopes_mk_iwahoriWeylLift hu hx')
  replace hτ (i) : (m • x') (.up (τ i)) = (m' • x) (.up i) := by
    have := congrFun hτ i
    rw [Function.comp_apply, div_left_inj₀ (Nat.cast_ne_zero.2 hx.ne_zero)] at this
    exact neg_injective (by exact_mod_cast this)
  -- so the conjugate of `w'` by `τ⁻¹` has the same norm as `w`
  have hlin : ((diagonalRootDatum.{v} n).extendedAffineWeylGroup.subtype (e (.inr τ⁻¹))).linear
      (m • x') = m' • x := by
    ext i
    rw [Subgroup.subtype_apply, diagonalExtendedAffineWeylGroupMulEquiv_linear_apply, ← hτ]
    simp
  have ht := hx'.mul_mul_inv (g := e (.inr τ⁻¹)) (by simp [IsPeriodicPt, IsFixedPt])
  rw [hlin] at ht
  rw [← b.dominantNewtonPoint_mul_mul_inv (e w') (g := e (.inr τ⁻¹)) (by simp),
    b.dominantNewtonPoint_eq_tmul hx, b.dominantNewtonPoint_eq_tmul ht]

/-- **The lifts are compatible with Newton points.** The Newton slopes of the image of a class `c`
are the negatives of the coordinates of the dominant Newton point of `c`. -/
theorem hasNewtonSlopes_mapIwahoriWeylLift (b : (diagonalRootDatum.{v} n).Base)
    (c : (MonoidHom.id (diagonalRootDatum.{v} n).extendedAffineWeylGroup).TwistedConjClasses) :
    (mapIwahoriWeylLift n σ hu c).HasNewtonSlopes (u : L) fun i ↦
      -TensorProduct.piScalarRight ℤ ℚ ℚ (ULift.{v} (Fin n))
        (b.twistedConjClassesNewtonPoint
          (fun _ ↦ mk_mem_periodicPts one_pos (is_periodic_id 1 _)) c) (.up i) := by
  have := (diagonalRootDatum.{v} n).finite_weylGroup_of_base b
  let e := diagonalExtendedAffineWeylGroupMulEquiv.{v} n
  obtain ⟨w, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  obtain ⟨w, rfl⟩ := e.surjective w
  obtain ⟨m, x, hx⟩ := RootPairing.exists_isNormTranslation (σ := .id _) (w := e w) (by simp)
  rw [mapIwahoriWeylLift_mk, MulEquiv.symm_apply_apply,
    RootPairing.Base.twistedConjClassesNewtonPoint_mk, b.dominantNewtonPoint_eq_tmul hx]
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

/-- **Two lifts are `σ`-conjugate in `GL_n(L)` exactly when the elements have the same dominant
Newton point.** Here `σ` fixes the element `u` which defines the lifts, preserves a valuation `v`
with `v u ≠ 1`, and has elements of every minimal period. -/
theorem mk_iwahoriWeylLift_eq_mk_iwahoriWeylLift_iff (hper : ∀ m ≠ 0, ∃ x, minimalPeriod σ x = m)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvu : v u ≠ 1) (b : (diagonalRootDatum.{v} n).Base) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w) =
        .mk _ (iwahoriWeylLift u w') ↔
      b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w) =
        b.dominantNewtonPoint (.id _) (diagonalExtendedAffineWeylGroupMulEquiv n w') := by
  have hs (w) := hasNewtonSlopes_mapIwahoriWeylLift hu b
    (.mk _ (diagonalExtendedAffineWeylGroupMulEquiv n w))
  simp only [mapIwahoriWeylLift_mk, MulEquiv.symm_apply_apply,
    RootPairing.Base.twistedConjClassesNewtonPoint_mk] at hs
  exact ⟨fun h ↦ dominantNewtonPoint_eq_of_hasNewtonSlopes hu hv hvu b (hs w) (h ▸ hs w),
    fun h ↦ (hs w).eq_of_hasNewtonSlopes hu hper (by rw [h]; exact hs w')⟩

end Lift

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
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (diagonalRootDatum.{v} n).finite_weylGroup_of_base b
    have hs := hasNewtonSlopes_mapIwahoriWeylLift hu b
      (.mk _ (diagonalExtendedAffineWeylGroupMulEquiv _ w))
    rw [mapIwahoriWeylLift_mk, MulEquiv.symm_apply_apply] at hs
    exact (twistedConjClasses_mk_eq_mk_iff_dominantNewtonPoint_eq_of_isStraight b hw hw').2
      (dominantNewtonPoint_eq_of_hasNewtonSlopes hu hv hvu _ hs (h ▸ hs))
  · simpa only [mapIwahoriWeylLift_mk, MulEquiv.symm_apply_apply] using
      congrArg (mapIwahoriWeylLift n σ hu) h

end TauCeti.GeneralLinear

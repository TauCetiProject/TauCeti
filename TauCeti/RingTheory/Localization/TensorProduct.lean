/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Localization.Basic

/-!
# Linear maps over a localization tensored with an algebra

Let `K` be a localization of `R` and let `A` be an `R`-algebra. Mathlib's
`IsLocalization.linearMap_compatibleSMul` says that an `R`-linear map between `K`-modules is
automatically `K`-linear. This file records the analogue for the ring `K ⊗[R] A`: on modules where
`q ⊗ₜ a` acts as `q • a • _`, every `A`-linear map is `K ⊗[R] A`-linear.

Localizing the first factor of a tensor product localizes the tensor product: if `B` is a
localization of `A` at `M`, then `B ⊗[R] S` is the localization of `A ⊗[R] S` at the image of `M`.
Mathlib's `IsLocalization.tensorProduct_tensorProduct` asks for the scalar tower and the
compatibility with `S`; here both follow from the algebra map being the map induced by `A → B`.

For `R`-algebras `S` and `A` and a localization `B` of `A` away from `f : A`, Mathlib's isomorphism
`IsLocalization.Away.tensorProductEquivTMulRight : S ⊗[R] B ≃ₐ[S] Localization.Away (1 ⊗ₜ f)` is
computed on elements `1 ⊗ₜ z` by the map of localizations induced by `a ↦ 1 ⊗ₜ a`.

Tensoring a module `M` over a localization `K` of `R` with `K` over `R` does not change it: the map
`m ↦ 1 ⊗ₜ m` from `M` to `K ⊗[R] M` is bijective. Consequently, for an `R`-module `M`, the two maps
`K ⊗[R] M → K ⊗[R] (K ⊗[R] M)` inserting `1` in either factor `K` agree.

Finally, `ℚ ⊗[ℤ] M` is the localization of an additive group `M` at the positive integers, so
each of its elements is a single fraction: a common denominator clears every rational coefficient
of a finite sum of elementary tensors.

## Main results

* `TauCeti.IsLocalization.linearMap_compatibleSMul_tensorProduct`: `A`-linear maps between such
  modules commute with the action of `K ⊗[R] A`.
* `TauCeti.IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq`: if `B` is a localization
  of `A` at `M`, then `B ⊗[R] S` is the localization of `A ⊗[R] S` at the image of `M`, along the
  map induced by `A → B`.
* `IsLocalization.Away.tensorProductEquivTMulRight_one_tmul`: the base-change isomorphism on
  elements `1 ⊗ₜ z` is the induced map of localizations.
* `IsLocalization.bijective_mk_one`: for a module `M` over a localization `K` of `R`, the map
  `m ↦ 1 ⊗ₜ m` from `M` to `K ⊗[R] M` is bijective.
* `IsLocalization.lTensor_mk_one`: the two insertions of `1` into `K ⊗[R] (K ⊗[R] M)` agree.
* `TensorProduct.exists_eq_inv_natCast_tmul`: every element of `ℚ ⊗[ℤ] M` is an elementary
  tensor `(n : ℚ)⁻¹ ⊗ₜ m` with `n ≠ 0`.
-/

public section

namespace TauCeti.IsLocalization

open scoped TensorProduct

variable {R : Type*} [CommSemiring R] (S : Submonoid R) (K : Type*) [CommSemiring K]
  [Algebra R K] [IsLocalization S K] {A : Type*} [Semiring A] [Algebra R A]

include S in
/-- Let `K` be a localization of `R` and `A` an `R`-algebra. Between modules on which
`q ⊗ₜ a ∈ K ⊗[R] A` acts as `q • a • _`, an `A`-linear map is `K ⊗[R] A`-linear: it is `K`-linear
because `K` is a localization of `R` (`IsLocalization.linearMap_compatibleSMul`). -/
theorem linearMap_compatibleSMul_tensorProduct {V W : Type*} [AddCommMonoid V] [Module R V]
    [Module K V] [Module A V] [Module (K ⊗[R] A) V] [IsScalarTower R K V] [IsScalarTower R A V]
    [AddCommMonoid W] [Module R W] [Module K W] [Module A W] [Module (K ⊗[R] A) W]
    [IsScalarTower R K W] [IsScalarTower R A W]
    (hV : ∀ (q : K) (a : A) (v : V), (q ⊗ₜ[R] a) • v = q • a • v)
    (hW : ∀ (q : K) (a : A) (w : W), (q ⊗ₜ[R] a) • w = q • a • w) :
    LinearMap.CompatibleSMul V W (K ⊗[R] A) A where
  map_smul f b v := by
    have := _root_.IsLocalization.linearMap_compatibleSMul S K V W
    induction b using TensorProduct.inductionOn with
    | tmul q a =>
      rw [hV, hW, ← f.map_smul]
      exact (f.restrictScalars R).map_smul_of_tower q (a • v)
    | add b c hb hc => rw [add_smul, map_add, hb, hc, add_smul]

/-- Let `B` be a localization of the `R`-algebra `A` at `M`, and give `B ⊗[R] S` the
`A ⊗[R] S`-algebra structure of the map `A ⊗[R] S → B ⊗[R] S` induced by `A → B`. Then
`B ⊗[R] S` is the localization of `A ⊗[R] S` at the image of `M`. -/
theorem tensorProduct_tensorProduct_of_algebraMap_eq (R : Type*) [CommSemiring R]
    (S : Type*) [CommSemiring S] [Algebra R S] {A : Type*} [CommSemiring A] [Algebra R A]
    (M : Submonoid A) (B : Type*) [CommSemiring B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [IsLocalization M B] [Algebra (A ⊗[R] S) (B ⊗[R] S)]
    (H : algebraMap (A ⊗[R] S) (B ⊗[R] S) =
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R S)).toRingHom) :
    _root_.IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[R] S) M) (B ⊗[R] S) := by
  have : IsScalarTower A (A ⊗[R] S) (B ⊗[R] S) := .of_algebraMap_eq fun a ↦ by simp [H]
  exact _root_.IsLocalization.tensorProduct_tensorProduct R S M B (by ext; simp [H])

end TauCeti.IsLocalization

namespace IsLocalization

open TensorProduct

variable {R : Type*} [CommSemiring R] (S : Submonoid R) (K : Type*) [CommSemiring K] [Algebra R K]
  [IsLocalization S K] (M : Type*) [AddCommMonoid M] [Module R M]

include S

/-- If `K` is a localization of `R` and `M` is a `K`-module, then `m ↦ 1 ⊗ₜ m` is a bijection from
`M` to `K ⊗[R] M`. -/
theorem bijective_mk_one [Module K M] [IsScalarTower R K M] :
    Function.Bijective (TensorProduct.mk R K M 1) := by
  have := tensorProduct_compatibleSMul S K K M
  have h : ⇑(TensorProduct.mk R K M 1) = (TensorProduct.lidOfCompatibleSMul R K M).symm := by
    ext m
    rw [LinearEquiv.eq_symm_apply, mk_apply, lidOfCompatibleSMul_tmul, one_smul]
  exact h ▸ (TensorProduct.lidOfCompatibleSMul R K M).symm.bijective

variable {K M}

/-- If `K` is a localization of `R`, inserting `1` in either factor `K` of `K ⊗[R] (K ⊗[R] M)`
gives the same map from `K ⊗[R] M`. -/
theorem lTensor_mk_one (x : K ⊗[R] M) :
    (TensorProduct.mk R K M 1).lTensor K x = 1 ⊗ₜ[R] x := by
  have := tensorProduct_compatibleSMul S K K (K ⊗[R] M)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, tmul_add, hx, hy]
  | tmul a m =>
    simpa [smul_tmul'] using CompatibleSMul.smul_tmul (R := R) a (1 : K) ((1 : K) ⊗ₜ[R] m)

end IsLocalization

namespace IsLocalization.Away

open scoped TensorProduct

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (S : Type*) [CommSemiring S] [Algebra R S]
  (f : A) (B : Type*) [CommSemiring B] [Algebra R B] [Algebra A B]
  [IsScalarTower R A B] [IsLocalization.Away f B]

/-- On elements `1 ⊗ₜ z`, the base-change isomorphism
`tensorProductEquivTMulRight : S ⊗[R] B ≃ₐ[S] Localization.Away (1 ⊗ₜ f)` is the map of
localizations away from `f` induced by the inclusion `A → S ⊗[R] A`, `a ↦ 1 ⊗ₜ a`. -/
@[simp]
theorem tensorProductEquivTMulRight_one_tmul (z : B) :
    tensorProductEquivTMulRight R S f B (1 ⊗ₜ[R] z) =
      IsLocalization.Away.map B (Localization.Away
        ((Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom f))
        (P := S ⊗[R] A)
        (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom f z := by
  -- Both sides are ring maps out of `B` agreeing on `A`, so they agree by the uniqueness of
  -- maps out of a localization. The target `Localization.Away (includeRight f)` of the localized
  -- map is the codomain `Localization.Away (1 ⊗ₜ f)` of the isomorphism, since
  -- `includeRight f` unfolds to `1 ⊗ₜ f`.
  refine (RingHom.congr_fun (IsLocalization.map_unique (M := .powers f) (T := .powers _)
    (Q := Localization.Away ((Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom f))
    _ ((tensorProductEquivTMulRight R S f B).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom) fun a ↦ ?_) z).symm
  exact tensorProductEquivTMulRight_tmul (S := S) A f B 1 a

end IsLocalization.Away

namespace TensorProduct

/-! ## A common denominator in `ℚ ⊗[ℤ] M` -/

open scoped TensorProduct

variable {M : Type*} [AddCommGroup M]

/-- Every element of `ℚ ⊗[ℤ] M` is a single elementary tensor with a natural-number denominator:
the rational coefficients of a finite sum can be put over a common denominator, and the numerators
absorbed into the right-hand factor. -/
theorem exists_eq_inv_natCast_tmul (z : ℚ ⊗[ℤ] M) :
    ∃ n : ℕ, ∃ m : M, n ≠ 0 ∧ z = (n : ℚ)⁻¹ ⊗ₜ[ℤ] m := by
  -- `ℚ ⊗[ℤ] M` is the localization of `M` at the positive integers, so `z` is a fraction `m / s`
  -- with `0 < s`; such an `s` is a natural number.
  have := IsLocalization.tensorProduct_isLocalizedModule (M := M) (Submonoid.pos ℤ) ℚ
  obtain ⟨⟨m, s, hs : 0 < s⟩, rfl⟩ :=
    IsLocalizedModule.mk'_surjective (Submonoid.pos ℤ) (mk ℤ ℚ M 1) z
  lift s to ℕ using hs.le
  have hs' : (s : ℚ) ≠ 0 := by norm_cast; omega
  refine ⟨s, m, by omega, IsLocalizedModule.mk'_eq_iff.mpr ?_⟩
  simp [Submonoid.smul_def, smul_tmul', hs']

end TensorProduct

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Adjoining a fraction `r / p` with coprime numerator and denominator

For elements `p` and `r` of a commutative ring `A`, the ring `A[Z] / (p Z - r)` adjoins a
solution `Z` of the linear equation `p Z = r`. In general `p` does not become a unit there: for
`r = 0` the quotient is `A[Z] / (p Z)`. When `p` and `r` are coprime, however, a Bézout relation
`s p + t r = 1` gives `p (s + t Z) = s p + t r = 1`, and then `A[Z] / (p Z - r)` is the
localization `A[1/p]`, the root `Z` corresponding to the fraction `r / p`. Mathlib's
`Localization.awayEquivAdjoin` is the case of the relator `C p * X - 1`.

This describes affine charts of curves given by an equation that is linear in one coordinate,
such as the chart `Q(u) z = u³` of a plane cubic, whose ring is the localization of `R[u]` away
from `Q(u)` exactly when `Q(u)` and `u³` are coprime.

## Main definitions

* `AdjoinRoot.awayEquivOfIsCoprime`: for coprime `p` and `r`, the `A`-algebra isomorphism
  `A[Z] / (p Z - r) ≃ₐ[A] A[1/p]`, sending `Z` to `r / p`.

## Main results

* `AdjoinRoot.of_mul_root_C_mul_X_sub_C`: the root satisfies `p Z = r`.
* `AdjoinRoot.isUnit_of_C_mul_X_sub_C_iff_isCoprime`: `p` is a unit in `A[Z] / (p Z - r)` exactly
  when `p` and `r` are coprime.
* `AdjoinRoot.awayEquivOfIsCoprime_symm_invSelf`: the isomorphism sends `1 / p` to `s + t Z` for
  any Bézout relation `s p + t r = 1`.
* `AdjoinRoot.isLocalization_away_of_isCoprime`: for coprime `p` and `r`, `A[Z] / (p Z - r)` is
  a localization of `A` away from `p`.
-/

public section

noncomputable section

open Polynomial

namespace AdjoinRoot

variable {A : Type*} [CommRing A] (p r : A)

/-- **The root of `p Z - r` solves `p Z = r`.** -/
@[simp]
theorem of_mul_root_C_mul_X_sub_C :
    of (C p * X - C r) p * root (C p * X - C r) = of (C p * X - C r) r := by
  have h := mk_self (f := C p * X - C r)
  rwa [map_sub, map_mul, mk_C, mk_X, mk_C, sub_eq_zero] at h

variable {p r}

/-- **A Bézout relation `s p + t r = 1` makes `s + t Z` the inverse of `p` in
`A[Z] / (p Z - r)`.** -/
theorem of_mul_add_of_mul_root_eq_one {s t : A} (h : s * p + t * r = 1) :
    of (C p * X - C r) p * (of _ s + of _ t * root (C p * X - C r)) = 1 := by
  have h' := congrArg (of (C p * X - C r)) h
  simp only [map_add, map_mul, map_one] at h'
  linear_combination of _ t * of_mul_root_C_mul_X_sub_C p r + h'

/-- **`p` becomes a unit in `A[Z] / (p Z - r)` exactly when `p` and `r` are coprime.** For
instance `p` stays a non-unit when `r = 0` and `p` is not a unit of `A`. -/
@[simp]
theorem isUnit_of_C_mul_X_sub_C_iff_isCoprime :
    IsUnit (of (C p * X - C r) p) ↔ IsCoprime p r := by
  rw [of, RingHom.comp_apply, isUnit_mk_iff_isCoprime]
  refine ⟨fun ⟨u, v, h⟩ ↦ ⟨v.eval 0, -u.eval 0, ?_⟩, fun ⟨s, t, h⟩ ↦ ⟨-C t, C s + C t * X, ?_⟩⟩
  · have h' := congrArg (eval 0) h
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, mul_zero, zero_sub, eval_one] at h'
    linear_combination h'
  · have h' := congrArg C h
    simp only [map_add, map_mul, map_one] at h'
    linear_combination h'

/-- **For coprime `p` and `r`, the ring `A[Z] / (p Z - r)` is the localization `A[1/p]`.** The
root `Z` is sent to the fraction `r / p`, and `1 / p` back to `s + t Z` for any Bézout relation
`s p + t r = 1` (`AdjoinRoot.awayEquivOfIsCoprime_symm_invSelf`). -/
def awayEquivOfIsCoprime (h : IsCoprime p r) :
    AdjoinRoot (C p * X - C r) ≃ₐ[A] Localization.Away p :=
  AlgEquiv.ofAlgHom
    (liftAlgHom _ (Algebra.ofId A _) (algebraMap A _ r * IsLocalization.Away.invSelf p) (by
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, AlgHom.coe_toRingHom, Algebra.ofId_apply]
      linear_combination
        algebraMap A _ r * IsLocalization.Away.mul_invSelf (S := Localization.Away p) p))
    (IsLocalization.Away.liftAlgHom p (f := Algebra.ofId A _)
      (isUnit_of_C_mul_X_sub_C_iff_isCoprime.mpr h))
    ((IsLocalization.algHom_subsingleton (Submonoid.powers p)).elim _ _)
    (algHom_ext <| by
      have hp := isUnit_of_C_mul_X_sub_C_iff_isCoprime.mpr h
      refine hp.mul_left_cancel ?_
      have hinv := congrArg (IsLocalization.Away.liftAlgHom p (f := Algebra.ofId A _) hp)
        (IsLocalization.Away.mul_invSelf (S := Localization.Away p) p)
      simp only [map_mul, map_one, AlgHom.commutes, algebraMap_eq] at hinv
      simp only [AlgHom.coe_comp, Function.comp_apply, liftAlgHom_root, map_mul, AlgHom.commutes,
        AlgHom.id_apply, algebraMap_eq, of_mul_root_C_mul_X_sub_C]
      linear_combination of _ r * hinv)

/-- **For coprime `p` and `r`, `A[Z] / (p Z - r)` is a localization of `A` away from `p`.** -/
theorem isLocalization_away_of_isCoprime (h : IsCoprime p r) :
    IsLocalization.Away p (AdjoinRoot (C p * X - C r)) :=
  IsLocalization.isLocalization_of_algEquiv (Submonoid.powers p) (awayEquivOfIsCoprime h).symm

variable (h : IsCoprime p r)

@[simp]
theorem awayEquivOfIsCoprime_root :
    awayEquivOfIsCoprime h (root (C p * X - C r)) =
      algebraMap A _ r * IsLocalization.Away.invSelf p := by
  rw [awayEquivOfIsCoprime, AlgEquiv.ofAlgHom_apply, liftAlgHom_root]

@[simp]
theorem awayEquivOfIsCoprime_of (a : A) :
    awayEquivOfIsCoprime h (of (C p * X - C r) a) = algebraMap A _ a :=
  (awayEquivOfIsCoprime h).commutes a

/-- **The isomorphism `A[Z] / (p Z - r) ≃ₐ[A] A[1/p]` sends `1 / p` back to `s + t Z`**, for any
Bézout relation `s p + t r = 1`. -/
theorem awayEquivOfIsCoprime_symm_invSelf {s t : A} (hst : s * p + t * r = 1) :
    (awayEquivOfIsCoprime h).symm (IsLocalization.Away.invSelf p) =
      of _ s + of _ t * root (C p * X - C r) := by
  have hp : IsUnit (of (C p * X - C r) p) := isUnit_of_C_mul_X_sub_C_iff_isCoprime.mpr h
  refine hp.mul_left_cancel ?_
  rw [of_mul_add_of_mul_root_eq_one hst, ← algebraMap_eq, ← (awayEquivOfIsCoprime h).symm.commutes,
    ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

end AdjoinRoot

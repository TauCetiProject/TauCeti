/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference

/-!
# Macdonald's difference operators under a change of coefficients

Let `φ : R →+* S` be a ring homomorphism between commutative domains and `q t : R`. If the image
`D_N^r f` of a polynomial `f` under Macdonald's difference operator with parameters `q, t` is a
polynomial `g`, for instance if `f` is symmetric (`TauCeti.Macdonald.difference_preserves`), then
the operator with parameters `φ q, φ t` sends `φ(f)` to `φ(g)`
(`TauCeti.Macdonald.algebraMap_map_eq_difference_map`). In particular, `φ` maps eigenpolynomials to
eigenpolynomials (`TauCeti.Macdonald.difference_map_eq_mul_of_difference_eq_mul`).

The homomorphism `φ` need not be injective, so this specializes identities for generic `q` and `t`
to all values of the parameters, although a non-injective `φ` does not extend to the fraction field
in which `D_N^r f` is defined.
-/

public section

open Finset MvPolynomial

namespace TauCeti.Macdonald

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] {N : ℕ}

/-- **Macdonald's difference operators commute with a change of coefficients** `φ : R →+* S`: if
`D_N^r f` with parameters `q, t` is the polynomial `g`, then `D_N^r φ(f)` with parameters `φ q, φ t`
is the polynomial `φ(g)`. -/
theorem algebraMap_map_eq_difference_map (φ : R →+* S) {q t : R} {r : ℕ}
    {f g : MvPolynomial (Fin N) R}
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) g = difference q t r f) :
    algebraMap _ (FractionRing (MvPolynomial (Fin N) S)) (map φ g) =
      difference (φ q) (φ t) r (map φ f) := by
  -- The alternant form of `D_N^r f = g` is an identity of polynomials, to which `φ` applies.
  have h := algebraMap_alternant_mul_difference q t r f
  rw [← hg, ← map_mul] at h
  have h' := congrArg (map φ) (IsFractionRing.injective _ _ h)
  simp only [map_mul, map_sum, map_alternant, map_rescale, apply_ite φ, map_one] at h'
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) S)
    (FractionRing (MvPolynomial (Fin N) S)))).2
      (alternant_ne_zero_of_injective (R := S) Fin.val_injective)) ?_
  rw [algebraMap_alternant_mul_difference, ← map_mul, h']

/-- **Eigenpolynomials are preserved by a change of coefficients** `φ : R →+* S`: if `f` is an
eigenpolynomial of `D_N^r` with parameters `q, t` and eigenvalue `e`, then `φ(f)` satisfies the
eigenvalue equation of `D_N^r` with parameters `φ q, φ t` for `φ e`. -/
theorem difference_map_eq_mul_of_difference_eq_mul (φ : R →+* S) {q t e : R} {r : ℕ}
    {f : MvPolynomial (Fin N) R}
    (h : difference q t r f = algebraMap R (FractionRing (MvPolynomial (Fin N) R)) e *
      algebraMap (MvPolynomial (Fin N) R) _ f) :
    difference (φ q) (φ t) r (map φ f) =
      algebraMap S (FractionRing (MvPolynomial (Fin N) S)) (φ e) *
        algebraMap (MvPolynomial (Fin N) S) _ (map φ f) := by
  have h' : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (C e * f) =
      difference q t r f := by
    rw [h, map_mul, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rw [← algebraMap_map_eq_difference_map φ h', map_mul, map_C, map_mul, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]

end TauCeti.Macdonald

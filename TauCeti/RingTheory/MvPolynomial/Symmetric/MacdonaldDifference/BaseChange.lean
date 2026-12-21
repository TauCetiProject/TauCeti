/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Macdonald's difference operators under a change of coefficients

Let `φ : R →+* S` be a ring homomorphism between commutative domains and `q t : R`. If the image
`D_N^r f` of a polynomial `f` under Macdonald's difference operator with parameters `q, t` is a
polynomial `g`, for instance if `f` is symmetric (`TauCeti.Macdonald.difference_preserves`), then
the operator with parameters `φ q, φ t` sends `φ(f)` to `φ(g)`
(`TauCeti.Macdonald.algebraMap_map_eq_difference_map`).

The homomorphism `φ` need not be injective, so this specializes identities for generic `q` and `t`
to all values of the parameters, although the individual summands of `D_N^r f` are rational
functions on which `φ` is not defined.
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
  have hrescale (a : Fin N → R) (p : MvPolynomial (Fin N) R) :
      map φ (rescale a p) = rescale (fun i ↦ φ (a i)) (map φ p) := by
    simp only [rescale_eq_aeval, map_aeval_eq_aeval_map_map, map_mul, map_C, map_X]
  -- The alternant form of `D_N^r f = g` is an identity of polynomials, to which `φ` applies.
  have h := algebraMap_alternant_mul_difference q t r f
  rw [← hg, ← map_mul] at h
  have h' := congrArg (map φ) (IsFractionRing.injective _ _ h)
  simp only [map_mul, map_sum, map_alternant, hrescale, apply_ite φ, map_one] at h'
  refine mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) S)
    (FractionRing (MvPolynomial (Fin N) S)))).2
      (alternant_ne_zero_of_injective (R := S) Fin.val_injective)) ?_
  rw [algebraMap_alternant_mul_difference, ← map_mul, h']

end TauCeti.Macdonald

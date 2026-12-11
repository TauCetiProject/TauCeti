/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Doubling an odd cyclotomic index

For odd `n > 1`, substituting `-X` into the `n`-th cyclotomic polynomial gives the
`2n`-th cyclotomic polynomial (Prasolov, *Polynomials*, Theorem 3.3.1). Thus doubling
an odd index greater than one changes only the signs of the odd-degree coefficients.

The identity follows from `IsPrimitiveRoot.neg_of_odd` and Mathlib's formula `minpoly.neg`
for the minimal polynomial of a negative.
-/

public section

namespace Polynomial

/-- For odd `n > 1`, the `2n`-th cyclotomic polynomial is the `n`-th cyclotomic polynomial
evaluated at `-X`, over any ring. -/
theorem cyclotomic_two_mul_of_odd {n : ℕ} (hn : Odd n) (h : 1 < n) (R : Type*) [Ring R] :
    cyclotomic (2 * n) R = (cyclotomic n R).comp (-X) := by
  suffices hℤ : cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) by
    simpa only [map_cyclotomic, map_comp, Polynomial.map_neg, map_X] using
      congrArg (map (Int.castRingHom R)) hℤ
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_cyclotomic, map_comp, Polynomial.map_neg, map_X]
  have hζ := Complex.isPrimitiveRoot_exp n (by omega)
  have hneg := hζ.neg_of_odd hn (by norm_num)
  have heven : Even n.totient := Nat.totient_even (by
    obtain ⟨k, hk⟩ := hn
    omega)
  rw [cyclotomic_eq_minpoly_rat hneg (by omega), minpoly.neg,
    ← cyclotomic_eq_minpoly_rat hζ (by omega)]
  simp [natDegree_cyclotomic, heven.neg_one_pow]

end Polynomial

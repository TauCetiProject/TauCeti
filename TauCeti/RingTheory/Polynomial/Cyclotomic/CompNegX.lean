/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The rule `Φ₂ₙ(x) = Φₙ(-x)` for odd `n`

For odd `n > 1`, the `2n`-th cyclotomic polynomial is obtained from the `n`-th one by the
substitution `x ↦ -x`, over every ring
(`Polynomial.cyclotomic_two_mul_of_odd`). For `n = 1` the rule fails by a sign:
`Φ₂ = x + 1 = -Φ₁(-x)`.

Over `ℤ`, if `ζ` is a primitive `2n`-th root of unity in `ℂ`, then `-ζ` is a primitive `n`-th
root of unity, so `Φ₂ₙ`, the minimal polynomial of `ζ`, divides `Φₙ(-x)`. Both are monic of
degree `φ(2n) = φ(n)`, the leading coefficient `(-1)^{φ(n)}` of `Φₙ(-x)` being `1` since `φ(n)`
is even. The identity over `ℤ` maps to every ring.

The proof is adapted from `POLY/Cyclotomic/Coefficients.lean` of B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 3.3.1, p. 90.
* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Exercise 21.9, p. 264.
-/

public section

namespace Polynomial

/-- **The rule `Φ₂ₙ(x) = Φₙ(-x)`**: for odd `n > 1`, over every ring. -/
theorem cyclotomic_two_mul_of_odd {n : ℕ} (hn : Odd n) (h1 : 1 < n) (R : Type*) [Ring R] :
    cyclotomic (2 * n) R = (cyclotomic n R).comp (-X) := by
  suffices h : cyclotomic (2 * n) ℤ = (cyclotomic n ℤ).comp (-X) by
    simpa [map_cyclotomic_int, Polynomial.map_comp] using congr(map (Int.castRingHom R) $h)
  have hζ := Complex.isPrimitiveRoot_exp (2 * n) (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * n : ℕ))
  have hneg : ζ ^ n = -1 :=
    (hζ.pow (by omega) (by ring : 2 * n = n * 2)).eq_neg_one_of_two_right
  obtain ⟨m, rfl⟩ := hn
  -- `-ζ = (ζ ^ 2) ^ (m + 1)` is a primitive `(2 m + 1)`-th root of unity.
  have hprim : IsPrimitiveRoot (-ζ) (2 * m + 1) := by
    have h2 := hζ.pow (a := 2) (b := 2 * m + 1) (by omega) rfl
    have hcop : (m + 1).Coprime (2 * m + 1) := by
      rw [two_mul, add_right_comm, Nat.coprime_self_add_right]
      simp
    have hpow : (ζ ^ 2) ^ (m + 1) = -ζ := by
      rw [← pow_mul, mul_add_one, pow_succ, hneg, neg_one_mul]
    exact hpow ▸ h2.pow_of_coprime (m + 1) hcop
  have hdvd : cyclotomic (2 * (2 * m + 1)) ℤ ∣ (cyclotomic (2 * m + 1) ℤ).comp (-X) := by
    rw [cyclotomic_eq_minpoly hζ (by omega)]
    refine minpoly.isIntegrallyClosed_dvd (hζ.isIntegral (by omega)) ?_
    rw [aeval_comp, aeval_neg, aeval_X, aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact isRoot_cyclotomic_iff.mpr hprim
  have heven : Even (2 * m + 1).totient := Nat.totient_even (by omega)
  have hmonic : ((cyclotomic (2 * m + 1) ℤ).comp (-X)).Monic := by
    have := (cyclotomic.monic (2 * m + 1) ℤ).neg_one_pow_natDegree_mul_comp_neg_X
    rwa [natDegree_cyclotomic, heven.neg_one_pow, one_mul] at this
  refine (eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic _ ℤ) hmonic hdvd ?_).symm
  rw [natDegree_comp_neg_X, natDegree_cyclotomic, natDegree_cyclotomic,
    Nat.totient_mul (by simp), Nat.totient_two, one_mul]

end Polynomial

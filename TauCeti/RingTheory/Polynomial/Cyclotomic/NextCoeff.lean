/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# The coefficient below the leading one and prime-power roots of unity

For a prime `p`, the sum of the coefficient below the leading one and the degree of `Φ_{p ^ i}` is
`p * y` for a natural number `y` with `y * (p - 1) ≤ deg Φ_{p ^ i}`
(`Polynomial.exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul`). Both sides of this statement
are additive in products of monic polynomials, so the same holds for every monic rational
polynomial all of whose complex roots have order dividing a power of `p`
(`Polynomial.Monic.exists_nextCoeff_add_natDegree_eq_prime_mul_of_forall_pow_eq_one`).

## References

* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §2.
-/

public section

namespace Polynomial

/-- For a prime `p`, the coefficient below the leading one of `Φ_{p ^ i}` plus its degree is
`p * y` for some natural number `y` with `y * (p - 1) ≤ deg Φ_{p ^ i}`. -/
theorem exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul (R : Type*) [CommRing R] {p : ℕ}
    (hp : p.Prime) (i : ℕ) :
    ∃ y : ℕ, y * (p - 1) ≤ (cyclotomic (p ^ i) R).natDegree ∧
      (cyclotomic (p ^ i) R).nextCoeff + (cyclotomic (p ^ i) R).natDegree = p * y := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : ((p - 1 : ℕ) : R) = p - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rcases i with _ | _ | j
  · refine ⟨0, by simp, ?_⟩
    rw [pow_zero, cyclotomic_one, ← C_1, nextCoeff_X_sub_C, natDegree_X_sub_C]
    simp
  · refine ⟨1, by simp [natDegree_cyclotomic, Nat.totient_prime hp], ?_⟩
    rw [nextCoeff_cyclotomic_prime_pow, natDegree_cyclotomic, zero_add, pow_one,
      Nat.totient_prime hp, hp1]
    simp
  · have hdeg : (cyclotomic (p ^ (j + 1 + 1)) R).natDegree = p * (p ^ j * (p - 1)) := by
      rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp]
      ring
    refine ⟨p ^ j * (p - 1), ?_, ?_⟩
    · rw [hdeg, mul_comm p]
      exact Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    · rw [nextCoeff_cyclotomic_prime_pow, hdeg]
      simp

/-- If all complex roots of a monic rational polynomial `f` have order dividing `p ^ k`, for a
prime `p`, then the coefficient below the leading one of `f` plus its degree is `p * y` for some
natural number `y` with `y * (p - 1) ≤ deg f`. -/
theorem Monic.exists_nextCoeff_add_natDegree_eq_prime_mul_of_forall_pow_eq_one {f : ℚ[X]}
    (hf : f.Monic) {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hroot : ∀ z : ℂ, aeval z f = 0 → z ^ p ^ k = 1) :
    ∃ y : ℕ, y * (p - 1) ≤ f.natDegree ∧ f.nextCoeff + f.natDegree = p * y := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · exact ⟨0, by simp, by simp [nextCoeff, h0]⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ f (natDegree_pos_iff_degree_pos.1 hpos).ne'
  -- the minimal polynomial of the root `z` is the cyclotomic polynomial of its order
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one (hroot z hz))
  have hzi : IsPrimitiveRoot z (p ^ i) := hi ▸ IsPrimitiveRoot.orderOf z
  have hdvd : cyclotomic (p ^ i) ℚ ∣ f := by
    rw [cyclotomic_eq_minpoly_rat hzi (pow_pos hp.pos i)]
    exact minpoly.dvd ℚ z hz
  obtain ⟨g, rfl⟩ := hdvd
  have hc := cyclotomic.monic (p ^ i) ℚ
  have hg : g.Monic := hc.of_mul_monic_left hf
  have hcpos : 0 < (cyclotomic (p ^ i) ℚ).natDegree := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.2 (pow_pos hp.pos i)
  obtain ⟨a, ha, ha'⟩ := exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul ℚ hp i
  obtain ⟨b, hb, hb'⟩ := ih g.natDegree (by rw [hc.natDegree_mul hg]; omega) hg
    (fun w hw ↦ hroot w (by simp [hw])) rfl
  refine ⟨a + b, ?_, ?_⟩
  · rw [hc.natDegree_mul hg, add_mul]
    exact add_le_add ha hb
  · rw [hc.nextCoeff_mul hg, hc.natDegree_mul hg]
    push_cast
    linear_combination ha' + hb'

end Polynomial

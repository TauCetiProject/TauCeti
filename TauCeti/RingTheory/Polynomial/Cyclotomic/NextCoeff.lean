/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Splits
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

/-!
# The coefficient below the leading one and prime-power roots of unity

For a prime `p`, the sum of the coefficient below the leading one and the degree of a monic
rational polynomial `f` that splits over a field of characteristic zero and whose roots
have order dividing a power of `p`, is `p * y` for a natural number `y` with `y * (p - 1) ≤ deg f`
(`Polynomial.Monic.exists_nextCoeff_add_natDegree_eq_prime_mul_of_forall_pow_eq_one`). Both sides
of this statement are additive in products of monic polynomials, which reduces it to the case of the
cyclotomic polynomials `Φ_{p ^ i}`
(`Polynomial.exists_nextCoeff_cyclotomic_add_natDegree_eq_prime_mul`).

## References

* J.-P. Serre, *Bounds for the orders of the finite subgroups of G(k)*, arXiv:1011.0346, §2.
-/

public section

namespace Polynomial

/-- If a monic rational polynomial `f` splits over a field of characteristic zero and all
its roots have order dividing `p ^ k`, for a prime `p`, then the coefficient below the
leading one of `f` plus its degree is `p * y` for some natural number `y` with
`y * (p - 1) ≤ deg f`. -/
theorem Monic.exists_nextCoeff_add_natDegree_eq_prime_mul_of_forall_pow_eq_one {f : ℚ[X]}
    (hf : f.Monic) {K : Type*} [Field K] [CharZero K]
    (hs : (f.map (algebraMap ℚ K)).Splits) {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hroot : ∀ z : K, aeval z f = 0 → z ^ p ^ k = 1) :
    ∃ y : ℕ, y * (p - 1) ≤ f.natDegree ∧ f.nextCoeff + f.natDegree = p * y := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  subst hn
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · exact ⟨0, by simp, by simp [nextCoeff, h0]⟩
  obtain ⟨z, hz⟩ := show ∃ z : K, aeval z f = 0 by
    simpa only [eval_map_algebraMap] using hs.exists_eval_eq_zero (by
      rw [hf.degree_map]
      exact (natDegree_pos_iff_degree_pos.1 hpos).ne')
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
    (hs.of_dvd (hf.map _).ne_zero (Polynomial.map_dvd _ (dvd_mul_left _ _)))
    (fun w hw ↦ hroot w (by simp [hw])) rfl
  refine ⟨a + b, ?_, ?_⟩
  · rw [hc.natDegree_mul hg, add_mul]
    exact add_le_add ha hb
  · rw [hc.nextCoeff_mul hg, hc.natDegree_mul hg]
    push_cast
    linear_combination ha' + hb'

end Polynomial

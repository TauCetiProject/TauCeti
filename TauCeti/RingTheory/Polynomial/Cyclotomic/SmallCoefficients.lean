/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Algebra.Polynomial.Comp.NegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.CompNegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.Computable
import TauCeti.RingTheory.Polynomial.Cyclotomic.Migotti

/-!
# Cyclotomic polynomials with coefficients in `{-1, 0, 1}`

If `n` has at most two odd prime factors, every coefficient of the cyclotomic polynomial `Φₙ`
over `ℤ` lies in `{-1, 0, 1}`. The proof reduces to Migotti's theorem
`Polynomial.coeff_cyclotomic_mul_mem` for `Φ_{pq}` by two rules: `Φ_{mp}(x) = Φ_m(x^p)` when the
prime `p` divides `m`, which spreads out the coefficients without changing them, and
`Φ_{2m}(x) = Φ_m(-x)` for odd `m > 1`, which changes only their signs. Every `n < 105` has at most
two odd prime factors, since `3 · 5 · 7 = 105`, so the coefficients of `Φₙ` lie in `{-1, 0, 1}`
for all `n < 105`; and `Φ₁₀₅` has the coefficient `-2` at `x⁷` and at `x⁴¹`, all its other
coefficients lying in `{-1, 0, 1}`. Thus `105` is the least `n` for which `Φₙ` has a coefficient
outside `{-1, 0, 1}`. For `n = 0` the statements concern Mathlib's convention `Φ₀ = 1`.

## Main results

* `Polynomial.coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two`: at most two odd prime
  factors.
* `Polynomial.coeff_cyclotomic_mem_of_lt_105`: all `n < 105`.
* `Polynomial.coeff_cyclotomic_105`: the coefficients of `Φ₁₀₅`.

The first proof is adapted from `POLY/Cyclotomic/Coefficients.lean` of B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>. The coefficients of `Φ₁₀₅` are computed in the kernel
by `TauCeti.cyclotomicCoeffs`.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, Exercises 21.9–21.12, p. 264.
* S. Lang, *Algebra*, revised 3rd ed., Graduate Texts in Mathematics 211, Springer, 2002, p. 281.
-/

public section

namespace Polynomial

/-- For a set `s` of at most two primes, every coefficient of `Φ_{∏ s}` lies in `{-1, 0, 1}`:
the product is `1`, a prime `p`, whose coefficients reappear spread out in `Φ_{p²}`, or a
product of two distinct primes (Migotti). -/
private theorem coeff_cyclotomic_prod_mem {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hcard : s.card ≤ 2) (i : ℕ) :
    (cyclotomic (∏ p ∈ s, p) ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  interval_cases hc : s.card
  · rw [Finset.card_eq_zero.mp hc, Finset.prod_empty, cyclotomic_one, coeff_sub, coeff_X,
      coeff_one]
    split_ifs <;> simp_all
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
    have hp := hs p (Finset.mem_singleton_self p)
    -- `Φ_{p²}(x) = Φ_p(x^p)`, so the coefficients of `Φ_p` are among those of `Φ_{p²}`.
    rw [Finset.prod_singleton, ← coeff_expand_mul hp.pos,
      cyclotomic_expand_eq_cyclotomic hp dvd_rfl]
    exact coeff_cyclotomic_mul_mem hp hp _
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.prod_pair hpq]
    exact coeff_cyclotomic_mul_mem (hs p (by simp)) (hs q (by simp)) i

/-- If `n` has at most two odd prime factors, every coefficient of `Φₙ` lies in `{-1, 0, 1}`. -/
theorem coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two {n : ℕ}
    (hn : {p ∈ n.primeFactors | Odd p}.card ≤ 2) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [cyclotomic_zero, coeff_one]
    split_ifs <;> simp
  by_cases hsq : Squarefree n
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm : Odd m := by
        refine Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp fun h2 ↦ ?_)
        have := hsq 2 (by rw [← two_mul]; exact mul_dvd_mul_left 2 h2)
        simp at this
      rcases Nat.lt_or_ge m 2 with hm1 | hm1
      · obtain rfl : m = 1 := by lia
        rw [cyclotomic_two, coeff_add, coeff_X, coeff_one]
        split_ifs <;> simp_all
      -- `Φ_{2m}(x) = Φ_m(-x)` changes only the signs of the coefficients.
      rw [← two_mul, cyclotomic_two_mul_of_odd hm (by lia), coeff_comp_neg_X]
      have h := ih m (by lia) (le_trans (Finset.card_le_card (Finset.filter_subset_filter _
        (Nat.primeFactors_mono ⟨2, by ring⟩ (by lia)))) hn) i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases neg_one_pow_eq_or ℤ i with h' | h' <;> rw [h'] <;> lia
    · have hall : {p ∈ n.primeFactors | Odd p} = n.primeFactors :=
        Finset.filter_true_of_mem fun p hp ↦ hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact coeff_cyclotomic_prod_mem (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) (hall ▸ hn) i
  · rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p, hp, m, hm⟩ := hsq
    have hpm : p ∣ p * m := dvd_mul_right p m
    have hm0 : 0 < p * m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [mul_zero] at hm
        lia
      · exact Nat.mul_pos hp.pos h
    -- `Φ_{p²m}(x) = Φ_{pm}(x^p)` spreads out the coefficients of `Φ_{pm}`.
    rw [hm, show p * p * m = p * m * p by ring, ← cyclotomic_expand_eq_cyclotomic hp hpm,
      coeff_expand hp.pos]
    split_ifs
    · refine ih (p * m) (by rw [hm]; nlinarith [hp.two_le]) ?_ _
      rwa [hm, show p * p * m = p * (p * m) by ring, Nat.primeFactors_mul hp.ne_zero hm0.ne',
        hp.primeFactors, Finset.union_eq_right.mpr] at hn
      exact Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0.ne'⟩)
    · simp

/-- For `n < 105` every coefficient of `Φₙ` lies in `{-1, 0, 1}`. -/
theorem coeff_cyclotomic_mem_of_lt_105 {n : ℕ} (hn : n < 105) (i : ℕ) :
    (cyclotomic n ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have h : ∀ m : ℕ, m < 105 → {p ∈ m.primeFactors | Odd p}.card ≤ 2 := by decide +kernel
  exact coeff_cyclotomic_mem_of_card_odd_primeFactors_le_two (h n hn) i

/-- The coefficients of `x⁷` and `x⁴¹` in `Φ₁₀₅` are `-2`, and every other coefficient lies in
`{-1, 0, 1}`. -/
theorem coeff_cyclotomic_105 :
    (cyclotomic 105 ℤ).coeff 7 = -2 ∧ (cyclotomic 105 ℤ).coeff 41 = -2 ∧
      ∀ i, i ≠ 7 → i ≠ 41 → (cyclotomic 105 ℤ).coeff i ∈ ({-1, 0, 1} : Set ℤ) := by
  have hl : TauCeti.cyclotomicCoeffs 105 =
      [1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, 0, -1, 0, -1, 0, -1,
        0, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -2, -1, -1, 0, 0, 1, 1, 1] := by
    decide +kernel
  have hc (i : ℕ) :
      (cyclotomic 105 ℤ).coeff i = (TauCeti.cyclotomicCoeffs 105).reverse.getD i 0 := by
    rw [← TauCeti.ofCoeffList_reverse_cyclotomicCoeffs, coeff_ofCoeffList]
  have key : ∀ i < 49, i ≠ 7 → i ≠ 41 → (TauCeti.cyclotomicCoeffs 105).reverse.getD i 0 = -1 ∨
      (TauCeti.cyclotomicCoeffs 105).reverse.getD i 0 = 0 ∨
      (TauCeti.cyclotomicCoeffs 105).reverse.getD i 0 = 1 := by
    rw [hl]
    decide +kernel
  simp only [hc, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rw [hl]; decide, by rw [hl]; decide, fun i h7 h41 ↦ ?_⟩
  rcases lt_or_ge i 49 with hi | hi
  · exact key i hi h7 h41
  · exact Or.inr (Or.inl (List.getD_eq_default _ _ (by simpa [hl] using hi)))

end Polynomial

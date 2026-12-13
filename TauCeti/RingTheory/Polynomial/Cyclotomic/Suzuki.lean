/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Totient
import TauCeti.Algebra.Polynomial.CompNegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.CompNegX
import TauCeti.RingTheory.Polynomial.Cyclotomic.Schur

/-!
# Suzuki's theorem: every integer is a coefficient of a cyclotomic polynomial

For every integer `z` there are `n ≥ 1` and `i ≤ deg Φₙ` with `[x^i] Φₙ = z`
(`Polynomial.exists_coeff_cyclotomic_eq`, J. Suzuki 1987); in particular the coefficients of
the cyclotomic polynomials are unbounded (`Polynomial.exists_lt_abs_coeff_cyclotomic`).

For odd `t ≥ 3`, take `t` primes in which the sum of any two distinct elements exceeds every
element (`Polynomial.exists_primes_schur`), with largest element `M` and product `n`. By Schur's
theorem (`Polynomial.coeff_cyclotomic_prod_of_isGreatest`) the coefficients of `x^M` and
`x^{M-2}` in `Φₙ` are `1 - t` and `2 - t`. The prime `2` is not among them, so `n` and `M` are
odd, and by `Φ₂ₙ(x) = Φₙ(-x)` (`Polynomial.cyclotomic_two_mul_of_odd`) the same coefficients of
`Φ₂ₙ` are `t - 1` and `t - 2` (`Polynomial.exists_coeff_cyclotomic_of_odd`; for `t = 1` the four
values `0, 1, 0, -1` are coefficients of `Φ₁ = x - 1`). As `t` runs over the odd numbers, these
values cover every integer. A nonzero coefficient sits at an index not exceeding the degree; the
value `0` is taken there by `Φ₄ = x² + 1` at `x¹`.

The proofs are adapted from `POLY/Cyclotomic/Coefficients.lean` of B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>.

## References

* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  §3.3.7, pp. 96–97.
* J. Suzuki, *On coefficients of cyclotomic polynomials*, Proc. Japan Acad. Ser. A Math. Sci. 63
  (1987), 279–280.
-/

public section

namespace Polynomial

/-- For odd `t`, each of `1 - t`, `2 - t`, `t - 1` and `t - 2` is a coefficient of some `Φₙ`
with `n ≥ 1`. For `t ≥ 3` these are the coefficients of `x^M` and `x^{M-2}` in `Φ_{p₁⋯p_t}` and
in `Φ_{2p₁⋯p_t}`, for primes `p₁ < ⋯ < p_t = M` in which the sum of any two distinct elements
exceeds `M`; for `t = 1` they are coefficients of `Φ₁ = x - 1`. -/
theorem exists_coeff_cyclotomic_of_odd {t : ℕ} (hodd : Odd t) :
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 1 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = 2 - t) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 1) ∧
    (∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = t - 2) := by
  obtain rfl | ht : t = 1 ∨ 3 ≤ t := by obtain ⟨a, rfl⟩ := hodd; omega
  · -- `t = 1`: the values `0, 1, 0, -1` are coefficients of `Φ₁ = X - 1`
    exact ⟨⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩, ⟨1, 1, one_pos, by simp [coeff_one]⟩,
      ⟨1, 2, one_pos, by simp [coeff_X, coeff_one]⟩, ⟨1, 0, one_pos, by simp⟩⟩
  obtain ⟨s, rfl, hs, hsum⟩ := exists_primes_schur t
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  set M := s.max' hne
  have hM : IsGreatest (s : Set ℕ) M := s.isGreatest_max' hne
  have hsumM : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q := fun p hp q hq ↦ hsum p hp q hq M hM.1
  obtain ⟨c1, c2⟩ := coeff_cyclotomic_prod_of_isGreatest (R := ℤ) hs hodd hM hsumM
  -- `2 ∉ s`: otherwise a third element `q` of `s` satisfies `M < 2 + q`, so `q + 1 = M`.
  have h2 : 2 ∉ s := by
    intro h2
    obtain ⟨q, hq⟩ : ((s.erase 2).erase M).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨?_, hM.1⟩),
        Finset.card_erase_of_mem h2]
      · omega
      · -- `M = 2` would make `s ⊆ {2}`, against `3 ≤ #s`
        intro hM2
        have := Finset.card_le_card (fun q hq ↦ Finset.mem_singleton.2
          (le_antisymm (hM2 ▸ hM.2 hq) (hs q hq).two_le) : s ⊆ {2})
        simp at this
        omega
    obtain ⟨hqM, hq2, hq⟩ : q ≠ M ∧ q ≠ 2 ∧ q ∈ s := by simpa only [Finset.mem_erase] using hq
    have h1 := hsumM 2 h2 q hq (Ne.symm hq2)
    have h3 := hM.2 hq
    obtain ⟨a, ha⟩ := (hs q hq).eq_two_or_odd'.resolve_left hq2
    obtain ⟨b, hb⟩ :=
      (hs M hM.1).eq_two_or_odd'.resolve_left (by have := (hs q hq).two_le; omega)
    omega
  have hMo : Odd M := (hs M hM.1).eq_two_or_odd'.resolve_left fun h ↦ h2 (h ▸ hM.1)
  have hM3 : 3 ≤ M := by
    have := (hs M hM.1).two_le
    obtain ⟨a, ha⟩ := hMo
    omega
  have hn0 : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp ↦ (hs p hp).pos
  have hn1 : 1 < ∏ p ∈ s, p :=
    (by omega : 1 < M).trans_le (Nat.le_of_dvd hn0 (Finset.dvd_prod_of_mem _ hM.1))
  have hnodd : Odd (∏ p ∈ s, p) := by
    refine Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 fun h ↦ h2 ?_)
    obtain ⟨q, hq, h2q⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h
    exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs q hq)).1 h2q ▸ hq
  have hneg := cyclotomic_two_mul_of_odd hnodd hn1 ℤ
  refine ⟨⟨_, _, hn0, c1⟩, ⟨_, _, hn0, c2⟩, ⟨2 * ∏ p ∈ s, p, M, by omega, ?_⟩,
    ⟨2 * ∏ p ∈ s, p, M - 2, by omega, ?_⟩⟩
  · rw [hneg, coeff_comp_neg_X, c1, hMo.neg_one_pow]
    ring
  · rw [hneg, coeff_comp_neg_X, c2, (Nat.Odd.sub_even (by omega) hMo even_two).neg_one_pow]
    ring

/-- **Suzuki's theorem**: every integer is a coefficient of some `Φₙ`, `n ≥ 1`, at an index not
exceeding its degree. -/
theorem exists_coeff_cyclotomic_eq (z : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ i ≤ (cyclotomic n ℤ).natDegree ∧ (cyclotomic n ℤ).coeff i = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · -- `Φ₄ = X ^ 2 + 1`
    refine ⟨4, 1, by norm_num, ?_, ?_⟩
    · rw [natDegree_cyclotomic, show 4 = 2 ^ 2 by rfl, Nat.totient_prime_pow Nat.prime_two
        two_pos]
      norm_num
    · rw [show 4 = 2 ^ (1 + 1) by rfl, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
      simp [Finset.sum_range_succ, coeff_one]
  suffices h : ∃ n i : ℕ, 0 < n ∧ (cyclotomic n ℤ).coeff i = z by
    obtain ⟨n, i, hn, h⟩ := h
    exact ⟨n, i, hn, le_natDegree_of_ne_zero (h ▸ hz), h⟩
  rcases le_or_gt z 1 with hz1 | hz1
  · obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 1 - z)
    rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1) ⟨a, by omega⟩).2.1
      exact ⟨n, i, hn, by rw [h]; push_cast; omega⟩
    · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u) ⟨a, ha⟩).1
      exact ⟨n, i, hn, by rw [h]; omega⟩
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  rcases Nat.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 1)
      ⟨a, by omega⟩).2.2.1
    exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩
  · obtain ⟨n, i, hn, h⟩ := (exists_coeff_cyclotomic_of_odd (t := u + 2)
      ⟨a + 1, by omega⟩).2.2.2
    exact ⟨n, i, hn, by rw [h]; push_cast; ring⟩

/-- **Unbounded coefficients**: for every bound `B` some `Φₙ`, `n ≥ 1`, has a coefficient of
absolute value greater than `B`. -/
theorem exists_lt_abs_coeff_cyclotomic (B : ℤ) :
    ∃ n i : ℕ, 0 < n ∧ B < |(cyclotomic n ℤ).coeff i| := by
  obtain ⟨n, i, hn, -, h⟩ := exists_coeff_cyclotomic_eq (|B| + 1)
  refine ⟨n, i, hn, ?_⟩
  rw [h, abs_of_nonneg (by positivity)]
  have := le_abs_self B
  omega

end Polynomial

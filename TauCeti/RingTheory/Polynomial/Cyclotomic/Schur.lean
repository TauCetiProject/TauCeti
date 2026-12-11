/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics
import TauCeti.NumberTheory.PrimeCounting.Asymptotics

/-!
# Schur's theorem on the coefficients of cyclotomic polynomials

Let `s` be a finite set of primes with an odd number `t` of elements, and suppose that the sum of
any two distinct elements of `s` exceeds `M`. Then, over every ring,
`Φ_{∏ s} · (1 - x) ≡ 1 - ∑_{p ∈ s} x^p` modulo `x^{M+1}`, so the coefficient of `x^k` in
`Φ_{∏ s}` is `1 - #{p ∈ s | p ≤ k}` for `k ≤ M`. If `M` is the largest element of `s`, the
coefficients of `x^M` and `x^{M-2}` are `1 - t` and `2 - t` (Schur). Sets of primes with the
required sum property exist in every size: any `t` primes in an interval `(N, 2N]` will do, and
such an interval contains at least `t` primes for large `N` by the prime number theorem.

## Main results

* `Polynomial.exists_primes_schur`: for every `t` there is a set of `t` primes in which the sum
  of any two distinct elements exceeds every element.
* `Polynomial.coeff_cyclotomic_prod_mul_one_sub_X`: for a set `s` of an odd number of primes
  whose pairwise sums of distinct elements exceed `M`, the coefficients of `Φ_{∏ s} · (1 - x)`
  and `1 - ∑_{p ∈ s} x^p` agree up to `x^M`.
* `Polynomial.coeff_cyclotomic_prod_eq_one_sub_card_filter`: under the same hypotheses, the
  coefficient of `x^k` in `Φ_{∏ s}` is `1 - #{p ∈ s | p ≤ k}` for `k ≤ M`.
* `Polynomial.coeff_cyclotomic_prod_of_isGreatest` (Schur): if moreover `M` is the largest
  element of `s`, the coefficients of `x^M` and `x^{M-2}` in `Φ_{∏ s}` are `1 - #s` and `2 - #s`.

The truncation is proved by adding one prime at a time with Mathlib's
`Polynomial.cyclotomic_expand_eq_cyclotomic_mul` (`Φ_m(x^p) = Φ_{mp} Φ_m` for a prime `p ∤ m`),
keeping track of both parities of the number of primes. The proofs are adapted from
`POLY/Cyclotomic/Coefficients.lean` of B. Braams, `lean-POLY`,
<https://github.com/bjbraams/lean-POLY>.

## References

* N. Bourbaki, *Algebra II, Chapters 4–7*, Springer, 2003, Chapter V, §11, Exercise 19(b),
  p. A.V.165.
* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  §3.3.7, pp. 96–97.
-/

public section

open Filter Topology

namespace Polynomial

/-- The cross terms of the truncation vanish modulo `x^{M+1}`: if a ring homomorphism `π` kills
`x^{M+1}`, then for `p ∈ s` and `S ⊆ s` not containing `p` it kills both
`x^p · ∑_{q ∈ S} x^q` and `∑_{q ∈ S} x^{pq}`. -/
private theorem map_X_pow_mul_sum_eq_zero {R Q : Type*} [Semiring R] [Semiring Q]
    (π : R[X] →+* Q) {M : ℕ} (hπ : π (X ^ (M + 1)) = 0) {s S : Finset ℕ} {p : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) (hp : p ∈ s)
    (hS : S ⊆ s) (hpS : p ∉ S) :
    π X ^ p * ∑ q ∈ S, π X ^ q = 0 ∧ ∑ q ∈ S, π X ^ (p * q) = 0 := by
  have hz : ∀ e, M < e → π X ^ e = 0 := fun e he ↦ by
    rw [← map_pow, ← Nat.add_sub_cancel' he, pow_add, map_mul, hπ, zero_mul]
  have hlt : ∀ q ∈ S, M < p + q := fun q hq ↦ hsum p hp q (hS hq) (fun h ↦ hpS (h ▸ hq))
  refine ⟨?_, Finset.sum_eq_zero fun q hq ↦ hz _ ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun q hq ↦ by rw [← pow_add]; exact hz _ (hlt q hq)
  · have h1 := hlt q hq
    have h2 := (hs p hp).two_le
    have h3 := (hs q (hS hq)).two_le
    nlinarith

/-- Both parities of the truncation of `Φ_{∏ S}` modulo `x^{M+1}`, for the induction on `S`:
writing `σ = ∑_{q ∈ S} x^q`, one has `Φ_{∏ S} · (1 - x) ≡ 1 - σ` for `#S` odd and
`Φ_{∏ S} · (1 - σ) ≡ 1 - x` for `#S` even. -/
private theorem mk_cyclotomic_prod_mul {R : Type*} [CommRing R] {s : Finset ℕ} {M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) {S : Finset ℕ} (hS : S ⊆ s)
    (hne : S.Nonempty) :
    (Odd S.card → Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)})
        (cyclotomic (∏ p ∈ S, p) R * (1 - X)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) (1 - ∑ q ∈ S, X ^ q)) ∧
    (Even S.card → Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)})
        (cyclotomic (∏ p ∈ S, p) R * (1 - ∑ q ∈ S, X ^ q)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) (1 - X)) := by
  -- Expansion by `p > 0` preserves congruence modulo `x^{M+1}`.
  have hexp : ∀ {p : ℕ}, 0 < p → ∀ {f g : R[X]},
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) f =
        Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) g →
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) (expand R p f) =
        Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)}) (expand R p g) := by
    intro p hp f g h
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h ⊢
    have h2 := _root_.map_dvd (expand R p) h
    rw [map_sub, map_pow, expand_X] at h2
    exact dvd_trans (pow_dvd_pow_of_dvd (dvd_pow_self X hp.ne') _) h2
  set π := Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (M + 1)})
  induction hne using Finset.Nonempty.cons_induction with
  | singleton p =>
    have hp : Fact p.Prime := ⟨hs p (hS (Finset.mem_singleton_self p))⟩
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    have := cyclotomic_prime_mul_X_sub_one R p
    rw [Finset.prod_singleton, Finset.sum_singleton]
    congr 1
    linear_combination -this
  | cons p S hpS _ ih =>
    rw [Finset.cons_subset] at hS
    have hp := hs p hS.1
    have hpm : ¬ p ∣ ∏ q ∈ S, q := by
      rw [hp.prime.dvd_finsetProd_iff]
      rintro ⟨q, hq, hpq⟩
      rw [Nat.prime_dvd_prime_iff_eq hp (hs q (hS.2 hq))] at hpq
      exact hpS (hpq ▸ hq)
    have key := congrArg π (cyclotomic_expand_eq_cyclotomic_mul hp hpm R)
    obtain ⟨h4, h5⟩ := map_X_pow_mul_sum_eq_zero π
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)) hs hsum hS.1 hS.2 hpS
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons, mul_comm p]
    simp only [map_mul, map_sub, map_one, map_add, map_sum, map_pow] at key ⊢
    rcases Nat.even_or_odd S.card with he | ho
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr he.add_one)⟩
      have h2 := (ih hS.2).2 he
      have h3 := hexp hp.pos h2
      simp only [map_mul, map_sub, map_one, map_sum, map_pow, expand_X, ← pow_mul,
        map_pow, h5] at h3 h2
      linear_combination -(1 - ∑ x ∈ S, π X ^ x) * key - π (cyclotomic ((∏ x ∈ S, x) * p) R) * h2
        + (1 - ∑ x ∈ S, π X ^ x) * h3 + h4
    · refine ⟨fun h ↦ absurd h (Nat.not_odd_iff_even.mpr ho.add_one), fun _ ↦ ?_⟩
      have h2 := (ih hS.2).1 ho
      have h3 := hexp hp.pos h2
      simp only [map_mul, map_sub, map_one, map_sum, map_pow, expand_X, ← pow_mul,
        map_pow, h5] at h3 h2
      linear_combination -(1 - π X ^ p) * (1 - π X) * key
        - π (cyclotomic ((∏ x ∈ S, x) * p) R) * (1 - π X ^ p) * h2 + (1 - π X) * h3
        - π (cyclotomic ((∏ x ∈ S, x) * p) R) * h4

variable {R : Type*} [Ring R]

/-- **Truncation of `Φ_{p₁⋯p_t}`**: if `s` is a set of an odd number of primes and the sum of
any two distinct elements of `s` exceeds `M`, then `Φ_{∏ s} · (1 - x)` and `1 - ∑_{p ∈ s} x^p`
have the same coefficient of `x^k` for every `k ≤ M`, over every ring. -/
theorem coeff_cyclotomic_prod_mul_one_sub_X {s : Finset ℕ} {M : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hodd : Odd s.card) (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) {k : ℕ} (hk : k ≤ M) :
    (cyclotomic (∏ p ∈ s, p) R * (1 - X)).coeff k = (1 - ∑ p ∈ s, X ^ p : R[X]).coeff k := by
  have h := (mk_cyclotomic_prod_mul (R := ℤ) hs hsum subset_rfl
    (Finset.card_pos.mp hodd.pos)).1 hodd
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have hZ := sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans (h k (Nat.lt_succ_of_le hk)))
  -- Both sides are images of the corresponding integer polynomials.
  have hL : cyclotomic (∏ p ∈ s, p) R * (1 - X) =
      (cyclotomic (∏ p ∈ s, p) ℤ * (1 - X)).map (Int.castRingHom R) := by
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, map_X,
      map_cyclotomic_int]
  have hR : (1 - ∑ p ∈ s, X ^ p : R[X]) = (1 - ∑ p ∈ s, X ^ p : ℤ[X]).map (Int.castRingHom R) := by
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_pow,
      map_X]
  rw [hL, hR, coeff_map, coeff_map, hZ]

/-- If `s` is a set of an odd number of primes and the sum of any two distinct elements of `s`
exceeds `M`, then for `k ≤ M` the coefficient of `x^k` in `Φ_{∏ s}` is `1 - #{p ∈ s | p ≤ k}`,
over every ring. -/
theorem coeff_cyclotomic_prod_eq_one_sub_card_filter {s : Finset ℕ} {M : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hodd : Odd s.card) (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q)
    {k : ℕ} (hk : k ≤ M) :
    (cyclotomic (∏ p ∈ s, p) R).coeff k = 1 - ((s.filter (· ≤ k)).card : R) := by
  have hc : ∀ j ≤ M, (cyclotomic (∏ p ∈ s, p) R * (1 - X)).coeff j =
      (if j = 0 then 1 else 0) - ∑ q ∈ s, if j = q then 1 else 0 := by
    intro j hj
    rw [coeff_cyclotomic_prod_mul_one_sub_X hs hodd hsum hj, coeff_sub, coeff_one,
      finsetSum_coeff]
    simp only [coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  induction k with
  | zero =>
    have := hc 0 (Nat.zero_le _)
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_zero, sub_zero, ↓reduceIte] at this
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have := (hs q hq).two_le
    simp only [Nat.le_zero, eq_comm (a := 0)]
  | succ k ih =>
    have := hc (k + 1) hk
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X, ih (by omega),
      Nat.add_one_ne_zero, ↓reduceIte, zero_sub] at this
    rw [sub_eq_iff_eq_add] at this
    have hsplit : ∑ q ∈ s, (if q ≤ k + 1 then (1 : R) else 0) =
        ∑ q ∈ s, ((if k + 1 = q then 1 else 0) + if q ≤ k then 1 else 0) :=
      Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> first | omega | simp
    rw [this, hsplit, Finset.sum_add_distrib]
    abel

/-- **Schur's theorem**: if `s` is a set of an odd number of primes with largest element `M` and
the sum of any two distinct elements of `s` exceeds `M`, then the coefficients of `x^M` and
`x^{M-2}` in `Φ_{∏ s}` are `1 - #s` and `2 - #s`, over every ring. For `s = {2}`
these are the coefficients of `x²` and `x⁰` in `Φ₂ = x + 1`. -/
theorem coeff_cyclotomic_prod_of_isGreatest {s : Finset ℕ} {M : ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hodd : Odd s.card) (hM : IsGreatest (s : Set ℕ) M)
    (hsum : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → M < p + q) :
    (cyclotomic (∏ p ∈ s, p) R).coeff M = 1 - s.card ∧
      (cyclotomic (∏ p ∈ s, p) R).coeff (M - 2) = 2 - s.card := by
  have hMs : M ∈ s := hM.1
  have hle : ∀ q ∈ s, q ≤ M := fun q hq ↦ hM.2 hq
  -- Every element other than `M` is at most `M - 2`: otherwise `M - 1` and `M` are both prime,
  -- so `s ⊆ {2, 3}`, and `#s` odd forces `s = {M}`.
  have hle2 : ∀ q ∈ s, q ≠ M → q ≤ M - 2 := by
    intro q hq hqM
    by_contra hcon
    have hq1 : q + 1 = M := by have := hle q hq; omega
    have hq2 : q = 2 := by
      rcases (hs q hq).eq_two_or_odd' with h | ⟨a, ha⟩
      · exact h
      rcases (hs M hMs).eq_two_or_odd' with h' | ⟨b, hb⟩
      · have := (hs q hq).two_le; omega
      · omega
    have hsub : s ⊆ {2, 3} := fun r hr ↦ by
      have := hle r hr
      have := (hs r hr).two_le
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hcard : s.card = 1 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := 2) (b := 3))
      obtain ⟨c, hc⟩ := hodd
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    exact hqM ((Finset.mem_singleton.mp hq).trans (Finset.mem_singleton.mp hMs).symm)
  have hfilter : s.filter (· ≤ M - 2) = s.erase M := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase]
    have := (hs M hMs).two_le
    constructor
    · rintro ⟨hq, hqM⟩
      exact ⟨by omega, hq⟩
    · rintro ⟨hqM, hq⟩
      exact ⟨hq, hle2 q hq hqM⟩
  rw [coeff_cyclotomic_prod_eq_one_sub_card_filter hs hodd hsum le_rfl,
    coeff_cyclotomic_prod_eq_one_sub_card_filter hs hodd hsum (Nat.sub_le M 2), hfilter,
    Finset.filter_true_of_mem hle, Finset.card_erase_of_mem hMs,
    Nat.cast_sub (Finset.card_pos.mpr ⟨M, hMs⟩)]
  exact ⟨rfl, by rw [Nat.cast_one, sub_sub_eq_add_sub, one_add_one_eq_two]⟩

/-- **Primes for Schur's theorem**: for every `t` there is a set of `t` primes in which the sum of
any two distinct elements exceeds every element. Any `t` primes in an interval `(N, 2N]` have
this property, and such an interval contains at least `t` primes for `N` large. -/
theorem exists_primes_schur (t : ℕ) :
    ∃ s : Finset ℕ, s.card = t ∧ (∀ p ∈ s, p.Prime) ∧
      ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p ≠ q → r < p + q := by
  have hlim : Tendsto (fun x : ℝ ↦ ((Nat.primeCounting ⌊2 * x⌋₊ : ℝ) -
      Nat.primeCounting ⌊x⌋₊) / (x / Real.log x)) atTop (𝓝 (2 - 1)) := by
    simpa only [one_mul] using TauCeti.tendsto_primeCounting_mul_sub_mul_div (a := 1) (b := 2)
      (by norm_num) (by norm_num)
  have hinf : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊2 * x⌋₊ : ℝ) -
      Nat.primeCounting ⌊x⌋₊) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop (by norm_num) hlim
      TauCeti.Real.tendsto_div_log_atTop).congr' ?_
    filter_upwards [TauCeti.Real.tendsto_div_log_atTop.eventually_gt_atTop 0] with x hx
    exact div_mul_cancel₀ _ hx.ne'
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hinf.eventually_ge_atTop (t : ℝ))
  set N := ⌈max X 0⌉₊
  have hN := hX N ((le_max_left _ _).trans (Nat.le_ceil _))
  rw [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
    Nat.floor_natCast] at hN
  have hsub : Nat.primesLE N ⊆ Nat.primesLE (2 * N) := Nat.primesLE_mono (by omega)
  have hcard : t ≤ (Nat.primesLE (2 * N) \ Nat.primesLE N).card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    have hmono := Nat.monotone_primeCounting (show N ≤ 2 * N by omega)
    rw [← Nat.cast_sub hmono] at hN
    exact_mod_cast hN
  obtain ⟨s, hs, hst⟩ := Finset.exists_subset_card_eq hcard
  have hmem : ∀ p ∈ s, N < p ∧ p ≤ 2 * N ∧ p.Prime := fun p hp ↦ by
    have := hs hp
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, not_and] at this
    exact ⟨by by_contra h; exact this.2 (by omega) this.1.2, this.1.1, this.1.2⟩
  refine ⟨s, hst, fun p hp ↦ (hmem p hp).2.2, fun p hp q hq r hr _ ↦ ?_⟩
  have h1 := (hmem r hr).2.1
  have h2 := (hmem p hp).1
  have h3 := (hmem q hq).1
  omega

end Polynomial

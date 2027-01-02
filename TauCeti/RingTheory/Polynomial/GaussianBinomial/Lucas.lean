/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Cyclotomic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Vandermonde
public import TauCeti.Algebra.Ring.QInteger

/-!
# The q-Lucas formula

If `q^p = 1` and the interior coefficients in row `p` vanish, q-Vandermonde
collapses to a two-term recursion. This yields the q-Lucas formula over a
semiring. In particular, multiplication of normalized q-divided powers of
exponents divisible by `p` reduces to the ordinary binomial law.
-/

public section

namespace TauCeti

open Finset QCrys

variable {R : Type*} {p : ℕ}

section Semiring

variable [Semiring R] {q : R} (hp : 0 < p) (hq : q ^ p = 1)
  (hrow : ∀ k, 0 < k → k < p → gaussianBinomial q p k = 0)

include hp hq hrow in
/-- Only the two ends of row `p` can contribute to q-Vandermonde. -/
theorem gaussianBinomial_add_period (n k : ℕ) :
    gaussianBinomial q (p + n) k =
      gaussianBinomial q n k + if p ≤ k then gaussianBinomial q n (k - p) else 0 := by
  rw [gaussianBinomial_add_eq_sum, sum_range_succ', Nat.sub_zero, Nat.sub_zero,
    Nat.mul_comm k p, pow_mul, hq, one_pow, gaussianBinomial_zero_right, one_mul, one_mul,
    add_comm]
  congr 1
  have hz (j : ℕ) (hj : j + 1 ≠ p) : gaussianBinomial q p (j + 1) = 0 := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact hrow _ (Nat.succ_pos _) h
    · exact gaussianBinomial_eq_zero_of_lt _ h
  split
  next hl =>
    rw [sum_eq_single (p - 1)]
    · rw [Nat.sub_add_cancel hp, Nat.sub_self, mul_zero, pow_zero, gaussianBinomial_self,
        one_mul, one_mul]
    · intro j _ hj
      rw [hz j (by omega), mul_zero, zero_mul]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  next hl =>
    refine sum_eq_zero fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [hz j (by omega), mul_zero, zero_mul]

include hp hq hrow in
/-- **q-Lucas formula.** The upper digits contribute an ordinary binomial coefficient.
The lower digits retain their Gaussian binomial, including the zero in case of a carry. -/
theorem gaussianBinomial_lucas {a b : ℕ} (ha : a < p) (hb : b < p) (n k : ℕ) :
    gaussianBinomial q (p * n + a) (p * k + b) =
      (n.choose k : R) * gaussianBinomial q a b := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.mul_zero, zero_add, Nat.mul_succ, gaussianBinomial_eq_zero_of_lt _ (by omega)]
      simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ p,
      gaussianBinomial_add_period hp hq hrow, ih]
    cases k with
    | zero => simp [hb.not_ge]
    | succ k =>
      have he : p * (k + 1) + b = p * k + b + p := by rw [Nat.mul_succ, Nat.add_right_comm]
      rw [he, ite_eq_left (Nat.le_add_left _ _), Nat.add_sub_cancel, ih,
        Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

end Semiring

section CommRing

open Polynomial Ideal

variable [CommRing R] {q : R}

/-- The q-Lucas formula at a cyclotomic root, with no domain or invertibility
hypotheses on the coefficient ring. -/
theorem gaussianBinomial_lucas_of_isRoot_cyclotomic (hp : 0 < p)
    (hq : (cyclotomic p R).IsRoot q) {a b : ℕ} (ha : a < p) (hb : b < p) (n k : ℕ) :
    gaussianBinomial q (p * n + a) (p * k + b) =
      (n.choose k : R) * gaussianBinomial q a b := by
  have hq' : q ^ p = 1 := by
    simpa [sub_eq_zero] using hq.dvd (cyclotomic.dvd_X_pow_sub_one p R)
  refine gaussianBinomial_lucas hp hq' ?_ ha hb n k
  intro i hi hi'
  exact gaussianBinomial_eq_zero_of_isRoot_cyclotomic hq (dvd_refl _)
    (fun h ↦ hi'.not_ge (Nat.le_of_dvd hi h))

/-- For prime `p`, the error in the q-Lucas formula is divisible by `[p]_q`. -/
theorem qInteger_dvd_gaussianBinomial_sub (hp : p.Prime) {a b : ℕ} (ha : a < p) (hb : b < p)
    (q : R) (n k : ℕ) :
    qInteger q p ∣ gaussianBinomial q (p * n + a) (p * k + b) -
      (n.choose k : R) * gaussianBinomial q a b := by
  let : Fact p.Prime := ⟨hp⟩
  let J := span {qInteger q p}
  let π := Ideal.Quotient.mk J
  have hq : (cyclotomic p (R ⧸ J)).IsRoot (π q) := by
    have hz : π (qInteger q p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _)
    rw [map_qInteger] at hz
    simpa only [IsRoot.def, cyclotomic_prime, eval_finsetSum, eval_pow, eval_X,
      qInteger_eq_sum] using hz
  rw [← mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul,
    map_natCast, map_gaussianBinomial, map_gaussianBinomial, sub_eq_zero]
  exact gaussianBinomial_lucas_of_isRoot_cyclotomic hp.pos hq ha hb n k

/-- The multiplication coefficient between blocks reduces to the ordinary
binomial coefficient at the prism generator `[p]_q`. -/
theorem qInteger_dvd_gaussianBinomial_mul_sub_choose (hp : p.Prime) (q : R) (n k : ℕ) :
    qInteger q p ∣ gaussianBinomial q (p * n) (p * k) - (n.choose k : R) := by
  simpa using qInteger_dvd_gaussianBinomial_sub hp hp.pos hp.pos q n k

end CommRing

end TauCeti

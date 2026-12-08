/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.FormalProduct

/-!
# The formal q-binomial theorem with base `X`

For elements `a`, `b` of a commutative ring `R` and `k : ℕ`, this file proves the q-binomial
theorem in `R⟦X⟧` with base `q = X`, argument `b X` and numerator parameter `a X ^ k`:

`∑_{n ≥ 0} (a X ^ k; X)_n (b X) ^ n / (X; X)_n = (a b X ^ (k + 1); X)_∞ / (b X; X)_∞`.

The `n`-th term is divisible by `X ^ n`, so the series converges coefficientwise. Both infinite
products are formal positive tails, and `(a b X ^ (k + 1); X)_∞` is the positive tail
`∏_{j ≥ 1} (1 - a b X ^ j)` with its first `k` factors `(a b X; X)_k` removed; the statement clears
this finite product into the denominator. At `k = 0` it is the classical identity
`∑ (a; X)_n (b X) ^ n / (X; X)_n = (a b X; X)_∞ / (b X; X)_∞`. The shift `k = 1` gives the
expansion used for the crank generating function, where the numerator parameter `a X` depends on
the base.

The finite products `(X; X)_n` have constant coefficient `1`, and their inverses are the formal
inverses `PowerSeries.invOfUnit`. The base `X` is not a constant of `R`, so this identity is not
a specialization of `TauCeti.qBinomialSeries`, whose base lies in the coefficient ring.

## Main results

* `TauCeti.hasSum_qPochhammer_mul_pow_mul_invOfUnit_qPochhammer`: the formal q-binomial theorem,
  as a sum in the coefficientwise topology, for every topology on `R`.

## Proof

Allow the argument `b` to be a power series. The sum `S(b)` of the series then satisfies the
functional equation `(1 - b X) S(b) = (1 - a b X) S(b X)`, because consecutive terms satisfy
`(1 - X ^ (n + 1)) tₙ₊₁ = b X (1 - a X ^ n) tₙ`. Iterating `N` times gives
`S(b) (b X; X)_N = (a b X; X)_N S(b X ^ N)`, and `S(b X ^ N) ≡ 1` modulo `X ^ (N + 1)`.

## References

* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, (1.3.2) and its proof.
-/

public section

open Finset PowerSeries PowerSeries.WithPiTopology

namespace TauCeti

variable {R : Type*} [CommRing R]

/-! ### Power series parameters -/

/-- The `n`-th term `(a; X)_n (b X) ^ n / (X; X)_n` of the q-binomial series with power series
parameters `a` and `b`. -/
private noncomputable def qBinomialTerm (a b : R⟦X⟧) (n : ℕ) : R⟦X⟧ :=
  qPochhammer a X n * (b * X) ^ n * (qPochhammer X X n).invOfUnit 1

/-- The sum of the q-binomial series with power series parameters, defined coefficientwise: only
the terms with `n ≤ d` contribute to the coefficient of `X ^ d`. -/
private noncomputable def qBinomialSum (a b : R⟦X⟧) : R⟦X⟧ :=
  mk fun d ↦ ∑ n ∈ range (d + 1), coeff d (qBinomialTerm a b n)

private theorem qPochhammer_X_X_mul_invOfUnit (n : ℕ) :
    qPochhammer (X : R⟦X⟧) X n * (qPochhammer X X n).invOfUnit 1 = 1 :=
  mul_invOfUnit _ _ (by simp [qPochhammer_def, map_prod])

private theorem coeff_qBinomialTerm_of_lt (a b : R⟦X⟧) {d n : ℕ} (h : d < n) :
    coeff d (qBinomialTerm a b n) = 0 :=
  X_pow_dvd_iff.mp ⟨qPochhammer a X n * b ^ n * (qPochhammer X X n).invOfUnit 1,
    by rw [qBinomialTerm]; ring⟩ d h

/-- The sum agrees with every partial sum of at least `M` terms modulo `X ^ M`. -/
private theorem X_pow_dvd_qBinomialSum_sub (a b : R⟦X⟧) (M : ℕ) :
    X ^ M ∣ qBinomialSum a b - ∑ n ∈ range M, qBinomialTerm a b n := by
  refine X_pow_dvd_iff.mpr fun d hd ↦ ?_
  rw [map_sub, qBinomialSum, coeff_mk, map_sum, sub_eq_zero]
  refine sum_subset (range_subset_range.mpr (by omega)) fun n _ hn ↦ ?_
  exact coeff_qBinomialTerm_of_lt a b (by simpa using hn)

private theorem qBinomialTerm_mul_X (a b : R⟦X⟧) (n : ℕ) :
    qBinomialTerm a (b * X) n = X ^ n * qBinomialTerm a b n := by
  simp only [qBinomialTerm]
  ring

/-- Consecutive terms satisfy `(1 - X ^ (n + 1)) tₙ₊₁ = b X (1 - a X ^ n) tₙ`. -/
private theorem one_sub_X_pow_mul_qBinomialTerm_succ (a b : R⟦X⟧) (n : ℕ) :
    (1 - X ^ (n + 1)) * qBinomialTerm a b (n + 1) =
      b * X * (1 - a * X ^ n) * qBinomialTerm a b n := by
  have hu : (1 - X ^ (n + 1)) * (qPochhammer (X : R⟦X⟧) X (n + 1)).invOfUnit 1 =
      (qPochhammer X X n).invOfUnit 1 := by
    have h₁ := qPochhammer_X_X_mul_invOfUnit (R := R) (n + 1)
    have h₂ := qPochhammer_X_X_mul_invOfUnit (R := R) n
    set u := (qPochhammer (X : R⟦X⟧) X (n + 1)).invOfUnit 1
    rw [qPochhammer_succ] at h₁
    linear_combination (qPochhammer X X n).invOfUnit 1 * h₁ - (1 - X ^ (n + 1)) * u * h₂
  simp only [qBinomialTerm, qPochhammer_succ a X n]
  linear_combination (qPochhammer a X n * (1 - a * X ^ n) * (b * X) ^ (n + 1)) * hu

/-- The partial sums satisfy the functional equation of the q-binomial series exactly, with the
right-hand side one term shorter. -/
private theorem sum_range_succ_qBinomialTerm_sub (a b : R⟦X⟧) (M : ℕ) :
    ∑ n ∈ range (M + 1), qBinomialTerm a b n - ∑ n ∈ range (M + 1), qBinomialTerm a (b * X) n =
      b * X * ∑ n ∈ range M, qBinomialTerm a b n -
        a * b * X * ∑ n ∈ range M, qBinomialTerm a (b * X) n := by
  calc _ = ∑ n ∈ range (M + 1), (1 - X ^ n) * qBinomialTerm a b n := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun n _ ↦ by rw [qBinomialTerm_mul_X]; ring
    _ = ∑ n ∈ range M, (1 - X ^ (n + 1)) * qBinomialTerm a b (n + 1) := by
        rw [sum_range_succ']
        simp
    _ = _ := by
        simp_rw [one_sub_X_pow_mul_qBinomialTerm_succ, qBinomialTerm_mul_X, mul_sum,
          ← sum_sub_distrib]
        exact sum_congr rfl fun n _ ↦ by ring

private theorem eq_zero_of_forall_X_pow_dvd {f : R⟦X⟧} (h : ∀ M, X ^ M ∣ f) : f = 0 := by
  ext d
  simpa using X_pow_dvd_iff.mp (h (d + 1)) d (by omega)

/-- **The functional equation** `(1 - b X) S(b) = (1 - a b X) S(b X)`. -/
private theorem one_sub_mul_X_mul_qBinomialSum (a b : R⟦X⟧) :
    (1 - b * X) * qBinomialSum a b = (1 - a * b * X) * qBinomialSum a (b * X) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_X_pow_dvd fun M ↦ ?_
  set P := fun c M ↦ ∑ n ∈ range M, qBinomialTerm a c n
  have hX {c : R⟦X⟧} : X ^ (M + 1) ∣ X * (qBinomialSum a c - P c M) := by
    rw [pow_succ']
    exact mul_dvd_mul_left X (X_pow_dvd_qBinomialSum_sub a c M)
  have key : (1 - b * X) * qBinomialSum a b - (1 - a * b * X) * qBinomialSum a (b * X) =
      (qBinomialSum a b - P b (M + 1)) - (qBinomialSum a (b * X) - P (b * X) (M + 1)) -
        b * (X * (qBinomialSum a b - P b M)) +
          a * b * (X * (qBinomialSum a (b * X) - P (b * X) M)) := by
    linear_combination sum_range_succ_qBinomialTerm_sub a b M
  rw [key]
  refine (pow_dvd_pow X M.le_succ).trans (dvd_add (dvd_sub (dvd_sub ?_ ?_) (hX.mul_left b))
    (hX.mul_left (a * b)))
  · exact X_pow_dvd_qBinomialSum_sub a b (M + 1)
  · exact X_pow_dvd_qBinomialSum_sub a (b * X) (M + 1)

/-- Iterating the functional equation: `S(b) (b X; X)_N = (a b X; X)_N S(b X ^ N)`. -/
private theorem qBinomialSum_mul_qPochhammer (a b : R⟦X⟧) (N : ℕ) :
    qBinomialSum a b * qPochhammer (b * X) X N =
      qPochhammer (a * b * X) X N * qBinomialSum a (b * X ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := one_sub_mul_X_mul_qBinomialSum a (b * X ^ N)
    rw [mul_assoc b, ← pow_succ] at h
    rw [qPochhammer_succ, qPochhammer_succ]
    linear_combination (1 - b * X * X ^ N) * ih + qPochhammer (a * b * X) X N * h

/-- With argument `b X ^ N`, every term after the first is divisible by `X ^ (N + 1)`. -/
private theorem X_pow_dvd_qBinomialSum_mul_X_pow_sub_one (a b : R⟦X⟧) (N : ℕ) :
    X ^ (N + 1) ∣ qBinomialSum a (b * X ^ N) - 1 := by
  have h₀ : qBinomialTerm a (b * X ^ N) 0 = 1 := by
    simpa [qBinomialTerm] using qPochhammer_X_X_mul_invOfUnit (R := R) 0
  have hterm (n : ℕ) : X ^ (N + 1) ∣ qBinomialTerm a (b * X ^ N) (n + 1) :=
    (pow_dvd_pow X (show N + 1 ≤ (n + 1) * (N + 1) by nlinarith)).trans
      ⟨qPochhammer a X (n + 1) * b ^ (n + 1) * (qPochhammer X X (n + 1)).invOfUnit 1,
        by rw [qBinomialTerm]; ring⟩
  have h := X_pow_dvd_qBinomialSum_sub a (b * X ^ N) (N + 1)
  rw [sum_range_succ', h₀] at h
  convert dvd_add h (dvd_sum fun n _ ↦ hterm n) using 1
  ring

/-- The algebraic content of the q-binomial theorem, for constant parameters. -/
private theorem qBinomialSum_mul_qPochhammer_mul_formalQPochhammerTail (a b : R) (k : ℕ) :
    qBinomialSum (C a * X ^ k) (C b) *
        (qPochhammer (C (a * b) * X) X k * formalQPochhammerTail b) =
      formalQPochhammerTail (a * b) := by
  refine eq_of_forall_jet_eq fun N ↦ ?_
  have htail : jet R N (formalQPochhammerTail b) = jet R N (qPochhammer (C b * X) X N) :=
    jet_eq_jet_iff.mpr fun d hd ↦ coeff_formalQPochhammerTail_of_le b hd.le
  have htail' : jet R N (formalQPochhammerTail (a * b)) =
      jet R N (qPochhammer (C (a * b) * X) X (k + N)) :=
    jet_eq_jet_iff.mpr fun d hd ↦ coeff_formalQPochhammerTail_of_le (a * b) (by omega)
  have hone : jet R N (qBinomialSum (C a * X ^ k) (C b * X ^ N)) = 1 := by
    rw [← map_one (jet R N), ← sub_eq_zero, ← map_sub, jet_eq_zero_iff]
    exact (pow_dvd_pow X N.le_succ).trans (X_pow_dvd_qBinomialSum_mul_X_pow_sub_one _ _ N)
  have hfactor : qPochhammer (C a * X ^ k * C b * X) X N =
      qPochhammer (C (a * b) * X * X ^ k) X N := by
    congr 1
    rw [map_mul]
    ring
  calc jet R N (qBinomialSum (C a * X ^ k) (C b) *
        (qPochhammer (C (a * b) * X) X k * formalQPochhammerTail b))
      = jet R N (qPochhammer (C (a * b) * X) X k) *
          jet R N (qBinomialSum (C a * X ^ k) (C b) * qPochhammer (C b * X) X N) := by
        simp only [map_mul (jet R N), htail]
        ring
    _ = jet R N (qPochhammer (C (a * b) * X) X k * qPochhammer (C (a * b) * X * X ^ k) X N) := by
        rw [qBinomialSum_mul_qPochhammer, hfactor]
        simp only [map_mul (jet R N), hone, mul_one]
    _ = jet R N (formalQPochhammerTail (a * b)) := by
        rw [htail', qPochhammer_add]

/-- **The formal q-binomial theorem with base `X`**: for `a b : R` and `k : ℕ`,
`∑_{n ≥ 0} (a X ^ k; X)_n (b X) ^ n / (X; X)_n = (a b X ^ (k + 1); X)_∞ / (b X; X)_∞` in the
coefficientwise topology, for every topology on `R`. Here `(a b X ^ (k + 1); X)_∞` is the positive
tail `∏_{j ≥ 1} (1 - a b X ^ j)` divided by its first `k` factors `(a b X; X)_k`, and the
denominator `(a b X; X)_k (b X; X)_∞` has constant coefficient `1`. -/
theorem hasSum_qPochhammer_mul_pow_mul_invOfUnit_qPochhammer [TopologicalSpace R] (a b : R)
    (k : ℕ) :
    HasSum (fun n ↦ qPochhammer (C a * X ^ k) X n * (C b * X) ^ n *
        (qPochhammer X X n).invOfUnit 1)
      (formalQPochhammerTail (a * b) *
        (qPochhammer (C (a * b) * X) X k * formalQPochhammerTail b).invOfUnit 1) := by
  have hS : qBinomialSum (C a * X ^ k) (C b) =
      formalQPochhammerTail (a * b) *
        (qPochhammer (C (a * b) * X) X k * formalQPochhammerTail b).invOfUnit 1 := by
    rw [← qBinomialSum_mul_qPochhammer_mul_formalQPochhammerTail a b k, mul_assoc,
      mul_invOfUnit _ _ (by simp [qPochhammer_def, map_prod]), mul_one]
  rw [← hS, hasSum_iff_hasSum_coeff]
  intro d
  rw [qBinomialSum, coeff_mk]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦
    coeff_qBinomialTerm_of_lt _ _ (by simpa using hn)

end TauCeti

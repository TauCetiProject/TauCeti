/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
import TauCeti.Algebra.LinearRecurrence.IntExtension
import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse.Involution
import TauCeti.RingTheory.AdjoinRoot.Nilpotent
import TauCeti.RingTheory.PowerSeries.Rational.LowestTerms
import TauCeti.RingTheory.PowerSeries.Rational.MinimalRecurrence

/-!
# Quasipolynomials and the denominator of the generating function

Let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q` coprime polynomials, over an integral domain that
contains `ℚ`. The values `f(n)`, for all `n ≥ 0`, are those of a quasipolynomial of quasiperiod
`N ≠ 0` whose constituents have degree at most `d` if and only if `deg P < deg Q` and `Q` divides
`(1 - X ^ N) ^ (d + 1)`. It follows that the quasiperiods of a quasipolynomial can be read off from
the denominator `Q` of its generating function in lowest terms: `N` is a quasiperiod if and only if
`Q` divides `(1 - X ^ N) ^ (deg Q)`.

The polynomial `Q` need not split. For example `1 / (1 + X ^ 2)` over `ℚ` has no pole in `ℚ`; its
coefficients `1, 0, -1, 0, …` have the least quasiperiod `4`, as `1 + X ^ 2` divides `1 - X ^ 4`
but no power of `1 - X ^ 2`. The fraction must be in lowest terms: `(1 + X) / (1 - X ^ 2)` has the
constant coefficients `1`, of quasiperiod `1`, and `1 - X ^ 2` divides no power of `1 - X`.

The proof uses recurrences: the condition on `f` says that `(E ^ N - 1) ^ (d + 1)` annihilates `f`,
where `E` is the shift of sequences, and the polynomials in `E` that annihilate `f` are the
multiples of an explicit one, by `IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff`.

## Main results

* `TauCeti.exists_quasipolynomial_iff_dvd`: the criterion `deg P < deg Q` and
  `Q ∣ (1 - X ^ N) ^ (d + 1)`.
* `TauCeti.leastQuasiperiod_dvd_iff`: the least quasiperiod divides `N` if and only if
  `Q ∣ (1 - X ^ N) ^ Q.natDegree`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Proposition 4.4.1.
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems*, AMS, 2018, Proposition 4.5.1 and
  the remark on reduced fractions after it.
-/

public section

open Polynomial

namespace TauCeti

/-- A sequence is the restriction to `ℕ` of a quasipolynomial of quasiperiod `N` with
constituents of degree at most `d` if and only if `(X ^ N - 1) ^ (d + 1)`, evaluated at the shift,
annihilates it. -/
private lemma exists_constituents_iff_aeval_funLeft_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : ℕ → R) (N d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      aeval (LinearMap.funLeft R R Nat.succ) ((X ^ N - 1 : R[X]) ^ (d + 1)) f = 0 := by
  constructor
  · rintro ⟨c, hc, hf⟩
    have h := (exists_quasipolynomial_iff_fwdDiff (fun n : ℤ ↦ (c n).eval (n : R)) N d).1
      ⟨c, hc, fun _ ↦ rfl⟩
    rw [← aeval_funLeft_add_one_X_pow_sub_one_pow (R := R)] at h
    simpa [← hf] using aeval_funLeft_succ_natCast_eq_zero h
  · intro h
    obtain rfl | hN := eq_or_ne N 0
    · exact ⟨fun a : ℤ ↦ C (f a.toNat), fun a ↦ by simp, fun n ↦ by
        rw [eval_C]; exact congrArg f (Int.toNat_natCast n).symm⟩
    obtain ⟨g, ⟨hg, hgf⟩, -⟩ :=
      existsUnique_int_extension
      (by simp [coeff_zero_eq_eval_zero, hN]) h
    rw [aeval_funLeft_add_one_X_pow_sub_one_pow] at hg
    obtain ⟨c, hc, hgc⟩ := (exists_quasipolynomial_iff_fwdDiff g N d).2 hg
    exact ⟨c, hc, fun n ↦ by simpa [hgf] using hgc n⟩

/-- **Quasipolynomials and the reduced denominator**: let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q`
coprime, over an integral domain that is a `ℚ`-algebra. Then `f` is, at every `n ≥ 0`, a
quasipolynomial of quasiperiod `N ≠ 0` with constituents of degree at most `d` if and only if
`deg P < deg Q` and `Q` divides `(1 - X ^ N) ^ (d + 1)`. -/
theorem exists_quasipolynomial_iff_dvd {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {N : ℕ}
    [NeZero N] {f : ℕ → R} {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk f * (Q : PowerSeries R) = P) (d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      P.degree < Q.degree ∧ Q ∣ (1 - X ^ N) ^ (d + 1) := by
  have hQ : Q.coeff 0 ≠ 0 := (hPQ.isUnit_coeff_zero_of_mul_coe_eq hf).ne_zero
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  have hrev : ((X ^ N - 1 : R[X]) ^ (d + 1)).reverse = (1 - X ^ N) ^ (d + 1) := by
    simpa using congrArg (· ^ (d + 1)) (reverse_X_pow_sub_C N (1 : R))
  rw [exists_constituents_iff_aeval_funLeft_succ f N, ← hrev,
    dvd_reverse_iff_of_coeff_zero_ne_zero hQ]
  by_cases hdeg : P.degree < Q.degree
  · have h := hPQ.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd hf (k := 0)
      (by simpa [degree_eq_natDegree hQ0] using hdeg) ((X ^ N - 1) ^ (d + 1))
    simpa [hdeg] using h
  · -- Now every polynomial that annihilates `f` is a multiple of `X`.
    refine iff_of_false (fun h ↦ ?_) fun h ↦ hdeg h.1
    have hP : P ≠ 0 := by
      rintro rfl
      simp [bot_lt_iff_ne_bot, hQ0] at hdeg
    have hle : Q.natDegree ≤ P.natDegree := natDegree_le_natDegree (not_lt.1 hdeg)
    have hX := (hPQ.aeval_funLeft_succ_tail_eq_zero_iff hP hf 0 ((X ^ N - 1) ^ (d + 1))).1
      (by simpa using h)
    have h0 := X_dvd_iff.1 ((dvd_pow_self X (by omega)).trans (dvd_of_mul_right_dvd hX))
    simp [coeff_zero_eq_eval_zero, NeZero.ne N] at h0

/-- **The least quasiperiod from the reduced denominator**: let `g` be a quasipolynomial on `ℤ`
over an integral domain that is a `ℚ`-algebra, and let `(∑ g(n) Xⁿ) * Q = P`, the sum over `n ≥ 0`,
with `P` and `Q` coprime. Then `N` is a multiple of the least quasiperiod of `g` if and only if `Q`
divides `(1 - X ^ N) ^ Q.natDegree`. -/
theorem leastQuasiperiod_dvd_iff {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {g : ℤ → R}
    (hg : IsQuasipolynomial g) {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk (fun n : ℕ ↦ g n) * (Q : PowerSeries R) = P) {N : ℕ} :
    leastQuasiperiod g ∣ N ↔ Q ∣ (1 - X ^ N) ^ Q.natDegree := by
  have : CharZero R := algebraRat.charZero R
  have hQ := hPQ.isUnit_coeff_zero_of_mul_coe_eq hf
  -- A quasiperiod `M ≠ 0` of `g` gives constituents of bounded degree.
  have key {M : ℕ} (hM : M ≠ 0) (h : g ∈ quasipolynomials R M) :
      P.degree < Q.degree ∧ ∃ d, Q ∣ (1 - X ^ M) ^ (d + 1) := by
    have : NeZero M := ⟨hM⟩
    obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 h
    have h := (exists_quasipolynomial_iff_dvd hPQ hf _).1 ⟨c, fun a ↦
      Finset.le_sup (f := fun a ↦ (c a).natDegree) (Finset.mem_univ a), fun n ↦ by simp [hc]⟩
    exact ⟨h.1, _, h.2⟩
  obtain rfl | hN := eq_or_ne N 0
  · obtain h | h := eq_or_ne Q.natDegree 0
    · refine iff_of_true (dvd_zero _) ?_
      rw [h, pow_zero, eq_C_of_natDegree_eq_zero h]
      exact (isUnit_C.2 hQ).dvd
    · simp [h]
  have : NeZero N := ⟨hN⟩
  rw [← mem_quasipolynomials_iff_leastQuasiperiod_dvd]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, d, hd⟩ := key hN h
    refine dvd_pow_natDegree_of_dvd_pow ?_ hd
    rw [← neg_sub, neg_pow, ((isUnit_one.neg).pow _).dvd_mul_left] at hd
    exact (((monic_X_pow_sub_C 1 hN).pow _).isUnit_leadingCoeff_of_dvd (by simpa using hd))
  · obtain ⟨M, hM, hgM⟩ := isQuasipolynomial_iff.1 hg
    obtain ⟨c, -, hc⟩ := (exists_quasipolynomial_iff_dvd hPQ hf Q.natDegree).2
      ⟨(key hM hgM).1, h.trans (pow_dvd_pow _ (Nat.le_succ _))⟩
    have hq : (fun n : ℤ ↦ (c n).eval (n : R)) ∈ quasipolynomials R N :=
      mem_quasipolynomials_iff.2 ⟨c, fun _ ↦ rfl⟩
    rwa [hg.eq_of_eventually_eq (isQuasipolynomial_iff.2 ⟨N, hN, hq⟩)
      (.of_forall fun n ↦ by simpa using hc n)]

end TauCeti

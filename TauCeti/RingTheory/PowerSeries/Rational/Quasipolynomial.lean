/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Quasipolynomial.ForwardDiff
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse.Involution
import TauCeti.RingTheory.AdjoinRoot.Nilpotent
import TauCeti.RingTheory.PowerSeries.Rational.LowestTerms
import TauCeti.RingTheory.PowerSeries.Rational.MinimalRecurrence

/-!
# Quasipolynomials and the denominator of the generating function

Let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q` coprime polynomials, over an integral domain that
has `N` and `d!` invertible. The values `f(n)`, for all `n ≥ 0`, are those of a quasipolynomial
of quasiperiod `N ≠ 0` with constituents of degree at most `d` iff `deg P < deg Q` and `Q` divides
`(1 - X ^ N) ^ (d + 1)`. It follows that the quasiperiods of a quasipolynomial can be read off from
the denominator `Q` of its generating function in lowest terms over any characteristic-zero
domain: `N` is a quasiperiod if and only if `Q` divides `(1 - X ^ N) ^ (deg Q)`.

The polynomial `Q` need not split. For example `1 / (1 + X ^ 2)` over `ℚ` has no pole in `ℚ`; its
coefficients `1, 0, -1, 0, …` have the least quasiperiod `4`, as `1 + X ^ 2` divides `1 - X ^ 4`
but no power of `1 - X ^ 2`. The fraction must be in lowest terms: `(1 + X) / (1 - X ^ 2)` has the
constant coefficients `1`, of quasiperiod `1`, and `1 - X ^ 2` divides no power of `1 - X`.

The proof uses recurrences: by `TauCeti.exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit`, the
condition on `f` says that `(E ^ N - 1) ^ (d + 1)` annihilates `f`, where `E` is the shift. For
`P ≠ 0`, `IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff` describes all annihilators. For
`deg P < deg Q`, including `P = 0`, they are the multiples of `Q.reverse` by
`IsCoprime.aeval_funLeft_succ_tail_eq_zero_iff_reverse_dvd`. For unreduced fractions see
`TauCeti.RingTheory.PowerSeries.Quasipolynomial`.

## Main results

* `IsCoprime.fwdDiff_iter_eq_zero_iff_dvd`: the recurrence criterion over a domain.
* `IsCoprime.exists_quasipolynomial_iff_dvd_of_isUnit`: the criterion when `N` and `d!` are units.
* `IsCoprime.exists_quasipolynomial_iff_dvd`: the criterion `deg P < deg Q` and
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

open scoped fwdDiff

namespace TauCeti

/-- For a reduced fraction over a domain and a nonzero step, the forward difference of order
`d + 1` vanishes exactly when the fraction is proper and its denominator divides
`(1 - X ^ N) ^ (d + 1)`. -/
theorem _root_.IsCoprime.fwdDiff_iter_eq_zero_iff_dvd {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} [NeZero N] {f : ℕ → R} {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk f * (Q : PowerSeries R) = P) (d : ℕ) :
    Δ_[N]^[d + 1] f = 0 ↔ P.degree < Q.degree ∧ Q ∣ (1 - X ^ N) ^ (d + 1) := by
  have hQ : Q.coeff 0 ≠ 0 := (hPQ.isUnit_coeff_zero_of_mul_coe_eq hf).ne_zero
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  have hrev : ((X ^ N - 1 : R[X]) ^ (d + 1)).reverse = (1 - X ^ N) ^ (d + 1) := by
    simpa using congrArg (· ^ (d + 1)) (reverse_X_pow_sub_C N (1 : R))
  rw [← aeval_funLeft_succ_X_pow_sub_one_pow (R := R), ← hrev,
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

/-- The reduced-denominator criterion for quasipolynomials over a domain in which the step
`N` and the factorial `d!` are units. -/
theorem _root_.IsCoprime.exists_quasipolynomial_iff_dvd_of_isUnit {R : Type*} [CommRing R]
    [IsDomain R] {N : ℕ} {f : ℕ → R} {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk f * (Q : PowerSeries R) = P) (d : ℕ)
    (hN : IsUnit (N : R)) (hd : IsUnit (d.factorial : R)) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      P.degree < Q.degree ∧ Q ∣ (1 - X ^ N) ^ (d + 1) := by
  have : NeZero N := ⟨fun h ↦ hN.ne_zero (by simp [h])⟩
  rw [exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit f d hN hd,
    hPQ.fwdDiff_iter_eq_zero_iff_dvd hf d]

/-- **Quasipolynomials and the reduced denominator**: let `(∑ f(n) Xⁿ) * Q = P` with `P` and `Q`
coprime, over an integral domain that is a `ℚ`-algebra. Then `f` is, at every `n ≥ 0`, a
quasipolynomial of quasiperiod `N ≠ 0` with constituents of degree at most `d` if and only if
`deg P < deg Q` and `Q` divides `(1 - X ^ N) ^ (d + 1)`. -/
theorem _root_.IsCoprime.exists_quasipolynomial_iff_dvd {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] {N : ℕ} [NeZero N] {f : ℕ → R} {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk f * (Q : PowerSeries R) = P) (d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      P.degree < Q.degree ∧ Q ∣ (1 - X ^ N) ^ (d + 1) := by
  exact hPQ.exists_quasipolynomial_iff_dvd_of_isUnit hf d
    (isUnit_natCast_of_ne_zero ℚ (NeZero.ne N)) (IsUnit.natCast_factorial_of_algebra ℚ d)

/-- **The least quasiperiod from the reduced denominator**: let `g` be a quasipolynomial on `ℤ`
over a domain of characteristic zero, and let `(∑ g(n) Xⁿ) * Q = P`, the sum over `n ≥ 0`,
with `P` and `Q` coprime. Then `N` is a multiple of the least quasiperiod of `g` if and only if `Q`
divides `(1 - X ^ N) ^ Q.natDegree`. -/
theorem leastQuasiperiod_dvd_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {g : ℤ → R}
    (hg : IsQuasipolynomial g) {P Q : R[X]} (hPQ : IsCoprime P Q)
    (hf : PowerSeries.mk (fun n : ℕ ↦ g n) * (Q : PowerSeries R) = P) {N : ℕ} :
    leastQuasiperiod g ∣ N ↔ Q ∣ (1 - X ^ N) ^ Q.natDegree := by
  have hQ := hPQ.isUnit_coeff_zero_of_mul_coe_eq hf
  -- A quasiperiod `M ≠ 0` of `g` gives constituents of bounded degree.
  have key {M : ℕ} (hM : M ≠ 0) (h : g ∈ quasipolynomials R M) :
      P.degree < Q.degree ∧ ∃ d, Q ∣ (1 - X ^ M) ^ (d + 1) := by
    have : NeZero M := ⟨hM⟩
    obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 h
    let d := Finset.univ.sup fun a ↦ (c a).natDegree
    have hz := fwdDiff_iter_eval_constituent_eq_zero (c := c) (m := d + 1) fun a ↦
      Nat.lt_succ_iff.2 (Finset.le_sup (f := fun a ↦ (c a).natDegree) (Finset.mem_univ a))
    have h := (hPQ.fwdDiff_iter_eq_zero_iff_dvd (N := M) hf d).1 (by
      funext n
      simpa [hc, hz] using
        fwdDiff_iter_comp_natCast (fun n : ℤ ↦ (c n).eval (n : R)) M (d + 1) n)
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
    have hz := (hPQ.fwdDiff_iter_eq_zero_iff_dvd (N := N) hf Q.natDegree).2
      ⟨(key hM hgM).1, h.trans (pow_dvd_pow _ (Nat.le_succ _))⟩
    -- Interpolate over the fraction field, then descend periodicity of the given constituents.
    let φ := algebraMap R (FractionRing R)
    obtain ⟨c, -, hc⟩ := (exists_quasipolynomial_natCast_iff_fwdDiff
      (fun n : ℕ ↦ φ (g n)) N Q.natDegree).2 (by
        funext n
        simpa [fwdDiff_iter_eq_sum_shift] using congrArg φ (congrFun hz n))
    have : NeZero M := ⟨hM⟩
    obtain ⟨b, hb⟩ := mem_quasipolynomials_iff.1 hgM
    have he := quasipolynomials.constituent_apply_eq_of_eventually
      (c := fun a ↦ (b a).map φ) (d := c) (.of_forall fun n ↦ by
        simpa [eval_natCast_map, hb] using hc n)
    refine mem_quasipolynomials_iff_exists_periodic.2 ⟨fun n ↦ b n, fun n ↦ ?_, hb⟩
    apply Polynomial.map_injective φ (IsFractionRing.injective R (FractionRing R))
    rw [he, he]
    simp

end TauCeti

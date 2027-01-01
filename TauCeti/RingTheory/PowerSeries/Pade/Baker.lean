/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Pade.LowestTerms
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.RingTheory.PowerSeries.MomentSeries

/-!
# The Baker approximant

The Baker approximant `[m/n] = A/B` of a power series `f` is normalized by `B(0) = 1` and has
`A - f B = O(z^{m+n+1})` (`PowerSeries.IsBakerPade`). Unlike the Padé approximant `r_{mn}` it need
not exist. It exists exactly when `r_{mn} = p̂ / q̂` in lowest terms satisfies the full order
condition `X^{m+n+1} ∣ p̂ - f q̂`, and then it is `r_{mn}`; and it exists whenever the Hankel
determinant `C(m/n) = det (c_{m-n+i+j+1})` is nonzero (Baker and Graves-Morris, Theorem 1.4.3 and
(4.8)).

A Baker pair `(A, B)` is a Padé pair, so it is `(c p̂, c q̂)` for a polynomial `c`; then
`c(0) q̂(0) = B(0) = 1` makes `c` a unit of the power series ring, and the order condition passes
to `p̂ - f q̂`. Conversely `q̂(0) ≠ 0`, so `(p̂, q̂) / q̂(0)` is a Baker pair once `(p̂, q̂)` is a
Padé pair. For the Hankel criterion: the coefficients `m + 1, …, m + n` of `f q` vanish for a Padé
denominator `q`; if `q(0) = 0`, they are the Hankel matrix applied to `(q_n, …, q_1)`, which a
nonzero determinant forces to vanish, so `q = 0`, which is impossible. So every Padé denominator
has `q(0) ≠ 0`, and normalizing a Padé pair gives a Baker pair.

## Main results

* `PowerSeries.IsPadePair.isBakerPade_C_mul`: a Padé pair with `q(0) ≠ 0`, divided by `q(0)`, is
  a Baker pair.
* `PowerSeries.IsPadePair.eval_zero_ne_zero_of_det_ne_zero`: if `C(m/n) ≠ 0`, every Padé
  denominator is nonzero at `0`.
* `PowerSeries.IsPadePair.mul_num_eq_trunc`: for `deg Q ≤ n`, the product `Q p` is the truncation of
  `Q f q` below degree `m + n + 1`.
* `PowerSeries.exists_isBakerPade_iff_X_pow_dvd`: the Baker approximant exists iff
  `X^{m+n+1} ∣ p̂ - f q̂`.
* `PowerSeries.exists_isBakerPade_of_det_ne_zero`: it exists if `C(m/n) ≠ 0`.
* `PowerSeries.exists_isBakerPade_iff`: the three statements together with
  `IsBakerPade.pade_eq`.

## References

* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., CUP, 1996, §1.4, Theorem 1.4.3,
  p. 28, and (4.8), p. 22.
-/

public section

open Matrix Polynomial RatFunc

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R] {f : PowerSeries R} {m n : ℕ} {p q : R[X]}

/-- **A nonzero Hankel determinant makes every Padé denominator regular at `0`**: if
`det C(m/n) ≠ 0`, then `q(0) ≠ 0` for every Padé pair `(p, q)` of type `(m, n)`. -/
theorem IsPadePair.eval_zero_ne_zero_of_det_ne_zero [NoZeroDivisors R] (h : IsPadePair f m n p q)
    (hdet : (padeHankel f m n).det ≠ 0) : q.eval 0 ≠ 0 := by
  intro hq0
  rw [← coeff_zero_eq_eval_zero] at hq0
  obtain ⟨hq, -, -, hcoeff⟩ := isPadePair_iff_eq_trunc.1 h
  -- The reversed coefficients `(q_n, …, q_1)` are in the kernel of the Hankel matrix.
  have hv : padeHankel f m n *ᵥ (fun j : Fin n ↦ q.coeff (n - j)) = 0 := by
    funext i
    have hi := hcoeff (m + 1 + (i : ℕ)) (by omega) (by omega)
    rw [coeff_mul_coe_eq_sum_coeffZ f hq, Finset.sum_range_succ', hq0, mul_zero, add_zero,
      ← Finset.sum_range_reflect] at hi
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hi, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hindex : n - 1 - (j : ℕ) + 1 = n - j := by omega
    rw [padeHankel_apply, hindex]
    congr 2
    push_cast [Nat.cast_sub j.isLt.le]
    ring
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  refine h.den_ne_zero ?_
  refine (Polynomial.ext_iff_natDegree_le hq (by simp)).2 fun l hl ↦ ?_
  rw [Polynomial.coeff_zero]
  rcases eq_or_ne l 0 with rfl | hl0
  · exact hq0
  · have hindex : n - (n - l) = l := Nat.sub_sub_self hl
    simpa [hindex] using congrFun h0 ⟨n - l, by omega⟩

/-- Let `(p, q)` be a Padé pair of type `(m, n)` for `f`, and let `Q` be a polynomial of degree at
most `n`. Then `Q p` is the truncation of the power series `Q f q` below degree `m + n + 1`. -/
theorem IsPadePair.mul_num_eq_trunc {Q : R[X]} (h : IsPadePair f m n p q) (hQ : Q.natDegree ≤ n) :
    Q * p = trunc (m + n + 1) ((Q : PowerSeries R) * f * (q : PowerSeries R)) := by
  have hd := h.X_pow_dvd.mul_left (Q : PowerSeries R)
  rw [mul_sub, ← mul_assoc, ← Polynomial.coe_mul] at hd
  ext i
  rw [coeff_trunc]
  split_ifs with hi
  · rw [← sub_eq_zero, ← Polynomial.coeff_coe, ← map_sub]
    exact X_pow_dvd_iff.1 hd i hi
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := h.natDegree_num_le
    omega

open TauCeti in
/-- If the coefficients of `f` at indices `1, …, m + n` are weighted sums of powers of at most
`min m n` nodes, then `f` has a Baker approximant of type `[m/n]`. The constant term is
arbitrary, so zero nodes may be omitted. -/
theorem exists_isBakerPade_of_coeff_eq_sum_mul_pow {ι : Type*} [Fintype ι] (β c : ι → R)
    (hf : ∀ j : ℕ, 0 < j → j ≤ m + n → coeff j f = ∑ i, c i * β i ^ j)
    (hm : Fintype.card ι ≤ m) (hn : Fintype.card ι ≤ n) :
    ∃ A B : R[X], IsBakerPade f m n A B := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨0, 0, isBakerPade_iff.mpr ⟨by simp, by simp, Subsingleton.elim _ _, by simp⟩⟩
  have hdeg : (momentDenominator β).natDegree ≤ Fintype.card ι := by
    rw [momentDenominator_def]
    refine (natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le (β i)).trans (by simp)
  have hp : IsPadePair f m n (trunc (m + 1) (f * (momentDenominator β : PowerSeries R)))
      (momentDenominator β) := by
    refine isPadePair_iff_eq_trunc.2
      ⟨hdeg.trans hn, momentDenominator_ne_zero β, rfl, fun k hk hkn ↦ ?_⟩
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe]
    refine Eq.trans ?_ (sum_coeff_momentDenominator_mul_sum_mul_pow_eq_zero β c (hm.trans hk.le))
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    -- The denominator coefficient vanishes before the constant term can contribute.
    by_cases hj : j < k
    · rw [hf _ (by omega) (by omega)]
    · simp [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (hm.trans_lt hk) |>.trans_le
        (le_of_not_gt hj))]
  obtain ⟨ha, hb, -, hdvd⟩ := isPadePair_iff.mp hp
  exact ⟨_, _, isBakerPade_iff.mpr ⟨ha, hb, by simp, hdvd⟩⟩

end CommRing

section Field

variable {K : Type*} [Field K] {f : PowerSeries K} {m n : ℕ} {p q A B : K[X]}

/-- A Padé pair `(p, q)` with `q(0) ≠ 0`, divided by `q(0)`, is a Baker pair. -/
theorem IsPadePair.isBakerPade_C_mul (h : IsPadePair f m n p q) (hq : q.eval 0 ≠ 0) :
    IsBakerPade f m n (Polynomial.C (q.eval 0)⁻¹ * p) (Polynomial.C (q.eval 0)⁻¹ * q) := by
  refine isBakerPade_iff.2 ⟨natDegree_C_mul_le _ _ |>.trans h.natDegree_num_le,
    natDegree_C_mul_le _ _ |>.trans h.natDegree_den_le, by simp [inv_mul_cancel₀ hq], ?_⟩
  rw [coe_mul_sub_mul_coe_mul]
  exact h.X_pow_dvd.mul_left _

/-- **The Baker approximant exists iff the order is full**: there is a Baker pair of type
`(m, n)` exactly when `r_{mn} = p̂ / q̂` in lowest terms satisfies `X^{m+n+1} ∣ p̂ - f q̂`. -/
theorem exists_isBakerPade_iff_X_pow_dvd :
    (∃ A B : K[X], IsBakerPade f m n A B) ↔
      PowerSeries.X ^ (m + n + 1) ∣
        ((pade f m n).num : PowerSeries K) - f * ((pade f m n).denom : PowerSeries K) := by
  constructor
  · rintro ⟨A, B, h⟩
    -- `B = c q̂` with `c(0) q̂(0) = 1`, so `c` is a unit of the power series ring.
    obtain ⟨c, -, hA, hB⟩ := h.isPadePair.exists_eq_mul_num_pade
    have hc : IsUnit (c : PowerSeries K) := by
      have h1 := h.eval_zero
      rw [hB, Polynomial.eval_mul] at h1
      simpa [isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]
        using left_ne_zero_of_mul_eq_one h1
    have hdvd := h.X_pow_dvd
    rw [hA, hB, coe_mul_sub_mul_coe_mul] at hdvd
    exact hc.dvd_mul_left.1 hdvd
  · intro h
    exact ⟨_, _, IsPadePair.isBakerPade_C_mul (isPadePair_iff.2 ⟨natDegree_num_pade_le f m n,
      natDegree_denom_pade_le f m n, denom_ne_zero _, h⟩) (eval_zero_denom_pade_ne_zero f m n)⟩

/-- **The Hankel criterion** (Baker and Graves-Morris, (4.8)): if the Hankel determinant
`C(m/n)` is nonzero, the Baker approximant `[m/n]` exists. -/
theorem exists_isBakerPade_of_det_ne_zero (hdet : (padeHankel f m n).det ≠ 0) :
    ∃ A B : K[X], IsBakerPade f m n A B := by
  obtain ⟨p, q, h⟩ := exists_isPadePair f m n
  exact ⟨_, _, h.isBakerPade_C_mul (h.eval_zero_ne_zero_of_det_ne_zero hdet)⟩

/-- **The Baker approximant** (Baker and Graves-Morris, Theorem 1.4.3): `[m/n]` exists iff
`r_{mn} = p̂ / q̂` in lowest terms satisfies `X^{m+n+1} ∣ p̂ - f q̂`; every Baker approximant is
`r_{mn}`; and it exists whenever the Hankel determinant `C(m/n)` is nonzero. -/
theorem exists_isBakerPade_iff (f : PowerSeries K) (m n : ℕ) :
    ((∃ A B : K[X], IsBakerPade f m n A B) ↔
      PowerSeries.X ^ (m + n + 1) ∣
        ((pade f m n).num : PowerSeries K) - f * ((pade f m n).denom : PowerSeries K)) ∧
    (∀ A B : K[X], IsBakerPade f m n A B →
      algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B = pade f m n) ∧
    ((padeHankel f m n).det ≠ 0 → ∃ A B : K[X], IsBakerPade f m n A B) :=
  ⟨exists_isBakerPade_iff_X_pow_dvd, fun _ _ h ↦ h.pade_eq.symm,
    exists_isBakerPade_of_det_ne_zero⟩

end Field

end PowerSeries

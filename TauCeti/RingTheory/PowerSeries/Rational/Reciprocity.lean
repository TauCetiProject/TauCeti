/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.PowerSeries.Rational.RatFunc
public import TauCeti.RingTheory.PowerSeries.Reciprocity
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.FirstNonzero
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.PolynomialSequence

/-!
# Popoviciu's reciprocity as an identity of rational functions

Let `K` be a field, let `Q ≠ 0` be a polynomial over `K` of degree at most `d`, and let `f : ℤ → K`
satisfy the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`. Then the series
`F = ∑_{n ≥ 0} f(n) Xⁿ` and `G = ∑_{n ≥ 1} f(-n) Xⁿ` are both rational, and
`G(X) = -F(1 / X)` as rational functions. A power series has no value at `1 / X`, so the right side
is formed from the rational function `PowerSeries.IsRational.ratFunc` with Laurent expansion `F`.

If moreover `d` is the degree of `Q` and `Q(0) ≠ 0`, the reciprocity turns a functional equation of
the fraction `F = P / Q` into a symmetry of `f`: with `r` the least exponent of `P` and
`s = d - deg P`, one has `F(X) = c X ^ (r - s) F(1 / X)` if and only if `f(n) = -c f(r - s - n)` for
every integer `n`. For `P = 0`, the exponent `r` and the degree of `P` are taken to be `0`. For
example, `F = 1 / (1 - X) ^ 3` satisfies `F(X) = -X ^ (-3) F(1 / X)`, and its
coefficients `f(n) = (n + 2)(n + 1) / 2` satisfy `f(n) = f(-3 - n)`.

## Main results

* `TauCeti.isRational_negSeries`: the series `G` is rational. For `F` this is
  `PowerSeries.isRational_mk_natCast_of_sum_coeff_mul_eq_zero`.
  `TauCeti.isRational_negSeries_of_fwdDiff_iter_eq_zero` is the case of a vanishing iterated forward
  difference, over every commutative ring.
* `TauCeti.ratFunc_negSeries`: Popoviciu's reciprocity, `G(X) = -F(1 / X)`.
* `TauCeti.div_eq_C_mul_X_zpow_mul_branchPointAut_iff`: the functional equation
  `F(X) = c X ^ (r - s) F(1 / X)` is equivalent to the symmetry `f(n) = -c f(r - s - n)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Proposition 4.2.3 and Corollary 4.2.4 (iii).
* M. Beck and R. Sanyal, *Combinatorial Reciprocity Theorems*, American Mathematical Society, 2018,
  Theorem 4.1.6, p. 111.
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `TauCeti.ratFunc_negSeries`, with
  `TauCeti.isRational_negSeries`, and its proof are adapted from
  `exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX` in
  `EnumerativeCombinatorics/RationalSeries/Reciprocity.lean`, and
  `TauCeti.div_eq_C_mul_X_zpow_mul_branchPointAut_iff` and the plan of its proof from
  `algebraMap_div_eq_mul_zpow_mul_ratFuncInvX_iff` in
  `EnumerativeCombinatorics/RationalSeries/RecurrenceSymmetry.lean`, there for `c = 1` and `c = -1`
  and `Q(0) = 1`.
-/

public section

open Equiv Finset PowerSeries
open scoped Polynomial fwdDiff

namespace TauCeti

/-- If the iterated forward difference of order `k` with step `N ≠ 0` of a function `f` on `ℤ`
vanishes, then `∑_{n ≥ 1} f(-n) Xⁿ` is a rational power series. This holds over every commutative
ring. -/
theorem isRational_negSeries_of_fwdDiff_iter_eq_zero {R : Type*} [CommRing R] {f : ℤ → R} {N k : ℕ}
    (hN : N ≠ 0) (hf : Δ_[(N : ℤ)]^[k] f = 0) : IsRational (negSeries f) := by
  obtain ⟨P, -, hP⟩ := (exists_one_sub_X_pow_pow_mul_mk_eq_iff (fun n : ℕ ↦ f n) N k).2
    fun n ↦ by rw [fwdDiff_iter_comp_natCast, hf, Pi.zero_apply]
  refine isRational_def.2 ⟨(-1) ^ (k + 1) * P.reflect (N * k), (1 - Polynomial.X ^ N) ^ k,
    by simp [Polynomial.coeff_zero_eq_eval_zero, hN], ?_⟩
  rw [Polynomial.coe_one_sub_X_pow_pow, mul_comm, one_sub_X_pow_pow_mul_negSeries hf hP]
  simp

variable {K : Type*} [Field K] {Q : K[X]} {d : ℕ} {f : ℤ → K}

/-- If `f : ℤ → K` satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`,
for a polynomial `Q ≠ 0` of degree at most `d`, then `∑_{n ≥ 1} f(-n) Xⁿ` is a rational series. -/
theorem isRational_negSeries (hQ : Q.natDegree ≤ d) (hQ0 : Q ≠ 0)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    IsRational (negSeries f) := by
  obtain ⟨P, -, -, hG⟩ := exists_coe_mul_mk_eq_and_coe_reflect_mul_negSeries_eq hQ hf
  exact isRational_iff_exists_ne_zero.2 ⟨-P.reflect d, _, Polynomial.reflect_eq_zero_iff.not.2 hQ0,
    by rw [mul_comm, hG, Polynomial.coe_neg]⟩

/-- **Popoviciu's reciprocity**. Let `Q ≠ 0` be a polynomial of degree at most `d` over a field and
let `f` be a function on `ℤ` with `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` for every integer `n`. If `F` is
the rational function with expansion `∑_{n ≥ 0} f(n) Xⁿ` at `0`, then `-F(1 / X)` is the rational
function with expansion `∑_{n ≥ 1} f(-n) Xⁿ` at `0`. The substitution `X ↦ 1 / X` is the
automorphism `TauCeti.RatFunc.branchPointAut` of `K(X)` for the exchange of `0` and `∞`. -/
theorem ratFunc_negSeries (hQ : Q.natDegree ≤ d) (hQ0 : Q ≠ 0)
    (hf : ∀ n : ℤ, ∑ i ∈ range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    (isRational_negSeries hQ hQ0 hf).ratFunc =
      -RatFunc.branchPointAut K (swap 0 2)
        (isRational_mk_natCast_of_sum_coeff_mul_eq_zero hQ hQ0 fun n ↦ hf n).ratFunc := by
  obtain ⟨P, hP, hF, hG⟩ := exists_coe_mul_mk_eq_and_coe_reflect_mul_negSeries_eq hQ hf
  rw [mul_comm] at hF hG
  rw [← Polynomial.coe_neg] at hG
  rw [(IsRational.ratFunc_eq_div_iff _ hQ0).2 hF,
    (IsRational.ratFunc_eq_div_iff _ (Polynomial.reflect_eq_zero_iff.not.2 hQ0)).2 hG,
    RatFunc.branchPointAut_swap_zero_two_algebraMap_div_algebraMap
      (Polynomial.natDegree_le_of_degree_le hP.le) hQ, map_neg, neg_div]

/-- **Symmetry of a proper fraction**. Let `f` satisfy the recurrence
`∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every integer `n`, where `d = deg Q` and `Q(0) ≠ 0`, and let
`Q * ∑_{n ≥ 0} f(n) Xⁿ = P`. Let `F = P / Q`, let `r` be the least exponent of `P` and let
`s = deg Q - deg P`, where `r` and `deg P` are `Polynomial.natTrailingDegree` and
`Polynomial.natDegree`, which are `0` for `P = 0`. Then `F(X) = c X ^ (r - s) F(1 / X)` if and only
if `f(n) = -c f(r - s - n)` for every integer `n`. The substitution `X ↦ 1 / X` is the automorphism
`TauCeti.RatFunc.branchPointAut` of `K(X)` for the exchange of `0` and `∞`. -/
theorem div_eq_C_mul_X_zpow_mul_branchPointAut_iff {P : K[X]}
    (hf : ∀ n : ℤ, ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * f (n + Q.natDegree - i) = 0)
    (h : (Q : K⟦X⟧) * PowerSeries.mk (fun n : ℕ ↦ f n) = P) (hQ₀ : Q.coeff 0 ≠ 0) (c : K) :
    algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q =
        RatFunc.C c * RatFunc.X ^ (P.natTrailingDegree - (Q.natDegree - P.natDegree) : ℤ) *
          RatFunc.branchPointAut K (swap 0 2)
            (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) ↔
      ∀ n : ℤ, f n = -c * f (P.natTrailingDegree - (Q.natDegree - P.natDegree) - n) := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQ₀
  have hreg : Q.coeff 0 ∈ nonZeroDivisorsLeft K :=
    noZeroDivisors_iff_forall_mem_nonZeroDivisorsLeft.1 inferInstance _ hQ₀
  have hreg' : Q.leadingCoeff ∈ nonZeroDivisorsLeft K :=
    noZeroDivisors_iff_forall_mem_nonZeroDivisorsLeft.1 inferInstance _
      (Polynomial.leadingCoeff_ne_zero.2 hQ)
  have hF := isRational_mk_natCast_of_sum_coeff_mul_eq_zero le_rfl hQ fun n ↦ hf n
  have hG := isRational_negSeries le_rfl hQ hf
  have hι : RatFunc.branchPointAut K (swap 0 2) hF.ratFunc = -hG.ratFunc := by
    rw [ratFunc_negSeries le_rfl hQ hf, neg_neg]
  rw [← (IsRational.ratFunc_eq_div_iff hF hQ).2 (by rw [mul_comm, h])]
  obtain rfl | hP := eq_or_ne P 0
  · obtain rfl := (eq_zero_iff_of_coe_mul_mk_eq hf h hreg hreg').2 rfl
    have h0 : hF.ratFunc = 0 := (IsRational.ratFunc_eq_zero_iff hF).2 (by ext; simp)
    simp [h0]
  have hr := isLeast_coeff_ne_zero_natTrailingDegree h (by simpa using hreg) hP
  have hs := isLeast_apply_neg_ne_zero_natDegree_sub hf h hreg' hP
  have hzero := apply_eq_zero_of_natDegree_sub_lt_of_lt_natTrailingDegree hf h hreg hreg'
  have hcast : (Q.natDegree - P.natDegree : ℤ) = (Q.natDegree - P.natDegree : ℕ) := by
    have := hs.1.1
    omega
  rw [← neg_sub, hcast] at hzero
  rw [hcast]
  generalize P.natTrailingDegree = r at *
  generalize Q.natDegree - P.natDegree = s at *
  have key : hF.ratFunc = RatFunc.C c * RatFunc.X ^ (r - s : ℤ) *
        RatFunc.branchPointAut K (swap 0 2) hF.ratFunc ↔
      ∀ n : ℤ, -s < n → f n = -c * f (r - s - n) := by
    have := X_pow_mul_mk_eq_X_pow_mul_negSeries_iff (f := f) (g := -c • f) (r := r) hs.1.1
      (fun n h₁ h₂ ↦ hzero n h₁ (by omega))
      (fun n h₁ h₂ ↦ by simp [hzero n (by have := hs.1.1; omega) h₂])
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this, negSeries_smul, mul_smul_comm, smul_eq_C_mul,
      ← IsRational.ratFunc_eq_C_mul_X_zpow_mul_iff hF hG, hι]
    simp
  refine ⟨fun hsymm n ↦ ?_, fun hsymm ↦ key.2 fun n _ ↦ hsymm n⟩
  by_cases hn : -s < n
  · exact key.1 hsymm n hn
  · have hF0 : hF.ratFunc ≠ 0 := fun h0 ↦ hr.1 <| by
      simpa using congrArg (coeff r) ((IsRational.ratFunc_eq_zero_iff hF).1 h0)
    have hc := RatFunc.mul_self_eq_one_of_eq_C_mul_X_zpow_mul_branchPointAut hF0 hsymm
    have := key.1 hsymm (r - s - n) (by have := hs.1.1; omega)
    rw [sub_sub_cancel] at this
    linear_combination c * this - f n * hc

end TauCeti

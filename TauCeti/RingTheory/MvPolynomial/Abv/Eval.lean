/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Data.Finsupp.Interval

/-!
# Absolute values of values of polynomials

Let `P` be a polynomial over a commutative ring `R` with partial degrees `degreeOf i P ≤ L i` and
coefficients of absolute value at most `B` under an absolute value `v` on `R`. Then `P(x)` is a sum
of at most `∏ i, (L i + 1)` terms, each at most `B ∏ i, max(v(x_i), 1) ^ L i`, so

* `v(P(x)) ≤ B ∏ i, (L i + 1) ∏ i, max(v(x_i), 1) ^ L i`;
* if `v` is nonarchimedean, the ultrametric inequality removes the count:
  `v(P(x)) ≤ B ∏ i, max(v(x_i), 1) ^ L i`.

For an integer polynomial `P ∈ ℤ[X_i : i ∈ ι]` with length `ℓ(P) = ∑_s |c_s|`, the sum of the
absolute values of its coefficients, the value at a point `x` of `R` satisfies:

* `v(P(x)) ≤ ℓ(P) ∏ i, max(v(x_i), 1) ^ L i`;
* if `v` is nonarchimedean, the integer coefficients have `v(c_s) ≤ 1`, so
  `v(P(x)) ≤ ∏ i, max(v(x_i), 1) ^ L i`.

These are the local estimates behind height bounds for values of polynomials.

## Main results

* `MvPolynomial.one_le_sum_abs_coeff`: a nonzero integer polynomial has length `ℓ(P) ≥ 1`.
* `AbsoluteValue.apply_prod_pow_le`: `v(∏ i, x_i ^ s_i) ≤ ∏ i, max(v(x_i), 1) ^ L i` for `s ≤ L`.
* `AbsoluteValue.apply_coeff_mul_prod_pow_le`: the same bound `v(c_s) ∏ i, max(v(x_i), 1) ^ L i`
  for a single term `c_s ∏ i, x_i ^ s_i` of `P(x)`.
* `AbsoluteValue.apply_eval_le`, `IsNonarchimedean.apply_eval_le`: the bounds for a polynomial
  over `R` with coefficients of absolute value at most `B`.
* `AbsoluteValue.apply_eval_le_card_support_mul`,
  `IsNonarchimedean.apply_eval_le_of_forall_mem_support`: the bounds from a bound `M` on every
  term `v(c_s) ∏ i, v(x_i) ^ s_i`, which may depend on the exponent `s`.
* `AbsoluteValue.apply_aeval_le`: `v(P(x)) ≤ ℓ(P) ∏ i, max(v(x_i), 1) ^ L i`.
* `IsNonarchimedean.apply_aeval_le`: `v(P(x)) ≤ ∏ i, max(v(x_i), 1) ^ L i` for nonarchimedean `v`.
* `AbsoluteValue.apply_aeval_le_of_totalDegree_le` and
  `IsNonarchimedean.apply_aeval_le_of_totalDegree_le`: bounds in terms of a common coordinate
  bound raised to the total degree.
* `IsNonarchimedean.eval_mvPolynomial_le_iSup_coeff_mul_pow`: over a commutative semiring,
  the coefficient supremum times the degree power of the indexed supremum of the coordinate
  absolute values bounds homogeneous evaluation. The coordinate supremum is a maximum for a
  nonempty finite coordinate type. This extends Mathlib's field-level
  `IsNonarchimedean.eval_mvPolynomial_le`, using `IsNonarchimedean.apply_sum_le_sup`.
* `IsNonarchimedean.eval_mvPolynomial_le_pow_of_coeff_le_one`: for integral coefficients the
  coefficient supremum can be replaced by one.
* `IsNonarchimedean.apply_aeval_le_pow_of_isWeightedHomogeneous`: for a nonarchimedean ring
  seminorm `f` and a weighted homogeneous polynomial `P` of weight `m` whose coefficients have
  seminorm at most `1`, the bounds `f (x i) ≤ D ^ w i` give `f (P(x)) ≤ D ^ m`.
* `IsNonarchimedean.apply_aeval_sub_aeval_le_of_isWeightedHomogeneous`: if moreover the
  weights are positive and two points `x` and `y` with these bounds satisfy
  `f (x i - y i) ≤ E * D ^ (w i - 1)`, then `f (P(x) - P(y)) ≤ E * D ^ (m - 1)`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), §1.6.
* M. Baker and R. Rumely, *Equidistribution of small points, rational dynamics, and potential
  theory*, Remark 3.3 (homogeneous evaluation).
-/

public section

open Finset MvPolynomial

variable {ι : Type*}

namespace MvPolynomial

/-- A nonzero integer polynomial has length `ℓ(P) ≥ 1`: the sum of the absolute values of its
coefficients is at least `1`, since it has a nonzero integer coefficient. -/
theorem one_le_sum_abs_coeff {P : MvPolynomial ι ℤ} (hP : P ≠ 0) :
    1 ≤ ∑ s ∈ P.support, |(P.coeff s : ℝ)| := by
  obtain ⟨s, hs⟩ := support_nonempty.mpr hP
  refine le_trans ?_ (single_le_sum (fun s _ ↦ abs_nonneg _) hs)
  exact_mod_cast Int.one_le_abs (mem_support_iff.mp hs)

end MvPolynomial

variable [Fintype ι]

namespace AbsoluteValue

variable {R : Type*} [CommRing R]

/-- A monomial `∏ i, x_i ^ s_i` with exponents `s_i ≤ L i` has absolute value at most
`∏ i, max(v(x_i), 1) ^ L i`. -/
theorem apply_prod_pow_le (v : AbsoluteValue R ℝ) {s L : ι → ℕ} (hs : ∀ i, s i ≤ L i)
    (x : ι → R) : v (∏ i, x i ^ s i) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (∏ i, x i ^ s i) 0, map_zero]
    positivity
  rw [map_prod]
  refine prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  rw [v.map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (hs i))

omit [Fintype ι] in
/-- If `B ≥ 1` bounds the absolute values of all coordinates, then `B ^ d` bounds any monomial
whose total degree is at most `d`. -/
theorem apply_finsupp_prod_pow_le (v : AbsoluteValue R ℝ) {s : ι →₀ ℕ} {d : ℕ}
    (hs : s.sum (fun _ e ↦ e) ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (s.prod fun i e ↦ x i ^ e) ≤ B ^ d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (s.prod fun i e ↦ x i ^ e) 0, v.map_zero]
    positivity
  rw [Finsupp.prod, map_prod]
  calc
    _ ≤ ∏ i ∈ s.support, B ^ s i := prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (hx i) _
    _ ≤ B ^ d := by
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hB (by simpa only [Finsupp.sum] using hs)

/-- A term `c_s ∏ i, x_i ^ s_i` of the value at `x` of an integer polynomial `P` with partial
degrees `degreeOf i P ≤ L i` has absolute value at most `v(c_s) ∏ i, max(v(x_i), 1) ^ L i`. -/
theorem apply_coeff_mul_prod_pow_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) {s : ι →₀ ℕ} :
    v (algebraMap ℤ R (P.coeff s) * ∏ i, x i ^ s i) ≤
      v (P.coeff s : R) * ∏ i, max (v (x i)) 1 ^ L i := by
  by_cases hs : s ∈ P.support
  swap
  · rw [notMem_support_iff.1 hs]
    simp
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul_of_nonneg_left
    (v.apply_prod_pow_le (fun i ↦ (monomial_le_degreeOf i hs).trans (hL i)) x) (v.nonneg _)

/-- The value of an integer polynomial `P` with partial degrees `degreeOf i P ≤ L i` at a point
`x` has absolute value at most `ℓ(P) ∏ i, max(v(x_i), 1) ^ L i`, where `ℓ(P)` is the sum of the
absolute values of the coefficients of `P`. -/
theorem apply_aeval_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) :
    v (aeval x P) ≤ (∑ s ∈ P.support, |(P.coeff s : ℝ)|) * ∏ i, max (v (x i)) 1 ^ L i := by
  rw [aeval_def, eval₂_eq', sum_mul]
  refine (v.sum_le _ _).trans <| sum_le_sum fun s _ ↦ ?_
  have hc : v (P.coeff s : R) ≤ |(P.coeff s : ℝ)| := by
    rw [← v.apply_natAbs_eq]
    exact (v.apply_nat_le_self _).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  exact (v.apply_coeff_mul_prod_pow_le hL x).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

omit [Fintype ι] in
/-- An integer polynomial of total degree at most `d` evaluates to at most `ℓ(P) B ^ d` in
absolute value, where `B ≥ 1` bounds the coordinate absolute values and `ℓ(P)` is its length. -/
theorem apply_aeval_le_of_totalDegree_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι ℤ}
    {d : ℕ} (hd : P.totalDegree ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (aeval x P) ≤ (∑ s ∈ P.support, |(P.coeff s : ℝ)|) * B ^ d := by
  rw [aeval_def, eval₂_eq, sum_mul]
  refine (v.sum_le _ _).trans (sum_le_sum fun s hs ↦ ?_)
  have hc : v (P.coeff s : R) ≤ |(P.coeff s : ℝ)| := by
    rw [← v.apply_natAbs_eq]
    exact (v.apply_nat_le_self _).trans_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul hc (v.apply_finsupp_prod_pow_le ((le_totalDegree hs).trans hd) hB hx)
    (v.nonneg _) (abs_nonneg _)

/-- **The trivial bound for the value of a polynomial.** If `P` has partial degrees
`degreeOf i P ≤ L i` and coefficients of absolute value at most `B`, then
`v(P(x)) ≤ B ∏ i, (L i + 1) ∏ i, max(v(x_i), 1) ^ L i`. -/
theorem apply_eval_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B) (x : ι → R) :
    v (eval x P) ≤ B * (∏ i, ((L i : ℝ) + 1)) * ∏ i, max (v (x i)) 1 ^ L i := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  have hle (s) (hs : s ∈ P.support) (i : ι) : s i ≤ L i := (monomial_le_degreeOf i hs).trans (hL i)
  rw [eval_eq']
  refine (v.sum_le _ _).trans <| (Finsupp.sum_le_prod_mul_of_forall_le hle
    (C := B * ∏ i, max (v (x i)) 1 ^ L i) (fun s hs ↦ ?_) (by positivity)).trans_eq (by ring)
  rw [v.map_mul]
  exact mul_le_mul (hB s) (v.apply_prod_pow_le (hle s hs) x) (v.nonneg _) hB0

/-- **The termwise bound for the value of a polynomial.** If every term of `P` satisfies
`v(c_s) ∏ i, v(x_i) ^ s_i ≤ M`, then `v(P(x)) ≤ #P.support · M`. Unlike
`AbsoluteValue.apply_eval_le`, the bound on a term may depend on its exponent `s`. -/
theorem apply_eval_le_card_support_mul (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R}
    {x : ι → R} {M : ℝ} (hM : ∀ s ∈ P.support, v (P.coeff s) * ∏ i, v (x i) ^ s i ≤ M) :
    v (eval x P) ≤ #P.support * M := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim P 0]
  rw [eval_eq', ← nsmul_eq_mul]
  refine (v.sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun s hs ↦ ?_)
  simpa only [v.map_mul, map_prod, v.map_pow] using hM s hs

end AbsoluteValue

namespace IsNonarchimedean

variable {R : Type*} [CommRing R]

/-- **The termwise bound at a nonarchimedean absolute value.** If every term of `P` satisfies
`v(c_s) ∏ i, v(x_i) ^ s_i ≤ M` with `0 ≤ M`, then `v(P(x)) ≤ M`. -/
theorem apply_eval_le_of_forall_mem_support {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι R} {x : ι → R} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ P.support, v (P.coeff s) * ∏ i, v (x i) ^ s i ≤ M) : v (eval x P) ≤ M := by
  rcases P.support.eq_empty_or_nonempty with hP | hP
  · rwa [support_eq_empty.mp hP, map_zero, v.map_zero]
  have : Nontrivial R := let ⟨s, hs⟩ := hP; nontrivial_of_ne _ _ (mem_support_iff.mp hs)
  rw [eval_eq']
  refine (hv.apply_sum_le_sup hP).trans <| sup'_le _ _ fun s hs ↦ ?_
  simpa only [v.map_mul, map_prod, v.map_pow] using hM s hs

/-- **The trivial bound at a nonarchimedean absolute value.** If `P` has partial degrees
`degreeOf i P ≤ L i` and coefficients of absolute value at most `B`, then
`v(P(x)) ≤ B ∏ i, max(v(x_i), 1) ^ L i`. -/
theorem apply_eval_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v) {P : MvPolynomial ι R}
    {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B)
    (x : ι → R) : v (eval x P) ≤ B * ∏ i, max (v (x i)) 1 ^ L i := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  refine hv.apply_eval_le_of_forall_mem_support (by positivity) fun s hs ↦ mul_le_mul (hB s) ?_
    (by positivity) hB0
  have : Nontrivial R := nontrivial_of_ne _ _ (mem_support_iff.mp hs)
  simpa only [map_prod, v.map_pow] using
    v.apply_prod_pow_le (fun i ↦ (monomial_le_degreeOf i hs).trans (hL i)) x

/-- At a nonarchimedean absolute value the value of an integer polynomial `P` with partial
degrees `degreeOf i P ≤ L i` at a point `x` has absolute value at most
`∏ i, max(v(x_i), 1) ^ L i`: the integer coefficients have absolute value at most `1`. -/
theorem apply_aeval_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι ℤ} {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) (x : ι → R) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rw [aeval_def, ← eval_map]
  refine (hv.apply_eval_le (fun i ↦ (degreeOf_map_le _ P i).trans (hL i)) (fun s ↦ ?_) x).trans_eq
    (one_mul _)
  rw [coeff_map, algebraMap_int_eq, eq_intCast]
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (Int.cast (P.coeff s) : R) 0, map_zero]
    exact zero_le_one
  exact hv.apply_intCast_le_one (by simp) v.map_one v.map_neg

omit [Fintype ι] in
/-- At a nonarchimedean absolute value, an integer polynomial of total degree at most `d`
evaluates to at most `B ^ d` when `B ≥ 1` bounds the coordinate absolute values. -/
theorem apply_aeval_le_of_totalDegree_le {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι ℤ} {d : ℕ} (hd : P.totalDegree ≤ d) {B : ℝ} (hB : 1 ≤ B) {x : ι → R}
    (hx : ∀ i, v (x i) ≤ B) :
    v (aeval x P) ≤ B ^ d := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (aeval x P) 0, v.map_zero]
    positivity
  rw [aeval_def, eval₂_eq]
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · rw [hs, sum_empty, v.map_zero]
    positivity
  refine (hv.apply_sum_le_sup hs).trans (sup'_le hs _ fun s hs ↦ ?_)
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact (mul_le_mul (hv.apply_intCast_le_one (by simp) v.map_one v.map_neg)
    (v.apply_finsupp_prod_pow_le ((le_totalDegree hs).trans hd) hB hx)
    (v.nonneg _) zero_le_one).trans_eq (one_mul _)

end IsNonarchimedean

/-- The nonarchimedean absolute value of a homogeneous polynomial evaluated at `x` is at most
the coefficient supremum times the degree power of the indexed supremum of the coordinate
absolute values. The latter is a maximum for nonempty finite coordinate types. This extends
`IsNonarchimedean.eval_mvPolynomial_le` to coefficient semirings. -/
theorem IsNonarchimedean.eval_mvPolynomial_le_iSup_coeff_mul_pow {K ι : Type*}
    [CommSemiring K] [Finite ι] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι K} {d : ℕ} (hP : P.IsHomogeneous d) (x : ι → K) :
    v (P.eval x) ≤ (⨆ s : P.support, v (P.coeff s)) * (⨆ i, v (x i)) ^ d := by
  have hx := Real.iSup_nonneg_of_nonnegHomClass v x
  have hc := Real.iSup_nonneg_of_nonnegHomClass v (fun s : P.support ↦ P.coeff s)
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · have hzero : P.eval x = 0 := by rw [support_eq_empty.mp hs, map_zero]
    rw [hzero, v.map_zero]
    exact mul_nonneg hc (pow_nonneg hx _)
  have : Nontrivial K := by
    obtain ⟨s, hs'⟩ := hs
    exact nontrivial_of_ne _ _ (mem_support_iff.mp hs')
  rw [eval_eq]
  refine (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun t ht ↦ ?_)
  simp only [map_mul, map_prod, map_pow]
  rw [hP.degree_eq_sum_deg_support ht, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  · exact Finite.le_ciSup (fun s : P.support ↦ v (P.coeff s)) ⟨t, ht⟩
  · exact Finite.le_ciSup (fun j ↦ v (x j)) i

/-- At a nonarchimedean absolute value, a homogeneous polynomial with integral coefficients
has absolute value at most the degree power of the indexed supremum of the coordinate absolute
values. The supremum is a maximum when the finite coordinate type is nonempty. -/
theorem IsNonarchimedean.eval_mvPolynomial_le_pow_of_coeff_le_one {K ι : Type*}
    [CommSemiring K] [Finite ι] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hc : ∀ s, v (P.coeff s) ≤ 1) (x : ι → K) :
    v (P.eval x) ≤ (⨆ i, v (x i)) ^ d := by
  have hcoeff : (⨆ s : P.support, v (P.coeff s)) ≤ 1 :=
    Real.iSup_le (fun s ↦ hc s) zero_le_one
  exact (hv.eval_mvPolynomial_le_iSup_coeff_mul_pow hP x).trans
    ((mul_le_mul_of_nonneg_right hcoeff
      (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v x) _)).trans_eq (one_mul _))

/-- Let `f` be a nonarchimedean ring seminorm on an `O`-algebra that is at most `1` on the image of
`O`, and let `P` be a polynomial over `O` that is weighted homogeneous of weight `m`. If the `i`-th
coordinate of a point `x` satisfies `f (x i) ≤ D ^ w i`, where `w i` is the weight of the variable
`X i`, then `f (P(x)) ≤ D ^ m`. Only the variables of weight at most `m` matter, since the others do
not occur in `P`. -/
theorem IsNonarchimedean.apply_aeval_le_pow_of_isWeightedHomogeneous {O A σ F : Type*}
    [CommRing O] [CommRing A] [Algebra O A] [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
    (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) {P : MvPolynomial σ O}
    {w : σ → ℕ} {m : ℕ} (hP : P.IsWeightedHomogeneous w m) {x : σ → A} {D : ℝ} (hD : 0 ≤ D)
    (hx : ∀ i, w i ≤ m → f (x i) ≤ D ^ w i) : f (aeval x P) ≤ D ^ m := by
  have h1 : f 1 ≤ 1 := by simpa using hO 1
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · simpa [support_eq_empty.mp hs] using pow_nonneg hD m
  rw [aeval_def, eval₂_eq]
  refine (hf.apply_sum_le_sup hs).trans (sup'_le hs _ fun s hs ↦ ?_)
  have hsm : ∑ i ∈ s.support, w i * s i = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum, mul_comm] using hP (mem_support_iff.mp hs)
  calc f (algebraMap O A (P.coeff s) * ∏ i ∈ s.support, x i ^ s i)
      ≤ f (algebraMap O A (P.coeff s)) * f (∏ i ∈ s.support, x i ^ s i) := map_mul_le_mul f _ _
    _ ≤ 1 * ∏ i ∈ s.support, (D ^ w i) ^ s i := by
        refine mul_le_mul (hO _) ?_ (apply_nonneg f _) zero_le_one
        refine (le_prod_of_submultiplicative_of_nonneg f (apply_nonneg f) h1
          (map_mul_le_mul f) _ _).trans (prod_le_prod₀ (fun i _ ↦ apply_nonneg f _) fun i hi ↦ ?_)
        have hi' : w i ≤ m := calc
          w i ≤ w i * s i := Nat.le_mul_of_pos_right _ (Finsupp.mem_support_iff.mp hi).bot_lt
          _ ≤ m := hsm ▸ single_le_sum (f := fun i ↦ w i * s i) (fun _ _ ↦ Nat.zero_le _) hi
        grw [map_pow_le_pow' h1, hx i hi']
    _ = D ^ m := by simp only [one_mul, ← pow_mul, prod_pow_eq_pow_sum, hsm]

/-- The Lipschitz estimate for monomials behind
`IsNonarchimedean.apply_aeval_sub_aeval_le_of_isWeightedHomogeneous`: a product of factors
`x i` of weights `w i` changes by at most `E * D ^ (W - 1)`, for `W` the total weight, if each
factor changes by at most `E * D ^ (w i - 1)`. -/
private theorem IsNonarchimedean.apply_multiset_prod_sub_le {A σ F : Type*}
    [CommRing A] [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
    (hf : IsNonarchimedean f) (h1 : f 1 ≤ 1)
    {w : σ → ℕ} (hw : ∀ i, w i ≠ 0) {x y : σ → A} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hx : ∀ i, f (x i) ≤ D ^ w i) (hy : ∀ i, f (y i) ≤ D ^ w i)
    (hxy : ∀ i, f (x i - y i) ≤ E * D ^ (w i - 1)) (s : Multiset σ) :
    f ((s.map x).prod - (s.map y).prod) ≤ E * D ^ ((s.map w).sum - 1) := by
  have hprod (t : Multiset σ) : f (t.map y).prod ≤ D ^ (t.map w).sum := by
    induction t using Multiset.induction_on with
    | empty => simpa using h1
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
      exact (map_mul_le_mul f _ _).trans (mul_le_mul (hy a) ih (apply_nonneg f _) (by positivity))
  induction s using Multiset.induction_on with
  | empty => simpa using hE
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [show x a * (t.map x).prod - y a * (t.map y).prod =
      x a * ((t.map x).prod - (t.map y).prod) + (x a - y a) * (t.map y).prod by ring]
    refine (hf _ _).trans (max_le ?_ ?_)
    · rcases t.empty_or_exists_mem with rfl | ⟨b, hb⟩
      · simpa using by positivity
      have hW : 1 ≤ (t.map w).sum := (Nat.one_le_iff_ne_zero.2 (hw b)).trans
        (Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem w hb))
      grw [map_mul_le_mul, hx a, ih]
      rw [Nat.add_sub_assoc hW, pow_add, mul_left_comm]
    · grw [map_mul_le_mul, hxy a, hprod t]
      rw [mul_assoc, ← pow_add, Nat.sub_add_comm (Nat.one_le_iff_ne_zero.2 (hw a))]

/-- **A Lipschitz estimate for weighted homogeneous polynomials.** Let `f` be a nonarchimedean ring
seminorm on an `O`-algebra that is at most `1` on the image of `O`, and let `P` be a polynomial over
`O` that is weighted homogeneous of weight `m` for positive weights `w i`. If two points `x` and `y`
satisfy `f (x i) ≤ D ^ w i`, `f (y i) ≤ D ^ w i` and `f (x i - y i) ≤ E * D ^ (w i - 1)` for all
`i`, then `f (P(x) - P(y)) ≤ E * D ^ (m - 1)`. -/
theorem IsNonarchimedean.apply_aeval_sub_aeval_le_of_isWeightedHomogeneous {O A σ F : Type*}
    [CommRing O] [CommRing A] [Algebra O A] [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F}
    (hf : IsNonarchimedean f) (hO : ∀ a : O, f (algebraMap O A a) ≤ 1) {P : MvPolynomial σ O}
    {w : σ → ℕ} {m : ℕ} (hP : P.IsWeightedHomogeneous w m) (hw : ∀ i, w i ≠ 0) {x y : σ → A}
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hx : ∀ i, f (x i) ≤ D ^ w i)
    (hy : ∀ i, f (y i) ≤ D ^ w i) (hxy : ∀ i, f (x i - y i) ≤ E * D ^ (w i - 1)) :
    f (aeval x P - aeval y P) ≤ E * D ^ (m - 1) := by
  have h1 : f 1 ≤ 1 := by simpa using hO 1
  rcases P.support.eq_empty_or_nonempty with hs | hs
  · simpa [support_eq_empty.mp hs] using by positivity
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← sum_sub_distrib]
  refine (hf.apply_sum_le_sup hs).trans (sup'_le hs _ fun s hs ↦ ?_)
  have h := hf.apply_multiset_prod_sub_le h1 hw hD hE hx hy hxy (Finsupp.toMultiset s)
  have hsm : (s.toMultiset.map w).sum = m := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
      Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.weight_apply]
  rw [hsm, Finsupp.toMultiset_map, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])] at h
  rw [← mul_sub]
  exact (map_mul_le_mul f _ _).trans <|
    (mul_le_of_le_one_left (apply_nonneg f _) (hO _)).trans h

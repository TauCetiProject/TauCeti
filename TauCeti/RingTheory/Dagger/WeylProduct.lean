/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.WashnitzerAlgebra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Ring.Commutator
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.NumberTheory.Padics.Factorial

/-!
# Products of overconvergent differential operators

A differential operator `∑ a_{ij} x^i ∂^j` in one variable, written in normal order, is recorded by
its coefficient array, which we store as the two-variable power series `∑ a_{ij} X₀^i X₁^j`. In the
Weyl algebra with `∂ x - x ∂ = c`, the product of `x^i ∂^j` and `x^k ∂^l` is
`∑_s (j choose s) (k choose s) s! c^s x^{i+k-s} ∂^{j+l-s}`, so the product of two arrays `a` and `b`
has the coefficients

```text
c_{mn} = ∑_{s ≥ 0} ∑_{i ≤ m} ∑_{j ≤ n}
          a_{i,j+s} b_{m-i+s,n-j} ((j+s) choose s) ((m-i+s) choose s) s! c^s.
```

For polynomial arrays this is a finite sum and computes the product in every algebra in which
`∂ x - x ∂ = c` (`TauCeti.Dagger.sum_mul_sum_eq_sum_coeff_weylMul`). For infinite arrays the sum
over `s` is infinite, and the same formula defines a coefficientwise extension of this
multiplication, `TauCeti.Dagger.weylMul`.

We state the analytic results in terms of norms. Throughout the analytic part, `K` is a normed
commutative ring with an ultrametric norm and `‖1‖ = 1`, and `p` is a prime. Call an array
overconvergent if `‖a_ν‖ ≤ C ρ^{-|ν|}` for some `ρ > 1`, that is, if it lies in the
Monsky–Washnitzer algebra `K⟨X₀, X₁⟩†`
(`TauCeti.Dagger.mem_washnitzerAlgebra_iff_norm_coeff_le`). Suppose `‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹`.
For two overconvergent arrays the array `weylMul c f g` is again overconvergent, and when `K` is
moreover complete the sums defining its coefficients converge; completeness is needed only for
this convergence. The factor `s! c^s` grows only
polynomially in `s`, because the `p`-adic valuation of `s!` falls short of `s / (p - 1)` by at
most the number of base-`p` digits of `s` (`TauCeti.norm_factorial_mul_pow_le`), so it is absorbed
by the geometric decay of the coefficients.

For Kedlaya's overconvergent Weyl algebra `D†`, let `K` be a complete field whose norm induces the
`p`-adic valuation, `‖a‖ = p^{-v_p(a)}`, and take `c = π⁻¹` with `π ^ (p - 1) = -p`, so that
`‖c‖ ^ (p - 1) = ‖p‖⁻¹`. The coefficient arrays of `D†` are those with
`liminf v_p(a_{ij}) / (i + j) > 0`, which for this norm is the overconvergence condition above.

## Main definitions

* `TauCeti.Dagger.weylMulTerm`: the finite contraction sum giving the contribution of a fixed
  `s` to `c_{mn}`, for arbitrary arrays.
* `TauCeti.Dagger.weylMul`: the array `∑_{mn} c_{mn} X₀^m X₁^n` with `c_{mn} = ∑' s, …`, the
  coefficientwise extension of the polynomial product formula.

## Main results

* `TauCeti.Dagger.coeff_weylMul_eq_sum_range`: on polynomial arrays, the series defining the
  coefficients of `weylMul` are finite sums.
* `TauCeti.Dagger.lt_two_mul_of_coeff_weylMul_ne_zero`: if both arrays are supported in
  `[0, N) × [0, N)`, then `weylMul c f g` is supported in `[0, 2N) × [0, 2N)`.
* `TauCeti.Dagger.one_weylMul`, `TauCeti.Dagger.weylMul_one`: the constant array `1` is a unit
  for `weylMul` on all arrays; `TauCeti.Dagger.zero_weylMul`, `TauCeti.Dagger.weylMul_zero`: the
  zero array is absorbing.
* `TauCeti.Dagger.weylMul_add_left`, `TauCeti.Dagger.weylMul_add_right`,
  `TauCeti.Dagger.weylMul_smul_left`, `TauCeti.Dagger.weylMul_smul_right`: `weylMul` is additive
  and `K`-linear in each argument wherever the defining series converge (for instance, by
  `TauCeti.Dagger.summable_weylMulTerm`, on overconvergent arrays over a complete `K`).
* `TauCeti.Dagger.weylMul_X_zero_X_one`, `TauCeti.Dagger.weylMul_X_one_X_zero`: on the coordinate
  arrays, `x · ∂ = x ∂` and `∂ · x = x ∂ + c`.
* `TauCeti.Dagger.sum_mul_sum_eq_sum_coeff_weylMul`: on polynomial arrays, `weylMul` computes the
  product in any algebra with `∂ x = x ∂ + c`.
* `TauCeti.Dagger.norm_weylMulTerm_le`, `TauCeti.Dagger.norm_coeff_weylMul_le`: over an
  ultrametric ring with `‖1‖ = 1`, if both arrays are bounded by `C η^{|ν|}`, then
  `‖weylMulTerm c f g m n s‖ ≤ C² ‖s! c^s‖ η^{2s} η^{m+n}`, and the coefficients of
  `weylMul c f g` are bounded by `C² M η^{|ν|}` for every bound `M` of `‖s! c^s‖ η^{2s}`.
  Neither needs completeness or a bound on `c`.
* `TauCeti.Dagger.weylMul_mem_washnitzerAlgebra`: if `p` is prime and `‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹`,
  the array
  `weylMul c f g` of two overconvergent arrays is overconvergent; this needs no completeness.
  `TauCeti.Dagger.weylMul_inv_mem_washnitzerAlgebra` is the case `c = π⁻¹` with
  `π ^ (p - 1) = -p` over a field.
* `TauCeti.Dagger.summable_weylMulTerm`: over a complete ultrametric ring with `‖1‖ = 1`, if
  `p` is prime and `‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹`, then for overconvergent arrays the series over `s`
  converges.

## References

* K. S. Kedlaya, *Fourier transforms and p-adic 'Weil II'*, Compos. Math. 142 (2006), §4.1,
  Lemma 4.1.1, Lemma 4.1.2 and Proposition 4.1.3.
-/

public section

namespace TauCeti.Dagger

open Finset Filter Topology Nat _root_.MvPowerSeries
open Finsupp (single)

section Algebraic

variable {K : Type*} [CommSemiring K]

/-- The **contraction sum** of two arbitrary coefficient arrays `f` and `g` for `s` contractions at
the exponent `(m, n)`, a finite sum:

```text
∑_{i ≤ m} ∑_{j ≤ n} f_{i,j+s} g_{m-i+s,n-j} ((j+s) choose s) ((m-i+s) choose s) s! c^s.
```

When `f` and `g` are polynomial arrays, it collects the products
`(x^i ∂^{j+s}) (x^{m-i+s} ∂^{n-j})` in which `s` copies of `∂` pass across `s` copies of `x`, so
it is the part with `s` contractions of the coefficient of `x^m ∂^n` in the product of the two
operators in an algebra with `∂ x - x ∂ = c`. -/
noncomputable def weylMulTerm (c : K) (f g : MvPowerSeries (Fin 2) K) (m n s : ℕ) : K :=
  ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
    coeff (single 0 i + single 1 (j + s)) f * coeff (single 0 (m - i + s) + single 1 (n - j)) g *
      ((((j + s).choose s * (m - i + s).choose s * s ! : ℕ) : K) * c ^ s)

/-- The defining double sum of `weylMulTerm`. -/
theorem weylMulTerm_def (c : K) (f g : MvPowerSeries (Fin 2) K) (m n s : ℕ) :
    weylMulTerm c f g m n s = ∑ i ∈ range (m + 1), ∑ j ∈ range (n + 1),
      coeff (single 0 i + single 1 (j + s)) f * coeff (single 0 (m - i + s) + single 1 (n - j)) g *
        ((((j + s).choose s * (m - i + s).choose s * s ! : ℕ) : K) * c ^ s) :=
  (rfl)

/-- The contraction sum is additive in its first array. -/
theorem weylMulTerm_add_left (c : K) (f₁ f₂ g : MvPowerSeries (Fin 2) K) (m n s : ℕ) :
    weylMulTerm c (f₁ + f₂) g m n s = weylMulTerm c f₁ g m n s + weylMulTerm c f₂ g m n s := by
  simp only [weylMulTerm_def, map_add, add_mul, sum_add_distrib]

/-- The contraction sum is additive in its second array. -/
theorem weylMulTerm_add_right (c : K) (f g₁ g₂ : MvPowerSeries (Fin 2) K) (m n s : ℕ) :
    weylMulTerm c f (g₁ + g₂) m n s = weylMulTerm c f g₁ m n s + weylMulTerm c f g₂ m n s := by
  simp only [weylMulTerm_def, map_add, mul_add, add_mul, sum_add_distrib]

/-- The contraction sum commutes with scalars in its first array. -/
theorem weylMulTerm_smul_left (c a : K) (f g : MvPowerSeries (Fin 2) K) (m n s : ℕ) :
    weylMulTerm c (a • f) g m n s = a * weylMulTerm c f g m n s := by
  simp only [weylMulTerm_def, map_smul, smul_eq_mul, mul_sum, mul_assoc]

/-- The contraction sum commutes with scalars in its second array. -/
theorem weylMulTerm_smul_right (c a : K) (f g : MvPowerSeries (Fin 2) K) (m n s : ℕ) :
    weylMulTerm c f (a • g) m n s = a * weylMulTerm c f g m n s := by
  simp only [weylMulTerm_def, map_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private theorem apply_single_add_single (a b : ℕ) :
    (single 0 a + single 1 b : Fin 2 →₀ ℕ) 0 = a ∧
      (single 0 a + single 1 b : Fin 2 →₀ ℕ) 1 = b := by
  simp

private theorem coeff_single_add_single_X_zero (a b : ℕ) :
    coeff (single 0 a + single 1 b) (X 0 : MvPowerSeries (Fin 2) K) =
      if a = 1 ∧ b = 0 then 1 else 0 := by
  rw [coeff_X]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, Fin.forall_fin_two]

private theorem coeff_single_add_single_X_one (a b : ℕ) :
    coeff (single 0 a + single 1 b) (X 1 : MvPowerSeries (Fin 2) K) =
      if a = 0 ∧ b = 1 then 1 else 0 := by
  rw [coeff_X]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, Fin.forall_fin_two]

private theorem coeff_single_add_single_X_zero_mul_X_one (a b : ℕ) :
    coeff (single 0 a + single 1 b) (X 0 * X 1 : MvPowerSeries (Fin 2) K) =
      if a = 1 ∧ b = 1 then 1 else 0 := by
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, one_mul]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, Fin.forall_fin_two]

/-- The coordinate arrays `X 0` and `X 1` are supported in `[0, 2) × [0, 2)`. -/
private theorem lt_two_of_coeff_X_ne_zero (i : Fin 2) (μ : Fin 2 →₀ ℕ)
    (hμ : coeff μ (X i : MvPowerSeries (Fin 2) K) ≠ 0) : μ 0 < 2 ∧ μ 1 < 2 := by
  rw [coeff_X] at hμ
  split_ifs at hμ with h
  · subst h
    fin_cases i <;> simp
  · exact absurd rfl hμ

variable {A : Type*} [Semiring A] [Algebra K A]

/-- The product of two normal-ordered monomials in an algebra with `∂ x = x ∂ + c`, written as a
sum over the number `s < N` of contractions: `x^i ∂^J x^k ∂^l` is the sum of
`(J choose s) (k choose s) s! c^s x^{i+(k-s)} ∂^{(J-s)+l}`. -/
private theorem pow_mul_pow_mul_pow_mul_pow_eq_sum {c : K} {x d : A}
    (hdx : d * x = x * d + algebraMap K A c) {N i J k l : ℕ} (hJ : J < N) :
    x ^ i * d ^ J * (x ^ k * d ^ l) = ∑ s ∈ range N,
      (((J.choose s * k.choose s * s ! : ℕ) : K) * c ^ s) •
        (x ^ (i + (k - s)) * d ^ (J - s + l)) := by
  have hcomm (a : A) : Commute a (algebraMap K A c) := (Algebra.commutes c a).symm
  rw [mul_assoc, ← mul_assoc (d ^ J),
    Associative.pow_mul_pow_eq_sum_of_commutator_eq hdx (hcomm d) (hcomm x),
    ← sum_subset (range_subset_range.2 (by omega : min J k + 1 ≤ N)) fun s _ hs ↦ by
      rw [mem_range, not_lt, Nat.succ_le_iff, min_lt_iff] at hs
      rcases hs with hs | hs <;> simp [Nat.choose_eq_zero_of_lt hs],
    sum_mul, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← map_pow, ← Nat.cast_smul_eq_nsmul K, mul_smul, Algebra.algebraMap_eq_smul_one]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, pow_add, mul_assoc]

variable [TopologicalSpace K]

/-- The **coefficientwise extension of the normal-ordered Weyl product** to arbitrary coefficient
arrays: the coefficient of `x^m ∂^n` in `weylMul c f g` is defined as the sum
`∑' s, weylMulTerm c f g m n s`. On polynomial arrays these sums are finite, and only for such
inputs is `weylMul c f g` identified with the coefficient array of the product of
`∑ f_{ij} x^i ∂^j` and `∑ g_{kl} x^k ∂^l` in an algebra with `∂ x - x ∂ = c`
(`TauCeti.Dagger.sum_mul_sum_eq_sum_coeff_weylMul`). On infinite arrays the series need not
converge; they do for overconvergent arrays over a complete ultrametric ring when
`‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹` (`TauCeti.Dagger.summable_weylMulTerm`). Where a series diverges, `tsum`
returns `0`. -/
noncomputable def weylMul (c : K) (f g : MvPowerSeries (Fin 2) K) : MvPowerSeries (Fin 2) K :=
  fun ν ↦ ∑' s, weylMulTerm c f g (ν 0) (ν 1) s

/-- The coefficient of `weylMul c f g` at the exponent `ν`, that is, at `x^(ν 0) ∂^(ν 1)`, is the
total contraction sum `∑' s, weylMulTerm c f g (ν 0) (ν 1) s`, with the usual convention that
`tsum` returns `0` when the series is not summable. -/
@[simp]
theorem coeff_weylMul (c : K) (f g : MvPowerSeries (Fin 2) K) (ν : Fin 2 →₀ ℕ) :
    coeff ν (weylMul c f g) = ∑' s, weylMulTerm c f g (ν 0) (ν 1) s :=
  coeff_apply _ _

/-- **`weylMul` on polynomial arrays is a finite sum.** If `f` is supported in `[0, N) × [0, N)`,
only the terms `s < N` contribute to the coefficients of `weylMul c f g`, since `f_{i,j+s} = 0`
once `j + s ≥ N`. -/
theorem coeff_weylMul_eq_sum_range {c : K} {f g : MvPowerSeries (Fin 2) K} {N : ℕ}
    (hf : ∀ ν, coeff ν f ≠ 0 → ν 0 < N ∧ ν 1 < N) (ν : Fin 2 →₀ ℕ) :
    coeff ν (weylMul c f g) = ∑ s ∈ range N, weylMulTerm c f g (ν 0) (ν 1) s := by
  have hvan : ∀ s ∉ range N, weylMulTerm c f g (ν 0) (ν 1) s = 0 := fun s hs ↦
    sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ by
      rw [coeff_single_add_single_eq_zero hf (.inr (by simp only [mem_range, not_lt] at hs; omega))]
      simp
  rw [coeff_weylMul, tsum_eq_sum hvan]

/-- **`weylMul` of polynomial arrays is polynomial.** If `f` and `g` are supported in
`[0, N) × [0, N)`, then `weylMul c f g` is supported in `[0, 2N) × [0, 2N)`. -/
theorem lt_two_mul_of_coeff_weylMul_ne_zero {c : K} {f g : MvPowerSeries (Fin 2) K} {N : ℕ}
    (hf : ∀ ν, coeff ν f ≠ 0 → ν 0 < N ∧ ν 1 < N) (hg : ∀ ν, coeff ν g ≠ 0 → ν 0 < N ∧ ν 1 < N)
    (ν : Fin 2 →₀ ℕ) (hν : coeff ν (weylMul c f g) ≠ 0) : ν 0 < 2 * N ∧ ν 1 < 2 * N := by
  by_contra hlt
  refine hν ?_
  rw [coeff_weylMul_eq_sum_range hf]
  refine sum_eq_zero fun s _ ↦ sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
  rw [mem_range] at hi hj
  -- Either the coefficient of `f` lies outside the box, or that of `g` does.
  by_cases hfi : i < N ∧ j + s < N
  · rw [coeff_single_add_single_eq_zero hg (by omega), mul_zero, zero_mul]
  · rw [coeff_single_add_single_eq_zero hf (by omega), zero_mul, zero_mul]

/-- The constant array `1` is a left unit for `weylMul`. -/
@[simp]
theorem one_weylMul (c : K) (f : MvPowerSeries (Fin 2) K) : weylMul c 1 f = f := by
  ext ν
  have h1 (μ : Fin 2 →₀ ℕ) (hμ : coeff μ (1 : MvPowerSeries (Fin 2) K) ≠ 0) :
      μ 0 < 1 ∧ μ 1 < 1 := by
    rw [coeff_one] at hμ
    split_ifs at hμ with h
    · simp [h]
    · exact absurd rfl hμ
  have hν : single 0 (ν 0) + single 1 (ν 1) = ν := by
    ext i
    fin_cases i <;> simp
  rw [coeff_weylMul_eq_sum_range h1, sum_range_one, weylMulTerm_def,
    sum_eq_single_of_mem 0 (by simp) fun i _ hi ↦ sum_eq_zero fun j _ ↦ by simp [coeff_one, hi],
    sum_eq_single_of_mem 0 (by simp) fun j _ hj ↦ by simp [coeff_one, hj]]
  simp [hν]

/-- The constant array `1` is a right unit for `weylMul`. -/
@[simp]
theorem weylMul_one (c : K) (f : MvPowerSeries (Fin 2) K) : weylMul c f 1 = f := by
  ext ν
  have hν : single 0 (ν 0) + single 1 (ν 1) = ν := by
    ext i
    fin_cases i <;> simp
  -- A contraction `s ≠ 0` would need a coefficient of `1` of positive degree.
  have hs (s : ℕ) (hs : s ≠ 0) : weylMulTerm c f 1 (ν 0) (ν 1) s = 0 :=
    sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ by simp [coeff_one, hs]
  rw [coeff_weylMul, tsum_eq_single 0 hs, weylMulTerm_def,
    sum_eq_single_of_mem (ν 0) (by simp) fun i hi hne ↦ sum_eq_zero fun j _ ↦ by
      rw [mem_range] at hi
      simp [coeff_one, -Finsupp.single_tsub, show ν 0 - i ≠ 0 by omega],
    sum_eq_single_of_mem (ν 1) (by simp) fun j hj hne ↦ by
      rw [mem_range] at hj
      simp [coeff_one, -Finsupp.single_tsub, show ν 1 - j ≠ 0 by omega]]
  simp [hν]

/-- The zero array is a left zero for `weylMul`. -/
@[simp]
theorem zero_weylMul (c : K) (g : MvPowerSeries (Fin 2) K) : weylMul c 0 g = 0 := by
  ext ν
  simp [weylMulTerm_def]

/-- The zero array is a right zero for `weylMul`. -/
@[simp]
theorem weylMul_zero (c : K) (f : MvPowerSeries (Fin 2) K) : weylMul c f 0 = 0 := by
  ext ν
  simp [weylMulTerm_def]

/-- `weylMul` is additive in its first argument wherever the defining series converge, for
instance on overconvergent arrays over a complete `K` (`TauCeti.Dagger.summable_weylMulTerm`). -/
theorem weylMul_add_left [ContinuousAdd K] [T2Space K] {c : K}
    {f₁ f₂ g : MvPowerSeries (Fin 2) K} (h₁ : ∀ m n, Summable (weylMulTerm c f₁ g m n))
    (h₂ : ∀ m n, Summable (weylMulTerm c f₂ g m n)) :
    weylMul c (f₁ + f₂) g = weylMul c f₁ g + weylMul c f₂ g := by
  ext ν
  simp only [coeff_weylMul, map_add, weylMulTerm_add_left]
  exact (h₁ _ _).tsum_add (h₂ _ _)

/-- `weylMul` is additive in its second argument wherever the defining series converge, for
instance on overconvergent arrays over a complete `K` (`TauCeti.Dagger.summable_weylMulTerm`). -/
theorem weylMul_add_right [ContinuousAdd K] [T2Space K] {c : K}
    {f g₁ g₂ : MvPowerSeries (Fin 2) K} (h₁ : ∀ m n, Summable (weylMulTerm c f g₁ m n))
    (h₂ : ∀ m n, Summable (weylMulTerm c f g₂ m n)) :
    weylMul c f (g₁ + g₂) = weylMul c f g₁ + weylMul c f g₂ := by
  ext ν
  simp only [coeff_weylMul, map_add, weylMulTerm_add_right]
  exact (h₁ _ _).tsum_add (h₂ _ _)

/-- `weylMul` commutes with scalars in its first argument wherever the defining series
converge. -/
theorem weylMul_smul_left [IsTopologicalSemiring K] [T2Space K] {c : K}
    {f g : MvPowerSeries (Fin 2) K} (a : K) (h : ∀ m n, Summable (weylMulTerm c f g m n)) :
    weylMul c (a • f) g = a • weylMul c f g := by
  ext ν
  simp only [coeff_weylMul, map_smul, smul_eq_mul, weylMulTerm_smul_left]
  exact (h _ _).tsum_mul_left a

/-- `weylMul` commutes with scalars in its second argument wherever the defining series
converge. -/
theorem weylMul_smul_right [IsTopologicalSemiring K] [T2Space K] {c : K}
    {f g : MvPowerSeries (Fin 2) K} (a : K) (h : ∀ m n, Summable (weylMulTerm c f g m n)) :
    weylMul c f (a • g) = a • weylMul c f g := by
  ext ν
  simp only [coeff_weylMul, map_smul, smul_eq_mul, weylMulTerm_smul_right]
  exact (h _ _).tsum_mul_left a

/-- **The generators in normal order:** `x · ∂ = x ∂`. -/
theorem weylMul_X_zero_X_one (c : K) : weylMul c (X 0) (X 1) = X 0 * X 1 := by
  ext ν
  obtain ⟨m, n, rfl⟩ : ∃ m n, ν = single 0 m + single 1 n :=
    ⟨ν 0, ν 1, by ext i; fin_cases i <;> simp⟩
  rw [coeff_weylMul_eq_sum_range (lt_two_of_coeff_X_ne_zero 0), sum_range_succ, sum_range_one,
    coeff_single_add_single_X_zero_mul_X_one, (apply_single_add_single m n).1,
    (apply_single_add_single m n).2]
  simp only [weylMulTerm_def, coeff_single_add_single_X_zero, coeff_single_add_single_X_one,
    add_zero, mul_ite, mul_one, mul_zero, choose_zero_right, factorial_zero, cast_one, pow_zero,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, false_and, choose_one_right,
    factorial_one, cast_mul, cast_add, pow_one, zero_mul, sum_const_zero]
  -- Only `s = 0`, `i = 1`, `j = 0` contributes, and only when `m = n = 1`.
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [sum_eq_single_of_mem 1 (by simp; omega) fun x _ hx ↦ by simp [hx],
    sum_eq_single_of_mem 0 (by simp) fun x _ hx ↦ by simp [hx]]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- **The Weyl relation on the generators:** `∂ · x = x ∂ + c`. -/
theorem weylMul_X_one_X_zero (c : K) : weylMul c (X 1) (X 0) = X 0 * X 1 + C c := by
  ext ν
  obtain ⟨m, n, rfl⟩ : ∃ m n, ν = single 0 m + single 1 n :=
    ⟨ν 0, ν 1, by ext i; fin_cases i <;> simp⟩
  rw [coeff_weylMul_eq_sum_range (lt_two_of_coeff_X_ne_zero 1), sum_range_succ, sum_range_one,
    map_add, coeff_single_add_single_X_zero_mul_X_one, coeff_C, (apply_single_add_single m n).1,
    (apply_single_add_single m n).2]
  simp only [weylMulTerm_def, coeff_single_add_single_X_zero, coeff_single_add_single_X_one]
  congr 1
  · -- No contraction: `i = 0`, `j = 1`, which needs `m = n = 1`.
    simp only [add_zero, ite_and, mul_ite, mul_one, mul_zero, choose_zero_right, factorial_zero,
      cast_one, pow_zero, sum_ite_irrel, sum_const_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [sum_eq_single_of_mem 0 (by simp) fun x _ hx ↦ by simp [hx],
      sum_eq_single_of_mem 1 (by simp; omega) fun x _ hx ↦ by simp [hx]]
    split_ifs <;> first | rfl | (exfalso; omega)
  · -- One contraction: `i = j = 0`, which needs `m = n = 0` and contributes `c`.
    simp only [Nat.add_eq_right, mul_ite, mul_one, mul_zero, choose_one_right, factorial_one,
      cast_mul, cast_add, cast_one, pow_one, ite_mul, one_mul, zero_mul, Fin.isValue, add_eq_zero,
      Finsupp.single_eq_zero]
    rw [sum_eq_single_of_mem 0 (by simp) fun x _ hx ↦ by simp [hx],
      sum_eq_single_of_mem 0 (by simp) fun x _ hx ↦ by simp [hx]]
    split_ifs <;> simp_all

/-- **`weylMul` computes products of polynomial operators.** Let `x` and `d` be elements of a
`K`-algebra with `d * x = x * d + c`, and let `f`, `g` be coefficient arrays supported in
`[0, N) × [0, N)`. Then the product of the operators `∑ f_{ij} x^i d^j` and `∑ g_{kl} x^k d^l` is
the operator `∑ c_{mn} x^m d^n` with coefficient array `weylMul c f g`. -/
theorem sum_mul_sum_eq_sum_coeff_weylMul {c : K} {x d : A}
    (hdx : d * x = x * d + algebraMap K A c) {f g : MvPowerSeries (Fin 2) K} {N : ℕ}
    (hf : ∀ ν, coeff ν f ≠ 0 → ν 0 < N ∧ ν 1 < N) (hg : ∀ ν, coeff ν g ≠ 0 → ν 0 < N ∧ ν 1 < N) :
    (∑ i ∈ range N, ∑ j ∈ range N, coeff (single 0 i + single 1 j) f • (x ^ i * d ^ j)) *
        (∑ k ∈ range N, ∑ l ∈ range N, coeff (single 0 k + single 1 l) g • (x ^ k * d ^ l)) =
      ∑ m ∈ range (2 * N), ∑ n ∈ range (2 * N),
        coeff (single 0 m + single 1 n) (weylMul c f g) • (x ^ m * d ^ n) := by
  have ha (i j : ℕ) (h : N ≤ i ∨ N ≤ j) := coeff_single_add_single_eq_zero hf h
  have hb (k l : ℕ) (h : N ≤ k ∨ N ≤ l) := coeff_single_add_single_eq_zero hg h
  -- `T s i J k l` is the part of `(f_{iJ} x^i ∂^J) (g_{kl} x^k ∂^l)` with `s` contractions.
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → ℕ → A, ∀ s i J k l, T s i J k l =
      (coeff (single 0 i + single 1 J) f * coeff (single 0 k + single 1 l) g *
        (((J.choose s * k.choose s * s ! : ℕ) : K) * c ^ s)) •
          (x ^ (i + (k - s)) * d ^ (J - s + l)) :=
    ⟨_, fun _ _ _ _ _ ↦ rfl⟩
  calc _ = ∑ i ∈ range N, ∑ J ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N, ∑ s ∈ range N,
          T s i J k l := by
        simp only [sum_mul]
        simp only [mul_sum]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun J hJ ↦ sum_congr rfl fun k _ ↦
          sum_congr rfl fun l _ ↦ ?_
        rw [smul_mul_smul_comm, pow_mul_pow_mul_pow_mul_pow_eq_sum hdx (mem_range.1 hJ), smul_sum]
        simp only [smul_smul, hT]
    -- Move the sum over the number `s` of contractions to the outside.
    _ = ∑ i ∈ range N, ∑ J ∈ range N, ∑ s ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
          T s i J k l :=
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
          (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    _ = ∑ s ∈ range N, ∑ i ∈ range N, ∑ J ∈ range N, ∑ k ∈ range N, ∑ l ∈ range N,
          T s i J k l := (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
    _ = ∑ s ∈ range N, ∑ m ∈ range (2 * N), ∑ n ∈ range (2 * N), ∑ i ∈ range (m + 1),
          ∑ j ∈ range (n + 1), T s i (j + s) (m - i + s) (n - j) :=
        sum_congr rfl fun s _ ↦ sum_range_four_eq_sum_range_two_mul s fun i J k l h ↦ by
          rw [hT]
          rcases h with h | h | h | h | h | h
          · simp [ha i J (.inl h)]
          · simp [ha i J (.inr h)]
          · simp [hb k l (.inl h)]
          · simp [hb k l (.inr h)]
          · simp [Nat.choose_eq_zero_of_lt h]
          · simp [Nat.choose_eq_zero_of_lt h]
    _ = ∑ m ∈ range (2 * N), ∑ n ∈ range (2 * N), ∑ s ∈ range N, ∑ i ∈ range (m + 1),
          ∑ j ∈ range (n + 1), T s i (j + s) (m - i + s) (n - j) :=
        sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm)
    _ = _ := by
        refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
        have h0 : (single 0 m + single 1 n : Fin 2 →₀ ℕ) 0 = m := by simp
        have h1 : (single 0 m + single 1 n : Fin 2 →₀ ℕ) 1 = n := by simp
        rw [coeff_weylMul_eq_sum_range hf, h0, h1, sum_smul]
        refine sum_congr rfl fun s _ ↦ ?_
        simp only [weylMulTerm, sum_smul]
        refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
        rw [mem_range] at hi hj
        rw [hT, show i + (m - i + s - s) = m by omega, show j + s - s + (n - j) = n by omega]

end Algebraic

section Analytic

variable {K : Type*} [NormedCommRing K] [IsUltrametricDist K] {f g : MvPowerSeries (Fin 2) K}

/-- The total degree of the exponent `single 0 i + single 1 j` is `i + j`. -/
private theorem degree_single_add_single (i j : ℕ) :
    (single 0 i + single 1 j : Fin 2 →₀ ℕ).degree = i + j := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]

variable [NormOneClass K] (p : ℕ) [Fact p.Prime] {c : K}

/-- **The basic estimate.** Over a normed commutative ring with an ultrametric norm and
`‖1‖ = 1`, if both coefficient arrays are bounded by `C η^{|ν|}`, then the
`s`-th term of the coefficient of `x^m ∂^n` is bounded by `C² ‖s! c^s‖ η^{2s} η^{m+n}`: each of
its summands is a product of two coefficients of total degree `m + n + 2s` with an integer
multiple of `s! c^s`. -/
theorem norm_weylMulTerm_le {η C : ℝ}
    (hfg : ∀ ν : Fin 2 →₀ ℕ, ‖coeff ν f‖ ≤ C * η ^ ν.degree ∧ ‖coeff ν g‖ ≤ C * η ^ ν.degree)
    (m n s : ℕ) :
    ‖weylMulTerm c f g m n s‖ ≤ C ^ 2 * (‖(s ! : K) * c ^ s‖ * (η ^ 2) ^ s) * η ^ (m + n) := by
  obtain ⟨hC, hη | rfl⟩ := nonneg_and_nonneg_or_eq_zero_of_norm_coeff_le fun ν ↦ (hfg ν).1
  swap
  · -- If `C = 0`, both arrays vanish.
    have h0 (ν : Fin 2 →₀ ℕ) : coeff ν f = 0 ∧ coeff ν g = 0 := by simpa using hfg ν
    simp [weylMulTerm, h0]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ ?_
  rw [mem_range, Nat.lt_succ_iff] at hi hj
  have hint : ‖(((j + s).choose s * (m - i + s).choose s : ℕ) : K)‖ ≤ 1 :=
    IsUltrametricDist.norm_natCast_le_one K _
  have hdeg : i + (j + s) + (m - i + s + (n - j)) = 2 * s + (m + n) := by omega
  rw [Nat.cast_mul (_ * _), mul_assoc (((_ * _ : ℕ)) : K)]
  refine (norm_mul_le _ _).trans <| (mul_le_mul (norm_mul_le _ _) (norm_mul_le _ _) (norm_nonneg _)
    (by positivity)).trans ?_
  calc ‖coeff (single 0 i + single 1 (j + s)) f‖ *
        ‖coeff (single 0 (m - i + s) + single 1 (n - j)) g‖ *
        (‖(((j + s).choose s * (m - i + s).choose s : ℕ) : K)‖ * ‖(s ! : K) * c ^ s‖)
      ≤ (C * η ^ (i + (j + s))) * (C * η ^ (m - i + s + (n - j))) *
          (1 * ‖(s ! : K) * c ^ s‖) := by
        gcongr
        · have h := (hfg (single 0 i + single 1 (j + s))).1
          rwa [degree_single_add_single] at h
        · have h := (hfg (single 0 (m - i + s) + single 1 (n - j))).2
          rwa [degree_single_add_single] at h
    _ = C ^ 2 * ‖(s ! : K) * c ^ s‖ * η ^ (i + (j + s) + (m - i + s + (n - j))) := by ring
    _ = C ^ 2 * (‖(s ! : K) * c ^ s‖ * (η ^ 2) ^ s) * η ^ (m + n) := by rw [hdeg]; ring

/-- **The coefficient bound of a product** (Kedlaya, Proposition 4.1.3). Over a normed commutative
ring with an ultrametric norm and `‖1‖ = 1`, if both coefficient arrays are bounded by
`C η^{|ν|}` and `‖s! c^s‖ η^{2s} ≤ M` for every `s`, then the coefficients of `weylMul c f g`
are bounded by `C² M η^{|ν|}`: the product keeps the decay rate `η`. When `p` is prime,
`‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹` and `0 ≤ η < 1`, such an `M` exists, because `‖s! c^s‖ η^{2s} → 0`
(`TauCeti.tendsto_norm_factorial_mul_pow_mul_pow`). -/
theorem norm_coeff_weylMul_le {η C M : ℝ}
    (hfg : ∀ ν : Fin 2 →₀ ℕ, ‖coeff ν f‖ ≤ C * η ^ ν.degree ∧ ‖coeff ν g‖ ≤ C * η ^ ν.degree)
    (hM : ∀ s : ℕ, ‖(s ! : K) * c ^ s‖ * (η ^ 2) ^ s ≤ M) (ν : Fin 2 →₀ ℕ) :
    ‖coeff ν (weylMul c f g)‖ ≤ C ^ 2 * M * η ^ ν.degree := by
  obtain ⟨hC, hη | rfl⟩ := nonneg_and_nonneg_or_eq_zero_of_norm_coeff_le fun ν ↦ (hfg ν).1
  swap
  · -- If `C = 0`, both arrays vanish.
    have h0 (ν : Fin 2 →₀ ℕ) : coeff ν f = 0 ∧ coeff ν g = 0 := by simpa using hfg ν
    simp [weylMulTerm, h0]
  have hM0 : 0 ≤ M :=
    (by positivity : (0 : ℝ) ≤ ‖((0 ! : ℕ) : K) * c ^ 0‖ * (η ^ 2) ^ 0).trans (hM 0)
  rw [coeff_weylMul, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun s ↦ ?_
  refine (norm_weylMulTerm_le hfg _ _ s).trans ?_
  gcongr
  exact hM s

/-- **`weylMul` preserves overconvergence** (Kedlaya, Proposition 4.1.3). Let `K` be a normed
commutative ring with an ultrametric norm and `‖1‖ = 1`, and `p` a prime. If
`‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹` and `f`, `g` are overconvergent coefficient arrays, then so is the array
`weylMul c f g`. This bound needs no completeness of `K`; when `K` is complete, the series
`∑' s, weylMulTerm c f g m n s` defining its coefficients also converge
(`TauCeti.Dagger.summable_weylMulTerm`). -/
theorem weylMul_mem_washnitzerAlgebra (hc : ‖c‖ ^ (p - 1) ≤ ‖(p : K)‖⁻¹)
    (hf : f ∈ washnitzerAlgebra (Fin 2) K) (hg : g ∈ washnitzerAlgebra (Fin 2) K) :
    weylMul c f g ∈ washnitzerAlgebra (Fin 2) K := by
  obtain ⟨η, hη0, hη1, C, hfg⟩ := exists_norm_coeff_le_of_mem_washnitzerAlgebra hf hg
  have hη2 : |η ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hη0.le hη1 two_ne_zero
  -- `‖s! c^s‖ η^{2s}` tends to zero, so it is bounded by some `M`.
  obtain ⟨M, hM⟩ := (tendsto_norm_factorial_mul_pow_mul_pow p hc hη2).bddAbove_range
  refine mem_washnitzerAlgebra_iff_norm_coeff_le.2 ⟨η⁻¹, one_lt_inv₀ hη0 |>.2 hη1, C ^ 2 * M,
    fun ν ↦ ?_⟩
  rw [inv_pow, inv_inv]
  exact norm_coeff_weylMul_le hfg (fun s ↦ hM ⟨s, rfl⟩) ν

variable [CompleteSpace K]

/-- **The coefficients of a product of overconvergent operators converge** (Kedlaya,
Proposition 4.1.3). Let `K` be a complete normed commutative ring with an ultrametric norm and
`‖1‖ = 1`, and `p` a prime. If `‖c‖ ^ (p - 1) ≤ ‖p‖⁻¹`, for instance `c = π⁻¹` with
`π ^ (p - 1) = -p`, and `f`, `g` are overconvergent coefficient arrays, then for every `m` and
`n` the series `∑_s weylMulTerm c f g m n s` defining the coefficient of `x^m ∂^n` in
`weylMul c f g` converges. -/
theorem summable_weylMulTerm (hc : ‖c‖ ^ (p - 1) ≤ ‖(p : K)‖⁻¹)
    (hf : f ∈ washnitzerAlgebra (Fin 2) K) (hg : g ∈ washnitzerAlgebra (Fin 2) K) (m n : ℕ) :
    Summable (weylMulTerm c f g m n) := by
  obtain ⟨η, hη0, hη1, C, hfg⟩ := exists_norm_coeff_le_of_mem_washnitzerAlgebra hf hg
  have hη2 : |η ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hη0.le hη1 two_ne_zero
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (norm_weylMulTerm_le hfg m n) ?_
  simpa using ((tendsto_norm_factorial_mul_pow_mul_pow p hc hη2).const_mul (C ^ 2)).mul_const
    (η ^ (m + n))

end Analytic

/-- **Kedlaya's overconvergent product.** Let `K` be a normed field with an ultrametric norm, `p`
a prime, and `π ∈ K` with `π ^ (p - 1) = -p`, the normalisation of Dwork's `π`. For the
commutation constant `c = π⁻¹`, the array `weylMul π⁻¹ f g` of two overconvergent coefficient
arrays is overconvergent. This needs no completeness of `K`; when `K` is complete, the series
defining its coefficients converge (`TauCeti.Dagger.summable_weylMulTerm`). -/
theorem weylMul_inv_mem_washnitzerAlgebra {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] {f g : MvPowerSeries (Fin 2) K} {π : K} (hπ : π ^ (p - 1) = -p)
    (hf : f ∈ washnitzerAlgebra (Fin 2) K) (hg : g ∈ washnitzerAlgebra (Fin 2) K) :
    weylMul π⁻¹ f g ∈ washnitzerAlgebra (Fin 2) K :=
  weylMul_mem_washnitzerAlgebra p (by rw [norm_inv, inv_pow, ← norm_pow, hπ, norm_neg]) hf hg

end TauCeti.Dagger

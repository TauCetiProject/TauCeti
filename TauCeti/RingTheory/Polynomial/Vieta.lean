/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Vieta's formulas for indexed families of roots

Mathlib reads the coefficients of a product of linear factors off the elementary symmetric
functions of the multiset of its roots (`Multiset.prod_X_sub_C_coeff`). Here the roots are a
family `x : σ → S` indexed by a finite type and the elementary symmetric functions are the
values of `MvPolynomial.esymm`: the `k`-th elementary symmetric polynomial at `x` is `(-1) ^ k`
times the coefficient of `∏ i, (X - C (x i))` in degree `card σ - k`.

Over a domain, a monic polynomial whose degree is the size of a finite set `s` and whose
roots, with multiplicity, are the values of `x` on `s` is the product
`∏ i ∈ s, (X - C (x i))`. When `s` is all of a finite type `σ` this is the product above, so the
same formula computes its coefficients.

## Main results

* `MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C`: the elementary symmetric polynomials at `x`
  are the signed coefficients of `∏ i, (X - C (x i))`.
* `MvPolynomial.prod_X_sub_C_coeff`: over `R[Xⱼ : j ∈ σ]`, the coefficient of `T^k` in
  `∏ⱼ (T - Xⱼ)` is `(-1)^(|σ| - k) e_{|σ| - k}`; its constant coefficient is `(-1)^|σ| ∏ⱼ Xⱼ`
  (`MvPolynomial.prod_X_sub_C_coeff_zero`).
* `Polynomial.eq_prod_X_sub_C_of_monic_of_roots_eq`: a monic polynomial whose roots are listed by
  `x` on a finite set `s` is the product of the linear factors `X - C (x i)` over `s`.
* `Polynomial.eq_prod_X_sub_C_of_monic_of_isRoot`: the same when the values of `x` on `s` are
  distinct roots, as many as the degree.
* `Polynomial.coeff_reverse_eq_esymm_roots_of_card`: for a polynomial with as many roots as its
  degree, the coefficient `a_k` of `X^(n-k)`, extended by `0` for `k > n`, is
  `a₀ (-1)ᵏ e_k(roots)`.

Evaluated at a point `v`, the product `P(v) = ∏_{w ∈ s} (v - w)` of a multiset `s` of `m` elements
is `vᵐ + ∑_{j=1}^{m} (-1)ʲ e_j(s) v^(m-j)`, its derivative is
`P'(v) = ∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u)`, and at a root `v ∈ s` this is
`P'(v) = ∏_{w ∈ s ∖ v} (v - w)`. Two further identities express a combination of the coefficients
of `P` with the weights `(-1)^(j-1) v^(m-j)` through `P(v)` and the Lagrange products
`∏_{u ∈ s ∖ w} (v - u)`, the first being Euler's identity
`∑ (-1)^(j-1) j e_j(s) v^(m-j) = v P'(v) - m P(v)`. This is how first-order equations for the
coefficients of `P` become equations for `P` along a curve, and, at a root, for its simple roots.

* `Multiset.prod_map_sub_eq_pow_add_sum_esymm`: `∏_{w ∈ s} (v - w) = vᵐ + ∑ (-1)ʲ e_j(s) v^(m-j)`.
* `Multiset.pow_add_sum_eq_prod_map_sub`: if `c_j = e_j(s)` for `1 ≤ j ≤ m`, then
  `vᵐ + ∑ (-1)ʲ c_j v^(m-j) = ∏_{w ∈ s} (v - w)`.
* `Multiset.prod_map_sub_eq_zero_iff`: over a domain, `v` is a root of `∏_{w ∈ s} (W - w)` exactly
  when `v ∈ s`.
* `Multiset.mem_of_pow_add_sum_eq_zero`: over a domain, a root of `Wᵐ + ∑ (-1)ʲ c_j W^(m-j)` with
  `c_j = e_j(s)` lies in `s`.
* `Multiset.eq_zero_of_mem_of_forall_esymm_eq_zero`: over a reduced ring, a multiset whose
  elementary symmetric functions of positive degree vanish consists of zeros.
* `Multiset.eval_derivative_prod_X_sub_C_eq_sum_esymm`: the derivative of the polynomial
  `∏_{w ∈ s} (X - w)` at `v` is `m v^(m-1) + ∑ (-1)ʲ (m - j) e_j(s) v^(m-j-1)`.
* `Multiset.sum_map_prod_map_sub_erase_eq_sum_esymm`: the derivative in product form,
  `∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u) = m v^(m-1) + ∑ (-1)ʲ (m - j) e_j(s) v^(m-j-1)`.
* `Multiset.prod_map_sub_erase_eq_sum_esymm`: the derivative at a root,
  `∏_{w ∈ s ∖ v} (v - w) = m v^(m-1) + ∑ (-1)ʲ (m - j) e_j(s) v^(m-j-1)`.
* `Multiset.mul_pow_add_sum_eq_prod_map_sub_erase`: the same with `c_j = e_j(s)`,
  `m v^(m-1) + ∑ (-1)ʲ (m - j) c_j v^(m-j-1) = ∏_{w ∈ s ∖ v} (v - w)`.
* `Multiset.sum_map_prod_map_sub_erase_of_mem`: at a root, the two forms of the derivative agree,
  `∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u) = ∏_{u ∈ s ∖ v} (v - u)`.
* `Multiset.prod_map_sub_erase_ne_zero`: it is nonzero at a simple root of a multiset over a
  domain.
* `Multiset.sum_mul_esymm_eq_mul_sum_sub_mul_prod`: Euler's identity,
  `∑ (-1)^(j-1) v^(m-j) j e_j(s) = v P'(v) - m P(v)`.
* `Multiset.sum_mul_sum_map_mul_esymm_erase_eq_sum_map`: for any weights `f`,
  `∑ (-1)^(j-1) v^(m-j) ∑_{w ∈ s} f(w) e_{j-1}(s ∖ w) = ∑_{w ∈ s} f(w) ∏_{u ∈ s ∖ w} (v - u)`.
* `Multiset.sum_map_mul_prod_map_sub_erase`: at a root `v ∈ s`, such a weighted sum is
  `f(v) ∏_{u ∈ s ∖ v} (v - u)`.

The weighted sums `∑_{w ∈ s} f(w) e_k(s ∖ w)` change in a simple way when an element `a` is
adjoined to `s`: the new term `f(a) e_k(s)` appears, and every old term gains
`a f(w) e_{k-1}(s ∖ w)` (`Multiset.sum_map_mul_esymm_erase_cons`).

The same sums for the values `a(i)` of a multiset `s` of indices, counted with multiplicity and not
necessarily distinct, appear when the elementary symmetric functions of a family of functions are
differentiated:

* `Multiset.sum_map_mul_esymm_map_erase`: Euler's identity
  `∑_{i ∈ s} a(i) e_k(a(s ∖ i)) = (k + 1) e_{k+1}(a(s))`.
* `Multiset.eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero`: if `a` is injective on `s`,
  the triangular system `∑_{i ∈ s} e_j(a(s ∖ i)) f(i) = 0`, `0 ≤ j < card s`, has only the zero
  solution in a vector space over a field of characteristic zero, repeated indices included.
-/

public section

namespace MvPolynomial

variable {σ R S : Type*} [Fintype σ] [CommSemiring R] [CommRing S] [Algebra R S]

/-- **Vieta's formulas for an indexed family of roots**: the `k`-th elementary symmetric
polynomial, evaluated at `x : σ → S`, is `(-1) ^ k` times the coefficient of the monic polynomial
`∏ i, (X - C (x i))` in degree `card σ - k`. -/
theorem aeval_esymm_eq_coeff_prod_X_sub_C (x : σ → S) {k : ℕ} (hk : k ≤ Fintype.card σ) :
    aeval x (esymm σ R k) =
      (-1) ^ k * (∏ i, (Polynomial.X - Polynomial.C (x i))).coeff (Fintype.card σ - k) := by
  rw [aeval_esymm_eq_multiset_esymm, Finset.prod_eq_multiset_prod,
    ← Function.comp_def (fun t => Polynomial.X - Polynomial.C t) x, ← Multiset.map_map,
    Multiset.prod_X_sub_C_coeff _ (by simp)]
  simp [Nat.sub_sub_self hk]

end MvPolynomial

namespace MvPolynomial

variable (R σ : Type*) [CommRing R] [Fintype σ]

/-- **Vieta's formulas** for `MvPolynomial`: for `k ≤ |σ|`, the coefficient of `T^k` in
`∏ⱼ (T - Xⱼ)` is `(-1)^(|σ| - k) e_{|σ| - k}`. -/
theorem prod_X_sub_C_coeff {k : ℕ} (hk : k ≤ Fintype.card σ) :
    (∏ j : σ, (Polynomial.X - Polynomial.C (X j : MvPolynomial σ R))).coeff k =
      (-1) ^ (Fintype.card σ - k) * esymm σ R (Fintype.card σ - k) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (X : σ → MvPolynomial σ R)) (k := k) (by simpa using hk)
  rw [Multiset.map_map, Function.comp_def, Multiset.card_map, ← Finset.card_def,
    Finset.card_univ] at h
  rw [esymm_eq_multiset_esymm, Finset.prod_eq_multiset_prod, ← h]

/-- The constant coefficient of `∏ⱼ (T - Xⱼ)` is `(-1)^|σ| ∏ⱼ Xⱼ`. -/
theorem prod_X_sub_C_coeff_zero :
    (∏ j : σ, (Polynomial.X - Polynomial.C (X j : MvPolynomial σ R))).coeff 0 =
      (-1) ^ Fintype.card σ * ∏ j : σ, X j := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp [Finset.prod_neg]

end MvPolynomial

namespace Polynomial

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- A monic polynomial of degree `s.card` whose roots, with multiplicity, are listed by `x` on the
finite set `s` is the product of the linear factors `X - C (x i)` over `s`. -/
theorem eq_prod_X_sub_C_of_monic_of_roots_eq {f : R[X]} {s : Finset σ} {x : σ → R}
    (hf : f.Monic) (hdeg : f.natDegree = s.card) (hroots : f.roots = s.val.map x) :
    f = ∏ i ∈ s, (X - C (x i)) := by
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf (by simp [hroots, hdeg]), hroots,
    Multiset.map_map, Function.comp_def, Finset.prod_map_val]

/-- A monic polynomial of degree `s.card` with `s.card` distinct roots, listed by `x` on the finite
set `s`, is the product of the linear factors `X - C (x i)` over `s`. -/
theorem eq_prod_X_sub_C_of_monic_of_isRoot {f : R[X]} {s : Finset σ} {x : σ → R}
    (hf : f.Monic) (hdeg : f.natDegree = s.card) (hx : Set.InjOn x s)
    (hroot : ∀ i ∈ s, f.IsRoot (x i)) : f = ∏ i ∈ s, (X - C (x i)) := by
  refine eq_prod_X_sub_C_of_monic_of_roots_eq hf hdeg (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · refine (Multiset.le_iff_subset (s.nodup.map_on hx)).mpr fun y hy ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
    exact (mem_roots hf.ne_zero).mpr (hroot i hi)
  · simpa [hdeg] using card_roots' f

/-- **Vieta's formulas, indexed from the leading term.** If `p = a₀ Xⁿ + a₁ Xⁿ⁻¹ + ⋯ + aₙ` has
`n` roots with multiplicity, then for every `k` the coefficient `a_k = p.reverse.coeff k` (which is
`0` for `k > n`) is `a₀ * (-1) ^ k * e_k(roots p)`. -/
theorem coeff_reverse_eq_esymm_roots_of_card {p : R[X]}
    (hroots : Multiset.card p.roots = p.natDegree) (k : ℕ) :
    p.reverse.coeff k = p.leadingCoeff * (-1) ^ k * p.roots.esymm k := by
  rw [coeff_reverse]
  rcases le_or_gt k p.natDegree with hk | hk
  · rw [revAt_le hk, coeff_eq_esymm_roots_of_card hroots (Nat.sub_le _ _), Nat.sub_sub_self hk]
  · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt hk,
      Multiset.esymm_of_card_lt (hroots ▸ hk), mul_zero]

end Polynomial

namespace Multiset

variable {R : Type*} [CommRing R] {s : Multiset R} {v : R} {m : ℕ}

/-- A sum over `1 ≤ j ≤ m` as a sum over `0 ≤ i < m` of the shifted terms. -/
private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i ∈ Finset.range m, f (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]

/-- **Vieta's formula, evaluated.** `∏_{w ∈ s} (v - w) = ∑_{i=0}^{m} (-1)ⁱ eᵢ(s) v^(m-i)`, where
`m` is the cardinality of `s`. -/
theorem prod_map_sub_eq_sum_esymm (s : Multiset R) (v : R) :
    (s.map fun w ↦ v - w).prod =
      ∑ i ∈ Finset.range (card s + 1), (-1) ^ i * s.esymm i * v ^ (card s - i) := by
  have h := congrArg (Polynomial.eval v) (prod_X_sub_X_eq_sum_esymm s)
  simp only [Polynomial.eval_multiset_prod, map_map, Function.comp_def, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Vieta's formula, evaluated**, with the leading term separated:
`∏_{w ∈ s} (v - w) = vᵐ + ∑_{j=1}^{m} (-1)ʲ e_j(s) v^(m-j)` for a multiset of `m` elements. -/
theorem prod_map_sub_eq_pow_add_sum_esymm (hs : card s = m) (v : R) :
    (s.map fun w ↦ v - w).prod =
      v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * v ^ (m - j) := by
  rw [prod_map_sub_eq_sum_esymm, hs, Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
  simp [add_comm]

/-- If `c_j = e_j(s)` for `1 ≤ j ≤ m`, where `s` has `m` elements, then
`vᵐ + ∑_{j=1}^{m} (-1)ʲ c_j v^(m-j) = ∏_{w ∈ s} (v - w)`: a polynomial whose coefficients are
the elementary symmetric functions of `s` is the product of its linear factors. -/
theorem pow_add_sum_eq_prod_map_sub (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j) (v : R) :
    v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * v ^ (m - j) = (s.map fun w ↦ v - w).prod := by
  rw [prod_map_sub_eq_pow_add_sum_esymm hs]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj])

/-- Over a domain, `v` is a root of `∏_{w ∈ s} (W - w)` exactly when `v ∈ s`. -/
theorem prod_map_sub_eq_zero_iff [IsDomain R] : (s.map fun w ↦ v - w).prod = 0 ↔ v ∈ s := by
  simp [prod_eq_zero_iff, sub_eq_zero]

/-- Over a domain, a root `v` of `Wᵐ + ∑_{j=1}^{m} (-1)ʲ c_j W^(m-j)`, where `c_j = e_j(s)` for
`1 ≤ j ≤ m` and `s` has `m` elements, lies in `s`. -/
theorem mem_of_pow_add_sum_eq_zero [IsDomain R] (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j)
    (h : v ^ m + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * v ^ (m - j) = 0) : v ∈ s := by
  rw [pow_add_sum_eq_prod_map_sub hs hc] at h
  exact prod_map_sub_eq_zero_iff.1 h

/-- Over a reduced ring, if the elementary symmetric functions of positive degree of `s` vanish,
then every element of `s` is `0`: it is a root of `∏_{w ∈ s} (W - w) = Wᵐ`. -/
theorem eq_zero_of_mem_of_forall_esymm_eq_zero [IsReduced R] (h : ∀ j, j ≠ 0 → s.esymm j = 0)
    (hv : v ∈ s) : v = 0 := by
  have hP := prod_map_sub_eq_pow_add_sum_esymm (s := s) rfl v
  rw [prod_eq_zero (mem_map.2 ⟨v, hv, sub_self v⟩), Finset.sum_eq_zero fun j hj ↦ by
    rw [h j (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1), mul_zero, zero_mul],
    add_zero] at hP
  exact IsNilpotent.eq_zero ⟨_, hP.symm⟩

/-- The derivative of `∏_{w ∈ s} (W - w)` at `W = v`, read off the coefficients
`(-1)ʲ e_j(s)` of the product. -/
theorem eval_derivative_prod_X_sub_C_eq_sum_esymm (hs : card s = m) (v : R) :
    Polynomial.eval v (Polynomial.derivative (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod) =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [prod_X_sub_X_eq_sum_esymm s, hs]
  simp only [Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_neg, Polynomial.derivative_one, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.eval_finsetSum, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero]
  rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
  rw [esymm_zero]
  rw [add_comm]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [DecidableEq R]

/-- **The derivative at a root.** If `v ∈ s` and `s` has `m` elements, the derivative
`m v^(m-1) + ∑_{j=1}^{m} (-1)ʲ (m - j) e_j(s) v^(m-j-1)` of `∏_{w ∈ s} (W - w)` at `W = v` is
`∏_{w ∈ s ∖ v} (v - w)`. -/
theorem prod_map_sub_erase_eq_sum_esymm (hs : card s = m) (hv : v ∈ s) :
    ((s.erase v).map fun w ↦ v - w).prod =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [← Polynomial.eval_multiset_prod_X_sub_C_derivative hv,
    eval_derivative_prod_X_sub_C_eq_sum_esymm hs]

/-- If `c_j = e_j(s)` for `1 ≤ j ≤ m`, where `s` has `m` elements, and `v ∈ s`, the derivative
`m v^(m-1) + ∑_{j=1}^{m} (-1)ʲ (m - j) c_j v^(m-j-1)` of `Wᵐ + ∑_{j=1}^{m} (-1)ʲ c_j W^(m-j)` at
`W = v` is `∏_{w ∈ s ∖ v} (v - w)`. -/
theorem mul_pow_add_sum_eq_prod_map_sub_erase (hs : card s = m) {c : ℕ → R}
    (hc : ∀ j ∈ Finset.Icc 1 m, c j = s.esymm j) (hv : v ∈ s) :
    m * v ^ (m - 1) + ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * c j * ((m - j : ℕ) * v ^ (m - j - 1)) =
      ((s.erase v).map fun w ↦ v - w).prod := by
  rw [prod_map_sub_erase_eq_sum_esymm hs hv]
  exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj])

/-- **The derivative at any point.** If `s` has `m` elements, the derivative
`∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u)` of `∏_{w ∈ s} (W - w)` at `W = v` is
`m v^(m-1) + ∑_{j=1}^{m} (-1)ʲ (m - j) e_j(s) v^(m-j-1)`. -/
theorem sum_map_prod_map_sub_erase_eq_sum_esymm (hs : card s = m) (v : R) :
    (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum =
      m * v ^ (m - 1) +
        ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1)) := by
  rw [← eval_derivative_prod_X_sub_C_eq_sum_esymm hs, Polynomial.derivative_prod]
  simp [Polynomial.eval_multisetSum, Polynomial.eval_multiset_prod]

/-- At a simple root `v` of `∏_{w ∈ s} (W - w)`, over a domain, the derivative
`∏_{w ∈ s ∖ v} (v - w)` is nonzero. -/
theorem prod_map_sub_erase_ne_zero [IsDomain R] (hv : s.count v = 1) :
    ((s.erase v).map fun w ↦ v - w).prod ≠ 0 := by
  have hnot : v ∉ s.erase v := by
    rw [← count_eq_zero, count_erase_self, hv]
  refine prod_ne_zero fun h ↦ ?_
  obtain ⟨w, hw, hw0⟩ := mem_map.1 h
  rw [sub_eq_zero] at hw0
  subst hw0
  exact hnot hw

/-- At a root `v ∈ s`, a weighted sum `∑_{w ∈ s} f(w) ∏_{u ∈ s ∖ w} (v - u)` of the Lagrange
products reduces to its terms with `w = v`: every other product contains the factor `v - v`. -/
theorem sum_map_mul_prod_map_sub_erase (f : R → R) (hv : v ∈ s) :
    (s.map fun w ↦ f w * ((s.erase w).map fun u ↦ v - u).prod).sum =
      f v * ((s.erase v).map fun u ↦ v - u).prod := by
  rw [← sum_map_erase hv, add_eq_left]
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨w, hw, rfl⟩ := mem_map.1 hx
  -- `v` still lies in `s ∖ w`: either `w ≠ v`, or `w = v` occurs twice in `s`.
  have hvw : v ∈ s.erase w := by
    by_cases h : w = v
    · subst h
      exact hw
    · exact (mem_erase_of_ne (Ne.symm h)).2 hv
  rw [prod_eq_zero (mem_map.2 ⟨v, hvw, sub_self v⟩), mul_zero]

/-- **The derivative at a root, as a sum.** At a root `v ∈ s`, the derivative
`∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u)` of `∏_{w ∈ s} (W - w)` is `∏_{u ∈ s ∖ v} (v - u)`. -/
theorem sum_map_prod_map_sub_erase_of_mem (hv : v ∈ s) :
    (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum =
      ((s.erase v).map fun u ↦ v - u).prod := by
  simpa using sum_map_mul_prod_map_sub_erase (fun _ ↦ (1 : R)) hv

/-- **Euler's identity.** If `s` has `m` elements, then for every `v`,
`∑_{j=1}^{m} (-1)^(j-1) v^(m-j) j e_j(s) = v P'(v) - m P(v)`, where `P = ∏_{w ∈ s} (W - w)`, so
that `P(v) = ∏_{w ∈ s} (v - w)` and `P'(v) = ∑_{w ∈ s} ∏_{u ∈ s ∖ w} (v - u)`. -/
theorem sum_mul_esymm_eq_mul_sum_sub_mul_prod (hs : card s = m) (v : R) :
    ∑ j ∈ Finset.Icc 1 m, (-1) ^ (j - 1) * v ^ (m - j) * (j * s.esymm j) =
      v * (s.map fun w ↦ ((s.erase w).map fun u ↦ v - u).prod).sum -
        m * (s.map fun w ↦ v - w).prod := by
  rw [sum_map_prod_map_sub_erase_eq_sum_esymm hs, prod_map_sub_eq_pow_add_sum_esymm hs, mul_add,
    Finset.mul_sum, mul_add, Finset.mul_sum]
  -- `v · (m - j) v^(m-j-1) = (m - j) v^(m-j)`, and the terms with `m` cancel.
  have hterm : ∀ j ∈ Finset.Icc 1 m, v * ((-1) ^ j * s.esymm j * ((m - j : ℕ) * v ^ (m - j - 1))) =
      m * ((-1) ^ j * s.esymm j * v ^ (m - j)) -
        (-1) ^ (j - 1) * v ^ (m - j) * (j * s.esymm j) * (-1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsign : ((-1 : R) ^ j) = (-1) ^ (j - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel hj.1]
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have hpow : v * v ^ (m - j - 1) = v ^ (m - j) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - j)]
      rw [Nat.cast_sub hj.2, hsign]
      linear_combination ((-1) ^ (j - 1) * (-1) * s.esymm j * (m - j)) * hpow
    · have hjm : j = m := le_antisymm hj.2 hjm
      subst hjm
      rw [Nat.sub_self, hsign]
      simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hm : v * ((m : R) * v ^ (m - 1)) = m * v ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm]
  linear_combination -hm

/-- For any weights `f` and any `v`, with `s` of `m` elements,
`∑_{j=1}^{m} (-1)^(j-1) v^(m-j) ∑_{w ∈ s} f(w) e_{j-1}(s ∖ w)` is the weighted sum
`∑_{w ∈ s} f(w) ∏_{u ∈ s ∖ w} (v - u)` of the Lagrange products, each expanded by Vieta's
formula. -/
theorem sum_mul_sum_map_mul_esymm_erase_eq_sum_map (hs : card s = m) (f : R → R) (v : R) :
    ∑ j ∈ Finset.Icc 1 m, (-1) ^ (j - 1) * v ^ (m - j) *
        (s.map fun w ↦ f w * (s.erase w).esymm (j - 1)).sum =
      (s.map fun w ↦ f w * ((s.erase w).map fun u ↦ v - u).prod).sum := by
  simp_rw [← sum_map_mul_left]
  rw [← sum_map_sum]
  refine congrArg sum (map_congr rfl fun w hw ↦ ?_)
  have hm : 1 ≤ m := hs ▸ card_pos_iff_exists_mem.2 ⟨w, hw⟩
  have hcard : card (s.erase w) = m - 1 := by
    rw [card_erase_of_mem hw, hs, Nat.pred_eq_sub_one]
  rw [prod_map_sub_eq_sum_esymm, hcard, Nat.sub_add_cancel hm, Finset.mul_sum,
    sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub, add_comm 1 i]
  ring

end Multiset

namespace Multiset

variable {R : Type*} [CommSemiring R] [DecidableEq R]

/-- **Adjoining an element to the weighted sums of the erased elementary symmetric functions.**
For any weights `f`,
`∑_{w ∈ a :: s} f(w) e_{k+1}((a :: s) ∖ w) = f(a) e_{k+1}(s) + ∑_{w ∈ s} f(w) e_{k+1}(s ∖ w) +
a ∑_{w ∈ s} f(w) e_k(s ∖ w)`. -/
theorem sum_map_mul_esymm_erase_cons (f : R → R) (a : R) (s : Multiset R) (k : ℕ) :
    ((a ::ₘ s).map fun w ↦ f w * ((a ::ₘ s).erase w).esymm (k + 1)).sum =
      f a * s.esymm (k + 1) + (s.map fun w ↦ f w * (s.erase w).esymm (k + 1)).sum +
        a * (s.map fun w ↦ f w * (s.erase w).esymm k).sum := by
  -- for `w ∈ s`, erasing `w` from `a :: s` keeps `a`, so `esymm_cons` splits off `a`
  have h : (s.map fun w ↦ f w * ((a ::ₘ s).erase w).esymm (k + 1)) =
      s.map fun w ↦ f w * (s.erase w).esymm (k + 1) + a * (f w * (s.erase w).esymm k) :=
    map_congr rfl fun w hw ↦ by rw [erase_cons_tail_of_mem hw, Multiset.esymm_cons]; ring
  rw [map_cons, sum_cons, erase_cons_head, h, sum_map_add, sum_map_mul_left, add_assoc]

end Multiset

/-! ### Multisets of indexed values -/

namespace Multiset

open Polynomial

variable {ι : Type*} [DecidableEq ι]

/-- **Euler's identity for indexed values.** For a multiset `s` of indices and values `a : ι → R`,
`∑_{i ∈ s} a(i) e_k(a(s ∖ i)) = (k + 1) e_{k+1}(a(s))`. Indices are counted with multiplicity, and
the values need not be distinct. -/
theorem sum_map_mul_esymm_map_erase {R : Type*} [CommSemiring R] (s : Multiset ι) (a : ι → R)
    (k : ℕ) :
    (s.map fun i ↦ a i * ((s.erase i).map a).esymm k).sum = (k + 1) * (s.map a).esymm (k + 1) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => rw [map_zero, map_zero, sum_zero, esymm_of_card_lt (by simp), mul_zero]
  | cons i₁ t ih =>
    -- erasing `i ∈ t` from `i₁ :: t` keeps `i₁`
    have h (k : ℕ) : (t.map fun i ↦ a i * (((i₁ ::ₘ t).erase i).map a).esymm k) =
        t.map fun i ↦ a i * (a i₁ ::ₘ (t.erase i).map a).esymm k :=
      map_congr rfl fun i hi ↦ by rw [erase_cons_tail_of_mem hi, map_cons]
    rw [map_cons, sum_cons, erase_cons_head, h, map_cons]
    cases k with
    | zero =>
      have := ih 0
      simp only [esymm_zero, mul_one, zero_add] at this ⊢
      rw [this, Multiset.esymm_cons, esymm_zero]
      ring
    | succ k =>
      have hs : (t.map fun i ↦ a i * (a i₁ ::ₘ (t.erase i).map a).esymm (k + 1)) =
          t.map fun i ↦ a i * ((t.erase i).map a).esymm (k + 1) +
            a i₁ * (a i * ((t.erase i).map a).esymm k) :=
        map_congr rfl fun i _ ↦ by rw [Multiset.esymm_cons]; ring
      rw [hs, sum_map_add, sum_map_mul_left, ih (k + 1), ih k, Multiset.esymm_cons]
      push_cast
      ring

/-- **A triangular system with repeated roots.** Let `s` be a multiset of indices with
`card s = m`, let `a : ι → K` be injective on `s`, and let `f : ι → M` take values in a vector
space over a field of characteristic zero. If

`∑_{i ∈ s} e_j(a(s ∖ i)) f(i) = 0`  for `0 ≤ j < m`,

the sums running over `s` with multiplicity, then `f` vanishes on `s`.

The `m` sums are the coefficients of the polynomial `∑_{i ∈ s} f(i) ∏_{u ∈ s ∖ i} (X - a(u))`,
expanded by Vieta's formula. An index `i₀` of multiplicity `k` in `s` is a root of multiplicity
`k - 1` of the product for `i = i₀` and of multiplicity `k` of the others, so the derivative of
order `k - 1` at `a(i₀)` isolates `k f(i₀)` times a nonzero factor. When the values `a(i)` are the
branches of a multiset of roots, this says that the first-order equations satisfied by the
elementary symmetric functions of the roots determine the derivatives of the branches, even when
the branches are multiple. -/
theorem eq_zero_of_forall_sum_map_esymm_map_erase_smul_eq_zero {K M : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module K M] {s : Multiset ι} {a : ι → K}
    (ha : Set.InjOn a {i | i ∈ s}) {f : ι → M}
    (h : ∀ j < card s, (s.map fun i ↦ ((s.erase i).map a).esymm j • f i).sum = 0) {i₀ : ι}
    (hi₀ : i₀ ∈ s) : f i₀ = 0 := by
  classical
  set k := s.count i₀ with hk
  have hk0 : 0 < k := count_pos.2 hi₀
  set P : ι → K[X] := fun i ↦ (((s.erase i).map a).map fun t ↦ X - C t).prod with hP
  -- the value `a i₀` counts in `a(t)` as often as `i₀` in `t`, for `t` inside `s`
  have hcount (t : Multiset ι) (ht : ∀ u ∈ t, u ∈ s) : (t.map a).count (a i₀) = t.count i₀ := by
    rw [count_map, count_eq_card_filter_eq]
    exact congrArg card (filter_congr fun u hu ↦ ⟨fun h ↦ ha hi₀ (ht u hu) h, fun h ↦ h ▸ rfl⟩)
  have hmult (i : ι) : (P i).rootMultiplicity (a i₀) = (s.erase i).count i₀ := by
    rw [← count_roots, hP, roots_multiset_prod_X_sub_C,
      hcount _ fun u hu ↦ mem_of_mem_erase hu]
  have hzero (i : ι) (hne : i ≠ i₀) : (derivative^[k - 1] (P i)).eval (a i₀) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity
      (by rw [hmult, count_erase_of_ne hne.symm]; omega)
  have hP0 : P i₀ ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t).ne_zero
  have hne : (derivative^[k - 1] (P i₀)).eval (a i₀) ≠ 0 := by
    have h1 : (P i₀).rootMultiplicity (a i₀) = k - 1 := by rw [hmult, count_erase_self]
    rw [← h1, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero _ hP0)
  -- Vieta's formula expands the evaluated derivative of `P i` in the `e_j(a(s ∖ i))`
  set c : ℕ → K := fun j ↦
    (-1) ^ j * (derivative^[k - 1] (X ^ (card s - 1 - j) : K[X])).eval (a i₀) with hc
  have hL (i : ι) (hi : i ∈ s) : (derivative^[k - 1] (P i)).eval (a i₀) =
      ∑ j ∈ Finset.range (card s), c j * ((s.erase i).map a).esymm j := by
    have hcard : card ((s.erase i).map a) + 1 = card s := by
      rw [card_map, card_erase_add_one hi]
    simp only [hP]
    rw [prod_X_sub_X_eq_sum_esymm, hcard, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : ((-1 : K[X]) ^ j * (C (((s.erase i).map a).esymm j) *
        X ^ (card ((s.erase i).map a) - j))) =
        ((-1) ^ j * ((s.erase i).map a).esymm j) • (X ^ (card s - 1 - j) : K[X]) := by
      rw [smul_eq_C_mul, ← hcard, Nat.add_sub_cancel]
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [hpow, iterate_derivative_smul, eval_smul, smul_eq_mul, hc]
    ring
  have hsum : (s.map fun i ↦ (derivative^[k - 1] (P i)).eval (a i₀) • f i).sum = 0 := by
    rw [map_congr rfl fun i hi ↦ by rw [hL i hi, Finset.sum_smul], sum_map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' := congrArg (c j • ·) (h j (Finset.mem_range.1 hj))
    simpa only [Multiset.smul_sum, Multiset.map_map, Function.comp_def, smul_zero, mul_smul]
      using hj'
  rw [sum_map_eq_nsmul_single i₀ fun i hne _ ↦ by rw [hzero i hne, zero_smul], ← hk,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_eq_zero] at hsum
  exact hsum.resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hk0.ne') hne)

end Multiset

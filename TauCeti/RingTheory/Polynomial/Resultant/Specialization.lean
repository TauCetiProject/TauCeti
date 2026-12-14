/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Vanishing of resultants under specialization

For polynomials `f` and `g` over a commutative ring `A`, of degrees at most `m` and `n` with
`m + n ≥ 1`, and a ring homomorphism `φ : A →+* K` into an algebraically closed field,
`φ (Res_{m,n}(f, g)) = 0` exactly when either the coefficients of `f` at `m` and of `g` at `n`
both vanish under `φ`, or the specialized polynomials `f.map φ` and `g.map φ` have a common root
in `K`. At the actual degrees `m = deg f` and `n = deg g` the two coefficients are the leading
coefficients. This is the form in which resultants eliminate a variable: with `φ` the evaluation
of the remaining variables at a point, it is the extension theorem for two polynomials.

## Main results

* `Polynomial.resultant_eq_zero_iff_of_isAlgClosed`: over an algebraically closed field,
  `Res_{m,n}(f, g) = 0` if and only if `f.coeff m = g.coeff n = 0` or `f` and `g` have a common
  root.
* `Polynomial.map_resultant_eq_zero_iff`: the same criterion after a specialization
  `φ : A →+* K` into an algebraically closed field.
* `MvPolynomial.eval_resultant_finSuccEquiv_eq_zero_iff`: the extension theorem. For
  multivariate polynomials `f`, `g` over an algebraically closed field, viewed as polynomials in
  the variable `x₀` by `MvPolynomial.finSuccEquiv`, one of them of positive degree in `x₀`, their
  resultant in `x₀` vanishes at a point `c` exactly when both leading coefficients in `x₀` vanish
  at `c` or `f` and `g` have a common zero `(a, c)`.

The formal degrees matter in two ways. Without `deg f ≤ m` the criterion fails, because
`Res_{m,n}` only reads the coefficients of `f` up to index `m`. And at `m = n = 0` the resultant
is `1`, while both coefficients at `0` may vanish.

For a field and equal formal degrees this is the criterion for binary forms,
`MvPolynomial.IsHomogeneous.binaryResultant_eq_zero_iff`, through
`Polynomial.binaryResultant_homogenize`: the common zero at infinity is the vanishing of both
coefficients at the formal degrees.

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Springer, 2015,
  Chapter 3, §6, Proposition 6, p. 167, and Corollary 7, p. 168.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field, for `deg f ≤ m` and `deg g ≤ n` with `m + n ≥ 1`, the
resultant `Res_{m,n}(f, g)` vanishes if and only if the coefficients of `f` at `m` and of `g` at
`n` both vanish, or `f` and `g` have a common root. -/
theorem resultant_eq_zero_iff_of_isAlgClosed {f g : K[X]} {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : 0 < m ∨ 0 < n) :
    resultant f g m n = 0 ↔
      (f.coeff m = 0 ∧ g.coeff n = 0) ∨ ∃ a : K, f.eval a = 0 ∧ g.eval a = 0 := by
  wlog hfm : f.coeff m ≠ 0 generalizing f g m n
  · rw [not_not] at hfm
    by_cases hgn : g.coeff n = 0
    · -- Both coefficients vanish: the resultant is `0` because one of the formal degrees is
      -- positive and exceeds the actual degree, or the polynomial is `0`.
      refine iff_of_true ?_ (Or.inl ⟨hfm, hgn⟩)
      obtain rfl | hm := Nat.eq_zero_or_pos m
      · have hn : n ≠ 0 := by lia
        rw [resultant_zero_left_deg, hfm, zero_pow hn]
      obtain rfl | hn := Nat.eq_zero_or_pos n
      · rw [resultant_zero_right_deg, hgn, zero_pow hm.ne']
      refine resultant_eq_zero_of_lt_lt _ _ _ _ (lt_of_le_of_ne hf fun h ↦ ?_)
        (lt_of_le_of_ne hg fun h ↦ ?_)
      · rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at hfm
        simp [hfm] at h
        lia
      · rw [← h, coeff_natDegree, leadingCoeff_eq_zero] at hgn
        simp [hgn] at h
        lia
    · rw [resultant_comm, mul_eq_zero, this hg hf hmn.symm hgn]
      simp [hfm, and_comm]
  -- Now `f` has degree exactly `m`, and `Res_{m,n}` is a nonzero multiple of the resultant at the
  -- actual degrees, whose vanishing is the existence of a common root.
  have hdeg : f.natDegree = m := le_antisymm hf (le_natDegree_of_ne_zero hfm)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hfm
  have hres : resultant f g m n = f.coeff m ^ (n - g.natDegree) * resultant f g := by
    conv_lhs => rw [← Nat.add_sub_cancel' hg]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hdeg]
  rw [hres, mul_eq_zero, resultant_eq_zero_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  simp [hfm, hf0]

/-- **Resultants under specialization.** For `f, g` over a commutative ring `A` with
`deg f ≤ m` and `deg g ≤ n`, `m + n ≥ 1`, and a ring homomorphism `φ : A →+* K` into an
algebraically closed field, `φ (Res_{m,n}(f, g)) = 0` if and only if the coefficients of `f` at
`m` and of `g` at `n` both vanish under `φ`, or the specialized polynomials have a common root in
`K`. -/
theorem map_resultant_eq_zero_iff {A : Type*} [CommRing A] (φ : A →+* K) {f g : A[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hmn : 0 < m ∨ 0 < n) :
    φ (resultant f g m n) = 0 ↔
      (φ (f.coeff m) = 0 ∧ φ (g.coeff n) = 0) ∨
        ∃ a : K, (f.map φ).eval a = 0 ∧ (g.map φ).eval a = 0 := by
  rw [← resultant_map_map, resultant_eq_zero_iff_of_isAlgClosed (natDegree_map_le.trans hf)
    (natDegree_map_le.trans hg) hmn, coeff_map, coeff_map]

end Polynomial

namespace MvPolynomial

open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- **The extension theorem for two polynomials.** Over an algebraically closed field, view
`f, g ∈ K[x₀, …, xₙ]` as polynomials in `x₀` by `MvPolynomial.finSuccEquiv`, and suppose one of
them has positive degree in `x₀`. Their resultant in `x₀` vanishes at `c ∈ Kⁿ` if and only if
both leading coefficients in `x₀` vanish at `c`, or `f` and `g` have a common zero `(a, c)`. -/
theorem eval_resultant_finSuccEquiv_eq_zero_iff {f g : MvPolynomial (Fin (n + 1)) K}
    (hfg : 0 < f.degreeOf 0 ∨ 0 < g.degreeOf 0) (c : Fin n → K) :
    eval c (resultant (finSuccEquiv K n f) (finSuccEquiv K n g)) = 0 ↔
      (eval c (finSuccEquiv K n f).leadingCoeff = 0 ∧
          eval c (finSuccEquiv K n g).leadingCoeff = 0) ∨
        ∃ a : K, eval (Fin.cons a c) f = 0 ∧ eval (Fin.cons a c) g = 0 := by
  rw [map_resultant_eq_zero_iff (eval c) le_rfl le_rfl (by simpa [natDegree_finSuccEquiv])]
  simp [eval_eq_eval_mv_eval']

end MvPolynomial

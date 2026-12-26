/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPolynomial.Line.Derivation
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv

/-!
# Hasse derivatives as Taylor coefficients

The Taylor coefficients of a multivariate polynomial are its Hasse derivatives: for the Taylor
shift `MvPolynomial.taylor a`, `[Y^d] P(a + Y) = (∂^d P)(a)`, so that
`P(a + y) = ∑_d (∂^d P)(a) y^d`. Comparing Taylor coefficients of a product gives the Leibniz
rule for Hasse derivatives.

Grouping the generic expansion `P(x + v) = ∑_d (∂^d P)(x) v^d` by the degree in `v` gives the
Taylor forms of `P`: the Taylor form of order `s`, `MvPolynomial.taylorForm P s`, is a form of
degree `s` in the direction `v` whose coefficients `∂^d P` are polynomials in the point `x` of
degree at most `deg P - s`. At a point `p` and a direction `v` it is the coefficient of `t ^ s` in
the restriction `P(p + t v)` of `P` to the line through `p` in the direction `v`, so this
restriction vanishes exactly when all Taylor forms vanish at `(p, v)`. The form of order `0` is
`P`, the form of order `1` is the differential `∑ᵢ ∂ᵢP vᵢ`, and twice the form of order `2` is
the Hessian form `∑ₐ,ᵦ vₐ ∂ₐ∂ᵦP vᵦ`; in general `(s + 1)` times the form of order `s + 1` is
`∑ᵢ vᵢ` times the form of order `s` of `∂ᵢP`, by Euler's identity. These forms describe the lines
contained in a hypersurface: in Guth's and Katz's work on lines in zero sets of polynomials in
three variables, over an infinite field a line through `p` in the direction `v` lies in `Z(P)`
exactly when all Taylor forms vanish at `(p, v)`; this follows from
`MvPolynomial.line_subset_zeroLocus_iff` together with
`MvPolynomial.aeval_C_add_C_mul_X_eq_zero_iff_forall_taylorForm`.

## Main results

* `MvPolynomial.coeff_taylor_X_map_C`, `MvPolynomial.coeff_taylor`: the Taylor coefficients of
  `P` at the generic point and at a point `a` are the Hasse derivatives `∂^d P` and their values
  `(∂^d P)(a)`.
* `MvPolynomial.eval_add_eq_finsum_hasseDeriv`: the finite Taylor expansion
  `P(a + y) = ∑_d (∂^d P)(a) y^d`.
* `MvPolynomial.hasseDeriv_mul`: the Leibniz rule `∂^d (P Q) = ∑_{a + b = d} ∂^a P · ∂^b Q`.
* `MvPolynomial.hasseDeriv_add_single_mul_toMvPolynomial`: the Leibniz rule for a product
  `f · p(Xᵢ)` in separated variables, `∂^(d + l eᵢ) (f · p(Xᵢ)) = ∂^d f · (Dˡ p)(Xᵢ)` when
  neither `f` nor `d` involves `Xᵢ`.
* `MvPolynomial.coeff_taylorForm`, `MvPolynomial.totalDegree_coeff_taylorForm_le`: the
  coefficients of the Taylor form of order `s` are the Hasse derivatives `∂^d P` with `|d| = s`,
  of total degree at most `deg P - s`; and `MvPolynomial.taylorForm_eq_zero_of_totalDegree_lt`.
* `MvPolynomial.taylorForm_zero_left`, `MvPolynomial.taylorForm_add`,
  `MvPolynomial.taylorForm_smul`, `MvPolynomial.taylorForm_sum`, `MvPolynomial.taylorForm_neg`,
  `MvPolynomial.taylorForm_sub`: the Taylor form of a fixed order is linear in `P`.
* `MvPolynomial.taylorForm_zero`, `MvPolynomial.taylorForm_one`,
  `MvPolynomial.two_smul_taylorForm_two`, `MvPolynomial.succ_smul_taylorForm_succ`: the forms of
  order `0`, `1` and `2`, and the recursion through partial derivatives.
* `MvPolynomial.eval₂_taylorForm`,
  `MvPolynomial.aeval_C_add_C_mul_X_eq_zero_iff_forall_taylorForm`: the Taylor forms at `(p, v)`
  are the coefficients of the restriction `P(p + t v)`.
* `MvPolynomial.totalDegree_taylor_sub_le`, `MvPolynomial.homogeneousComponent_taylor_sub`: the
  difference `P(X + h) - P(X)` of a polynomial of degree at most `m + 1` has degree at most `m`,
  and its component of degree `m` is the derivative in the direction `h` of the component of degree
  `m + 1` of `P`.

## References

* L. Guth and N. H. Katz, *On the Erdős distinct distances problem in the plane*, Ann. of Math.
  181 (2015), 155–190, arXiv:1011.4105, §§3–4: lines in zero sets of polynomials in three
  variables.
* L. Pottmeyer, *Diophantine Approximation*, lecture notes (2022), §2.6, Lemma 2.6.1.
* Mathlib's univariate `Polynomial.taylor_coeff` (`Mathlib/Algebra/Polynomial/Taylor.lean`), the
  one-variable form of `MvPolynomial.coeff_taylor`.
-/

public section

namespace MvPolynomial

variable {R σ : Type*} [CommSemiring R]

/-- The Taylor coefficients of `P` at the generic point are its Hasse derivatives:
`P(X + Y) = ∑_d (∂^d P)(X) Y^d`. -/
theorem coeff_taylor_X_map_C (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (taylor (X : σ → MvPolynomial σ R) (map C P)).coeff d = hasseDeriv d P := by
  classical
  induction P using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [map_C, taylor_C, coeff_C]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [ite_eq_right hd, hasseDeriv_C hd]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [hasseDeriv_mul_X, mul_comm (hasseDeriv d p)]
    simp [mul_add, mul_comm _ (C _), coeff_C_mul, coeff_mul_X', hp]

/-- The Taylor coefficients of `P` at the point `a` are the values of its Hasse derivatives:
`[Y^d] P(a + Y) = (∂^d P)(a)`. -/
theorem coeff_taylor (a : σ → R) (d : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (taylor a P).coeff d = eval a (hasseDeriv d P) := by
  rw [← eval_coeff_taylor_map_C, coeff_taylor_X_map_C]

/-- The Leibniz rule for Hasse derivatives: `∂^d (P Q) = ∑_{a + b = d} ∂^a P · ∂^b Q`. -/
theorem hasseDeriv_mul [DecidableEq σ] (d : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv d (P * Q) =
      ∑ x ∈ Finset.antidiagonal d, hasseDeriv x.1 P * hasseDeriv x.2 Q := by
  simp only [← coeff_taylor_X_map_C, map_mul, coeff_mul]

/-- The Leibniz rule for a product in separated variables: if `f` does not involve `Xᵢ` and `d`
does not differentiate in `Xᵢ`, then `∂^(d + l eᵢ) (f · p(Xᵢ)) = ∂^d f · (Dˡ p)(Xᵢ)`, where `Dˡ` is
the one-variable Hasse derivative. -/
theorem hasseDeriv_add_single_mul_toMvPolynomial {d : σ →₀ ℕ} {i : σ} (hd : d i = 0)
    {f : MvPolynomial σ R} (hf : i ∉ f.vars) (l : ℕ) (p : Polynomial R) :
    hasseDeriv (d + Finsupp.single i l) (f * p.toMvPolynomial i) =
      hasseDeriv d f * (Polynomial.hasseDeriv l p).toMvPolynomial i := by
  classical
  rw [hasseDeriv_mul, Finset.sum_eq_single_of_mem (d, Finsupp.single i l)
    (Finset.mem_antidiagonal.2 rfl), hasseDeriv_single_toMvPolynomial]
  rintro ⟨a, b⟩ hab hne
  rw [Finset.mem_antidiagonal] at hab
  -- A term with `aᵢ ≠ 0` differentiates `f` in `Xᵢ`, and a term with `bⱼ ≠ 0` for some `j ≠ i`
  -- differentiates `p(Xᵢ)` in `Xⱼ`; the remaining term is `(d, l eᵢ)`.
  by_cases ha : a i = 0
  · by_cases hb : ∃ j, j ≠ i ∧ b j ≠ 0
    · obtain ⟨j, hji, hbj⟩ := hb
      rw [hasseDeriv_toMvPolynomial_eq_zero (Ne.symm hji) hbj, mul_zero]
    · push Not at hb
      refine absurd (Prod.ext (Finsupp.ext fun j ↦ ?_) (Finsupp.ext fun j ↦ ?_)) hne <;>
      · have h := DFunLike.congr_fun hab j
        simp only [add_apply, Finsupp.single_apply] at h ⊢
        rcases eq_or_ne j i with rfl | hj
        · simp only [ite_true] at h ⊢
          omega
        · simp only [hj, ite_false] at h ⊢
          have := hb j hj
          omega
  · rw [mem_vars_iff_degreeOf_ne_zero, not_not] at hf
    rw [hasseDeriv_eq_zero_of_degreeOf_lt (d := a) (P := f) (i := i) (by omega), zero_mul]

/-- The finite Taylor expansion with Hasse derivatives: `P(a + y) = ∑_d (∂^d P)(a) y^d`. -/
theorem eval_add_eq_finsum_hasseDeriv (P : MvPolynomial σ R) (a y : σ → R) :
    eval (a + y) P = ∑ᶠ d : σ →₀ ℕ, eval a (hasseDeriv d P) * d.prod fun j k ↦ y j ^ k := by
  rw [add_comm, ← eval_taylor, eval_eq,
    finsum_eq_sum_of_support_subset (s := (taylor a P).support) _ fun d hd ↦ ?_]
  · simp [coeff_taylor, Finsupp.prod]
  · rw [Function.mem_support] at hd
    rw [Finset.mem_coe, mem_support_iff, coeff_taylor]
    exact left_ne_zero_of_mul hd

section TaylorForm

/-- The Taylor form of order `s` of `P`: the coefficient of `t ^ s` in `P(x + t v)`, a form of
degree `s` in the direction variables `v` whose coefficients are polynomials in the point
variables `x`. It is the homogeneous component of degree `s` of the Taylor expansion
`P(x + v) = taylor X (map C P)` of `P` at the generic point. At a point `p` and a direction `v` it
is the coefficient of `t ^ s` in `P(p + t v)` (`MvPolynomial.eval₂_taylorForm`). -/
noncomputable def taylorForm (P : MvPolynomial σ R) (s : ℕ) : MvPolynomial σ (MvPolynomial σ R) :=
  homogeneousComponent s (taylor (X : σ → MvPolynomial σ R) (map C P))

theorem taylorForm_def (P : MvPolynomial σ R) (s : ℕ) :
    taylorForm P s = homogeneousComponent s (taylor (X : σ → MvPolynomial σ R) (map C P)) :=
  (rfl)

/-- The coefficient of `v ^ d` in the Taylor form of order `s` is the Hasse derivative `∂^d P`
when `|d| = s`, and `0` otherwise. -/
@[simp]
theorem coeff_taylorForm (P : MvPolynomial σ R) (s : ℕ) (d : σ →₀ ℕ) :
    (taylorForm P s).coeff d = if d.degree = s then hasseDeriv d P else 0 := by
  rw [taylorForm_def, coeff_homogeneousComponent, coeff_taylor_X_map_C]

/-- The Taylor forms of the zero polynomial vanish. -/
@[simp]
theorem taylorForm_zero_left (s : ℕ) : taylorForm (0 : MvPolynomial σ R) s = 0 := by
  ext1 d
  simp

/-- The Taylor form of a fixed order is additive in the polynomial. -/
@[simp]
theorem taylorForm_add (P Q : MvPolynomial σ R) (s : ℕ) :
    taylorForm (P + Q) s = taylorForm P s + taylorForm Q s := by
  ext1 d
  by_cases h : d.degree = s <;> simp [h]

/-- The Taylor form of a fixed order commutes with scalar multiplication of the polynomial. -/
@[simp]
theorem taylorForm_smul (r : R) (P : MvPolynomial σ R) (s : ℕ) :
    taylorForm (r • P) s = r • taylorForm P s := by
  ext1 d
  by_cases h : d.degree = s <;> simp [h]

/-- The Taylor form of a fixed order commutes with finite sums of polynomials. -/
@[simp]
theorem taylorForm_sum {ι : Type*} (t : Finset ι) (P : ι → MvPolynomial σ R) (s : ℕ) :
    taylorForm (∑ i ∈ t, P i) s = ∑ i ∈ t, taylorForm (P i) s := by
  ext1 d
  by_cases h : d.degree = s <;> simp [h]

/-- The Taylor form of a fixed order commutes with negation of the polynomial. -/
@[simp]
theorem taylorForm_neg {R : Type*} [CommRing R] (P : MvPolynomial σ R) (s : ℕ) :
    taylorForm (-P) s = -taylorForm P s := by
  ext1 d
  by_cases h : d.degree = s <;> simp [h]

/-- The Taylor form of a fixed order is compatible with subtraction of polynomials. -/
@[simp]
theorem taylorForm_sub {R : Type*} [CommRing R] (P Q : MvPolynomial σ R) (s : ℕ) :
    taylorForm (P - Q) s = taylorForm P s - taylorForm Q s := by
  ext1 d
  by_cases h : d.degree = s <;> simp [h]

/-- The Taylor form of order `s` is homogeneous of degree `s` in the direction. -/
theorem isHomogeneous_taylorForm (P : MvPolynomial σ R) (s : ℕ) :
    (taylorForm P s).IsHomogeneous s :=
  homogeneousComponent_isHomogeneous _ _

/-- The coefficients of the Taylor form of order `s`, as polynomials in the point, have total
degree at most `deg P - s`. -/
theorem totalDegree_coeff_taylorForm_le (P : MvPolynomial σ R) (s : ℕ) (d : σ →₀ ℕ) :
    ((taylorForm P s).coeff d).totalDegree ≤ P.totalDegree - s := by
  rw [coeff_taylorForm]
  split_ifs with h
  · exact h ▸ totalDegree_hasseDeriv_le d P
  · simp

/-- The Taylor forms of order above the total degree vanish. -/
theorem taylorForm_eq_zero_of_totalDegree_lt {P : MvPolynomial σ R} {s : ℕ}
    (h : P.totalDegree < s) : taylorForm P s = 0 := by
  ext d
  rw [coeff_taylorForm]
  split_ifs with hd
  · simp [hasseDeriv_eq_zero_of_totalDegree_lt (hd ▸ h)]
  · simp

/-- The Taylor form of order `0` is `P`, constant in the direction. -/
@[simp]
theorem taylorForm_zero (P : MvPolynomial σ R) : taylorForm P 0 = C P := by
  simp [taylorForm_def, homogeneousComponent_zero, ← constantCoeff_eq]

/-- Euler's identity for the Taylor forms: `(s + 1)` times the Taylor form of order `s + 1` of `P`
is `∑ᵢ vᵢ` times the Taylor form of order `s` of `∂ᵢP`. -/
theorem succ_smul_taylorForm_succ [Fintype σ] (P : MvPolynomial σ R) (s : ℕ) :
    (s + 1) • taylorForm P (s + 1) = ∑ i, X i * taylorForm (pderiv i P) s := by
  simp only [taylorForm_def, ← pderiv_map, ← pderiv_taylor, homogeneousComponent_pderiv]
  exact (homogeneousComponent_isHomogeneous _ _).sum_X_mul_pderiv.symm

/-- The Taylor form of order `1` is the differential `∑ᵢ ∂ᵢP vᵢ` of `P`. -/
theorem taylorForm_one [Fintype σ] (P : MvPolynomial σ R) :
    taylorForm P 1 = ∑ i, C (pderiv i P) * X i := by
  simpa [mul_comm] using succ_smul_taylorForm_succ P 0

/-- Twice the Taylor form of order `2` is the Hessian form `∑ₐ,ᵦ vₐ ∂ₐ∂ᵦP vᵦ` of `P`. -/
theorem two_smul_taylorForm_two [Fintype σ] (P : MvPolynomial σ R) :
    2 • taylorForm P 2 = ∑ a, ∑ b, X a * C (pderiv a (pderiv b P)) * X b := by
  have h := succ_smul_taylorForm_succ P 1
  simp only [Nat.reduceAdd, taylorForm_one, Finset.mul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [pderiv_comm]
  ring

/-- Evaluating the coefficients of the Taylor form of order `s` at a point `p` gives the
homogeneous component of degree `s` of the Taylor shift of `P` at `p`. -/
@[simp]
theorem map_eval_taylorForm (P : MvPolynomial σ R) (s : ℕ) (p : σ → R) :
    map (eval p) (taylorForm P s) = homogeneousComponent s (taylor p P) := by
  ext1 d
  rw [coeff_map, taylorForm_def, coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs
  · exact eval_coeff_taylor_map_C P p d
  · exact map_zero _

/-- The Taylor form of order `s` at a point `p` and a direction `v` is the coefficient of `t ^ s`
in the restriction `P(p + t v)` of `P` to the line through `p` in the direction `v`. -/
@[simp]
theorem eval₂_taylorForm (P : MvPolynomial σ R) (s : ℕ) (p v : σ → R) :
    eval₂ (eval p) v (taylorForm P s) =
      (aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) P).coeff s := by
  rw [coeff_aeval_C_add_C_mul_X, ← map_eval_taylorForm, eval_map]

/-- The restriction of `P` to the line through `p` in the direction `v` vanishes exactly when every
Taylor form of `P` vanishes at `(p, v)`. -/
theorem aeval_C_add_C_mul_X_eq_zero_iff_forall_taylorForm (P : MvPolynomial σ R) (p v : σ → R) :
    aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) P = 0 ↔
      ∀ s, eval₂ (eval p) v (taylorForm P s) = 0 := by
  refine ⟨fun h s ↦ ?_, fun h ↦ ?_⟩
  · rw [eval₂_taylorForm, h, Polynomial.coeff_zero]
  · ext s
    simpa [eval₂_taylorForm] using h s

end TaylorForm

/-! ### The first-order Taylor remainder -/

section Remainder

variable {R : Type*} [CommRing R]

/-- A directional derivative of a polynomial of degree at most `n` has monomials of degree at most
`n - 1`. -/
private theorem lineDerivation_mem_restrictSupport (h : σ → R) {p : MvPolynomial σ R}
    {n : ℕ} (hp : ∀ d ∈ p.support, d.degree ≤ n) :
    lineDerivation h p ∈ restrictSupport R {d : σ →₀ ℕ | d.degree + 1 ≤ n} := by
  rw [lineDerivation_apply_of_vars_subset h subset_rfl]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_restrictSupport_iff]
  intro d hd
  rw [Finset.mem_coe, mem_support_iff, coeff_pderiv] at hd
  simpa using hp _ (mem_support_iff.2 (left_ne_zero_of_mul hd))

/-- The case of a monomial of `taylor_sub_sub_lineDerivation_mem_restrictSupport`. -/
private theorem taylor_monomial_sub_sub_mem_restrictSupport (h : σ → R) (s : σ →₀ ℕ)
    (a : R) : ∀ n : ℕ, (∀ d ∈ (monomial s a).support, d.degree ≤ n) →
    taylor h (monomial s a) - monomial s a - lineDerivation h (monomial s a) ∈
      restrictSupport R {d : σ →₀ ℕ | d.degree + 2 ≤ n} := by
  classical
  have hmul {q : MvPolynomial σ R} {k n : ℕ} (i : σ)
      (hq : q ∈ restrictSupport R {d : σ →₀ ℕ | d.degree + k ≤ n}) :
      q * X i ∈ restrictSupport R {d : σ →₀ ℕ | d.degree + k ≤ n + 1} := by
    rw [mem_restrictSupport_iff] at hq ⊢
    intro d hd
    rw [Finset.mem_coe, support_mul_X, Finset.mem_map] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    have := hq hd
    simp at this ⊢
    omega
  refine induction_on_monomial (fun a ↦ by simp) (fun p i ih n hn ↦ ?_) s a
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hn' (d) (hd : d ∈ p.support) : d.degree + 1 ≤ n := by
    have h := hn (d + Finsupp.single i 1) (by simpa [support_mul_X] using hd)
    rwa [map_add, Finsupp.degree_single] at h
  obtain ⟨d, hd⟩ := support_nonempty.2 hp
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left _ _).trans (hn' d hd))
  have hp' : ∀ d ∈ p.support, d.degree ≤ n := fun d hd ↦ Nat.le_of_succ_le_succ (hn' d hd)
  have hr := ih n hp'
  have hD := lineDerivation_mem_restrictSupport h hp'
  have hsplit : taylor h (p * X i) - p * X i - lineDerivation h (p * X i) =
      (taylor h p - p - lineDerivation h p) * X i +
        h i • ((taylor h p - p - lineDerivation h p) + lineDerivation h p) := by
    simp only [map_mul, taylor_X, Derivation.leibniz, lineDerivation_X, smul_eq_mul, smul_eq_C_mul]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ (hmul i hr) (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_))
  · exact restrictSupport_mono R (fun d hd ↦ by simp at hd ⊢; omega) hr
  · exact restrictSupport_mono R (fun d hd ↦ by simp at hd ⊢; omega) hD

/-- The first-order Taylor remainder `p(X + h) - p(X) - ∂_h p` of a polynomial of degree at most `n`
has monomials of degree at most `n - 2`. -/
private theorem taylor_sub_sub_lineDerivation_mem_restrictSupport (h : σ → R)
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.totalDegree ≤ n) :
    taylor h p - p - lineDerivation h p ∈
      restrictSupport R {d : σ →₀ ℕ | d.degree + 2 ≤ n} := by
  conv in taylor h p - p - lineDerivation h p => rw [p.as_sum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs ↦
    taylor_monomial_sub_sub_mem_restrictSupport h s _ n fun d hd ↦ ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  exact (le_totalDegree hs).trans hp

/-- The difference `p(X + h) - p(X)` of a polynomial of degree at most `m + 1` has degree at
most `m`. -/
theorem totalDegree_taylor_sub_le {m : ℕ} {p : MvPolynomial σ R} (hp : p.totalDegree ≤ m + 1)
    (h : σ → R) : (taylor h p - p).totalDegree ≤ m := by
  have hr := taylor_sub_sub_lineDerivation_mem_restrictSupport h hp
  have hD := lineDerivation_mem_restrictSupport h fun d hd ↦ (le_totalDegree hd).trans hp
  have hmem := Submodule.add_mem _
    (restrictSupport_mono R (t := {d | d.degree ≤ m}) (fun d hd ↦ by simp at hd ⊢; omega) hr)
    (restrictSupport_mono R (fun d hd ↦ by simpa using hd) hD)
  rw [sub_add_cancel, mem_restrictSupport_iff] at hmem
  exact Finset.sup_le fun d hd ↦ hmem hd

/-- The component of degree `m` of the difference `p(X + h) - p(X)` of a polynomial of degree at
most `m + 1` is the derivative in the direction `h` of the component of degree `m + 1` of `p`. -/
theorem homogeneousComponent_taylor_sub {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + 1) (h : σ → R) :
    homogeneousComponent m (taylor h p - p) =
      lineDerivation h (homogeneousComponent (m + 1) p) := by
  have hr := taylor_sub_sub_lineDerivation_mem_restrictSupport h hp
  rw [mem_restrictSupport_iff] at hr
  rw [← homogeneousComponent_lineDerivation, ← sub_eq_zero, ← map_sub]
  refine homogeneousComponent_eq_zero' _ _ fun d hd ↦ ?_
  have := hr hd
  rw [Set.mem_ofPred_eq] at this
  omega

end Remainder

end MvPolynomial

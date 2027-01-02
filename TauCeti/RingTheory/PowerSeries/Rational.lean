/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Hadamard
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.LinearRecurrence.ClosedForm
import TauCeti.Algebra.LinearRecurrence.NatShift
import TauCeti.Algebra.Polynomial.CommonXPower
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.LinearRecurrence
import TauCeti.RingTheory.PowerSeries.PolynomialSequence

/-!
# Rational power series

A power series `f` over a commutative ring `R` is *rational* if `f * Q = P` for polynomials `P` and
`Q` such that `Q(0)` is a unit, that is, if `f` is the expansion of a fraction `P / Q` whose
denominator is invertible as a power series. Over a field the condition on `Q` is `Q(0) ≠ 0`, and
it can be weakened to `Q ≠ 0`.

Rationality can be read off the coefficients `aₙ` of `f` in two ways. The series is rational exactly
when `(aₙ)` satisfies a linear recurrence with constant coefficients, and exactly when its shifts
`∑ₙ aₙ₊ₘ Xⁿ`, for `m ≥ 0`, span a finitely generated submodule of `R⟦X⟧`. Over a field the latter
says that the shifts span a finite-dimensional space. The shifts of a Hadamard product are the
Hadamard products of the shifts, so the Hadamard product `∑ aₙ bₙ Xⁿ` of two rational series is
rational.

Over a field over which a denominator splits, partial fractions write a rational series as a linear
combination of polynomials and of the series `∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾`.

## Main definitions

* `PowerSeries.IsRational f`: the power series `f` is rational.
* `PowerSeries.rationalSubalgebra R`: the rational power series, as an `R`-subalgebra of `R⟦X⟧`.

## Main results

* `PowerSeries.isRational_iff_exists_isSolution`: a series is rational iff its coefficients solve
  a linear recurrence.
* `PowerSeries.isRational_iff_finite_span_shifts`: a series is rational iff its shifts span a
  finitely generated module.
* `PowerSeries.IsRational.of_mem_of_fg`: every member of a finitely generated submodule of `R⟦X⟧`
  that is stable under the shift is rational.
* `PowerSeries.isRational_mk_coeff_add_iff`: a series is rational iff its `m`-th shift is.
* `PowerSeries.IsRational.isAlgebraic`: over a nontrivial ring, rational series are algebraic over
  the polynomials; if it is a `ℚ`-algebra, `exp` is not rational (`PowerSeries.not_isRational_exp`).
* `PowerSeries.not_isRational_map_catalanSeries`: the Catalan series is not rational over any
  nontrivial commutative ring.
* `PowerSeries.exists_eq_X_pow_mul_and_mul_eq`: over any semiring, a denominator `Q ≠ 0` of a
  rational series is `Xᵏ Q₀` for a denominator `Q₀` with nonzero constant coefficient.
* `PowerSeries.isRational_iff_exists_ne_zero`: over a field, any nonzero denominator is allowed.
* `PowerSeries.isRational_mk_of_sum_coeff_mul_eq_zero`: over a field, if the sequence `(aₙ)`
  satisfies the recurrence read off from a nonzero polynomial, then `∑ aₙ Xⁿ` is rational.
  `PowerSeries.isRational_mk_natCast_of_sum_coeff_mul_eq_zero`: the case of the restriction to `ℕ`
  of a function on `ℤ`.
* `PowerSeries.isRational_mk_of_fwdDiff_iter_eq_zero`: if the iterated forward difference of some
  order with some step `N ≠ 0` of the sequence `(aₙ)` vanishes, then `∑ aₙ Xⁿ` is rational.
* `PowerSeries.IsRational.map`, `PowerSeries.IsRational.rescale`: rationality is preserved by ring
  homomorphisms of the coefficients and by rescaling the variable.
* `PowerSeries.IsRational.hadamard`: the Hadamard product of two rational series is rational.
* `PowerSeries.mem_span_coe_union_mk_choose_of_mul_eq`: over any field, a rational series with a
  nonzero denominator that splits is a linear combination of polynomials and of the series
  `∑ (m + n).choose m cⁿ Xⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.1, Theorem 4.1.1, pp. 464–465 (linear recurrences, and partial fractions over `ℂ`) and
  §4.2, Proposition 4.2.5, p. 471 (Hadamard products).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press,
  2024, §6.1, p. 176 (arbitrary denominators).
* S. K. Lando, *Lectures on Generating Functions*, American Mathematical Society, 2003,
  Theorem 2.4, p. 24 (Hadamard products).
* J. Berstel and C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1, pp. 3–28 (description of such series, in noncommuting
  variables, by finitely generated stable submodules).
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the statement of
  `PowerSeries.isRational_mk_natCast_of_sum_coeff_mul_eq_zero` is adapted from
  `exists_isExpansion_mk_and_isExpansion_negSeries_neg_ratFuncInvX` in
  `EnumerativeCombinatorics/RationalSeries/Reciprocity.lean`.

Stanley proves the closure under Hadamard products over `ℂ`, writing the coefficients as sums of
polynomials times exponentials, which needs the roots of the denominator. The proof here uses
finitely generated submodules stable under the shift instead, as Berstel and Reutenauer do, and
holds over every commutative ring. A submodule of a finitely generated module need not be finitely
generated over such a ring, so the dimension count available over a field is replaced by the
Cayley–Hamilton theorem, in `PowerSeries.IsRational.of_mem_of_fg`.

An earlier formalization, over a field, is B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/DFinite/Rational.lean`: rationality with any
nonzero denominator, the shift criterion, closure under Hadamard products and algebraicity. Here the
coefficients are in a commutative ring, and the shift criterion rests on Cayley–Hamilton.
-/

public section

noncomputable section

open Polynomial
open scoped fwdDiff

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R] {f g : R⟦X⟧}

/-- A power series `f` over a commutative ring is *rational* if `f * Q = P` for polynomials `P` and
`Q` such that the constant coefficient of `Q` is a unit. -/
def IsRational (f : R⟦X⟧) : Prop :=
  ∃ P Q : R[X], IsUnit (Q.coeff 0) ∧ f * (Q : R⟦X⟧) = P

/-- Unfolding `IsRational`: the introduction and elimination rule. -/
theorem isRational_def :
    IsRational f ↔ ∃ P Q : R[X], IsUnit (Q.coeff 0) ∧ f * (Q : R⟦X⟧) = P :=
  Iff.rfl

/-! ### Ring operations -/

/-- Polynomials are rational power series. -/
@[simp]
theorem isRational_coe (p : R[X]) : IsRational (p : R⟦X⟧) :=
  ⟨p, 1, by simp, by simp⟩

/-- Constant power series are rational. -/
@[simp]
theorem isRational_C (c : R) : IsRational (C c : R⟦X⟧) := by
  simpa using isRational_coe (Polynomial.C c)

/-- The zero power series is rational. -/
@[simp]
theorem isRational_zero : IsRational (0 : R⟦X⟧) := by
  simpa using isRational_coe (0 : R[X])

/-- The power series `1` is rational. -/
@[simp]
theorem isRational_one : IsRational (1 : R⟦X⟧) := by
  simpa using isRational_coe (1 : R[X])

/-- The variable `X` is a rational power series. -/
@[simp]
theorem isRational_X : IsRational (X : R⟦X⟧) := by
  simpa using isRational_coe (Polynomial.X : R[X])

/-- The sum of two rational series is rational. -/
theorem IsRational.add (hf : IsRational f) (hg : IsRational g) : IsRational (f + g) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hg
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simpa [mul_coeff_zero] using hQ₁.mul hQ₂, ?_⟩
  simp only [Polynomial.coe_add, Polynomial.coe_mul, ← h₁, ← h₂]
  ring

/-- The product of two rational series is rational. -/
theorem IsRational.mul (hf : IsRational f) (hg : IsRational g) : IsRational (f * g) := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hf
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hg
  refine ⟨P₁ * P₂, Q₁ * Q₂, by simpa [mul_coeff_zero] using hQ₁.mul hQ₂, ?_⟩
  simp only [Polynomial.coe_mul, ← h₁, ← h₂]
  ring

variable (R) in
/-- The rational power series form an `R`-subalgebra of `R⟦X⟧`. -/
def rationalSubalgebra : Subalgebra R R⟦X⟧ where
  carrier := {f | IsRational f}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  algebraMap_mem' c := by simp

/-- Membership in the subalgebra of rational series is rationality. -/
@[simp]
theorem mem_rationalSubalgebra : f ∈ rationalSubalgebra R ↔ IsRational f :=
  Iff.rfl

/-- The negative of a rational series is rational. -/
theorem IsRational.neg (hf : IsRational f) : IsRational (-f) :=
  mem_rationalSubalgebra.1 (neg_mem (mem_rationalSubalgebra.2 hf))

/-- The difference of two rational series is rational. -/
theorem IsRational.sub (hf : IsRational f) (hg : IsRational g) : IsRational (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- The scalar multiples of a rational series are rational. -/
protected theorem IsRational.smul (hf : IsRational f) (c : R) : IsRational (c • f) :=
  mem_rationalSubalgebra.1 (Subalgebra.smul_mem _ (mem_rationalSubalgebra.2 hf) c)

/-- The powers of a rational series are rational. -/
theorem IsRational.pow (hf : IsRational f) (n : ℕ) : IsRational (f ^ n) :=
  mem_rationalSubalgebra.1 (pow_mem (mem_rationalSubalgebra.2 hf) n)

/-- If `f` is rational and `f * g = 1`, then `g` is rational. -/
theorem IsRational.of_mul_eq_one (hf : IsRational f) (h : f * g = 1) : IsRational g := by
  obtain ⟨P, Q, hQ, hP⟩ := hf
  refine ⟨Q, P, ?_, ?_⟩
  · have hu : IsUnit (constantCoeff f) := (IsUnit.of_mul_eq_one g h).map constantCoeff
    have h0 := congrArg constantCoeff hP
    rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe] at h0
    exact h0 ▸ hu.mul hQ
  · rw [← hP, ← mul_assoc, mul_comm g, h, one_mul]

/-- A ring homomorphism of the coefficients maps rational series to rational series. -/
protected theorem IsRational.map {S : Type*} [CommRing S] (φ : R →+* S) (hf : IsRational f) :
    IsRational (PowerSeries.map φ f) := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  refine ⟨P.map φ, Q.map φ, by simpa using hQ.map φ, ?_⟩
  rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, h]

/-- The geometric series `∑ aⁿ Xⁿ = (1 - a X)⁻¹` is rational. -/
@[simp]
theorem isRational_mk_pow (a : R) : IsRational (mk (a ^ ·)) :=
  ⟨1, 1 - Polynomial.C a * Polynomial.X, by simp,
    by simpa using TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one a⟩

/-- If the iterated forward difference of order `k` with step `N ≠ 0` of a sequence `f` vanishes,
then `∑ f(n) Xⁿ` is a rational power series. -/
theorem isRational_mk_of_fwdDiff_iter_eq_zero {f : ℕ → R} {N k : ℕ} (hN : N ≠ 0)
    (hf : Δ_[N]^[k] f = 0) : IsRational (mk f) := by
  obtain ⟨P, -, hP⟩ := (exists_one_sub_X_pow_pow_mul_mk_eq_iff f N k).2 (congrFun hf)
  exact ⟨P, (1 - Polynomial.X ^ N) ^ k, by simp [Polynomial.coeff_zero_eq_eval_zero, hN],
    by rw [Polynomial.coe_one_sub_X_pow_pow, mul_comm, hP]⟩

/-- A rational power series over a nontrivial commutative ring is algebraic over the polynomials:
if `f * Q = P`, then `f` is a root of `Q Y - P`. -/
theorem IsRational.isAlgebraic [Nontrivial R] (hf : IsRational f) : IsAlgebraic R[X] f := by
  obtain ⟨P, Q, hQ, h⟩ := hf
  exact isAlgebraic_of_mul_eq (fun h0 ↦ hQ.ne_zero (by rw [h0, Polynomial.coeff_zero])) h

/-- The exponential series over a nontrivial commutative `ℚ`-algebra is not rational. -/
@[simp]
theorem not_isRational_exp [Nontrivial R] [Algebra ℚ R] : ¬ IsRational (exp R) :=
  fun h ↦ transcendental_exp R h.isAlgebraic

variable (R) in
/-- The Catalan series is not rational over any nontrivial commutative ring. -/
@[simp]
theorem not_isRational_map_catalanSeries [Nontrivial R] :
    ¬ IsRational (map (Nat.castRingHom R) catalanSeries) := by
  intro hR
  -- Reduce modulo a maximal ideal, so that degrees are additive.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨P, Q, hQ₀, h⟩ := hR.map (Ideal.Quotient.mk m)
  rw [← RingHom.comp_apply, ← map_comp, RingHom.eq_natCast' (RingHom.comp _ _)] at h
  have hQ : Q ≠ 0 := fun h0 ↦ hQ₀.ne_zero (by rw [h0, Polynomial.coeff_zero])
  have hrel : Polynomial.X * P ^ 2 + Q ^ 2 = P * Q := by
    apply Polynomial.coe_injective (R ⧸ m)
    push_cast
    rw [← h]
    linear_combination (Q : (R ⧸ m)⟦X⟧) ^ 2 * X_mul_map_catalanSeries_sq_sub_add_one (R ⧸ m)
  have hP : P ≠ 0 := by
    rintro rfl
    simp [hQ] at hrel
  have h₁ : (Polynomial.X * P ^ 2).natDegree = 2 * P.natDegree + 1 := by
    rw [Polynomial.natDegree_X_mul (pow_ne_zero 2 hP), Polynomial.natDegree_pow]
  have h₂ : (Q ^ 2).natDegree = 2 * Q.natDegree := Polynomial.natDegree_pow Q 2
  have h₃ : (P * Q).natDegree = P.natDegree + Q.natDegree := Polynomial.natDegree_mul hP hQ
  rw [← hrel] at h₃
  -- One of `X P²` and `Q²` has larger degree than the other and than `P Q`.
  rcases le_or_gt Q.natDegree P.natDegree with hle | hlt
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)] at h₃
    omega
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)] at h₃
    omega

/-! ### Linear recurrences -/

/-- **Rational series and linear recurrences**: a power series `∑ aₙ Xⁿ` is rational if and only if
the sequence `(aₙ)` solves a linear recurrence `aₙ₊ₖ = ∑_{j < k} cⱼ aₙ₊ⱼ`, for all `n ≥ 0`, with
constant coefficients `cⱼ`. -/
theorem isRational_iff_exists_isSolution :
    IsRational f ↔ ∃ E : LinearRecurrence R, E.IsSolution fun n ↦ coeff n f := by
  constructor
  · rintro ⟨P, Q, ⟨u, hu⟩, h⟩
    obtain ⟨k, hQk, hPk⟩ : ∃ k, Q.natDegree ≤ k ∧ P.natDegree < k :=
      ⟨Q.natDegree + P.natDegree + 1, by omega, by omega⟩
    refine ⟨⟨k, fun j ↦ -(↑u⁻¹ * Q.coeff (k - j))⟩, fun n ↦ ?_⟩
    -- Compare the coefficients of `X ^ (n + k)` in `f * Q = P`.
    have h0 : ∑ j ∈ Finset.range (k + 1), Q.coeff (k - j) * coeff (n + j) f = 0 := by
      have hP : coeff (n + k) (f * (Q : R⟦X⟧)) = 0 := by
        rw [h, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      rw [coeff_mul_coe_eq_sum_coeffZ f hQk, ← Finset.sum_range_reflect] at hP
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hP
      have hj := Finset.mem_range.1 hj
      rw [show ((n + k : ℕ) : ℤ) - (k + 1 - 1 - j : ℕ) = (n + j : ℕ) by omega, coeffZ_natCast,
        mul_comm, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ, Nat.sub_self, ← hu,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ Q.coeff (k - j) * coeff (n + j) f) k] at h0
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_iff_add_eq_zero, ← u.isUnit.mul_right_eq_zero, mul_add, u.mul_inv_cancel_left,
      add_comm, h0]
  · rintro ⟨⟨k, c⟩, hE⟩
    -- The denominator is the reversed characteristic polynomial of the recurrence.
    let Q : R[X] := 1 - ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (k - j : ℕ)
    have hQ : IsUnit (Q.coeff 0) := by
      have (j : Fin k) : 0 ≠ k - (j : ℕ) := by omega
      simp [Q, Polynomial.coeff_X_pow, this]
    obtain ⟨P, -, hP⟩ := exists_degree_lt_coe_eq (f * (Q : R⟦X⟧)) (d₀ := k) fun m hm ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      have hj (j : Fin k) : coeff (n + k) (f * (C (c j) * X ^ (k - j : ℕ))) =
          c j * coeff (n + j) f := by
        rw [mul_left_comm, coeff_C_mul, show n + k = n + j + (k - j) by omega, coeff_mul_X_pow]
      simpa [Q, mul_sub, Finset.mul_sum, hj, sub_eq_zero] using hE n
    exact ⟨P, Q, hQ, hP.symm⟩

/-! ### Shifts -/

/-- For every `m`, the shift `∑ₙ aₙ₊ₘ Xⁿ` of a power series `∑ aₙ Xⁿ` is rational if and only if the
series is. -/
@[simp]
theorem isRational_mk_coeff_add_iff (m : ℕ) :
    IsRational (mk fun n ↦ coeff (n + m) f) ↔ IsRational f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ ?_⟩
  · rw [eq_X_pow_mul_shift_add_trunc m f]
    exact ((isRational_X.pow m).mul h).add (isRational_coe _)
  · obtain ⟨E, hE⟩ := isRational_iff_exists_isSolution.1 hf
    exact isRational_iff_exists_isSolution.2
      ⟨E, fun n ↦ by simpa [add_right_comm] using hE (n + m)⟩

/-- The shifts `∑ₙ aₙ₊ₘ Xⁿ` of a rational series `∑ aₙ Xⁿ` are rational. -/
protected theorem IsRational.mk_coeff_add (hf : IsRational f) (m : ℕ) :
    IsRational (mk fun n ↦ coeff (n + m) f) :=
  (isRational_mk_coeff_add_iff m).2 hf

/-- A power series that lies in a finitely generated submodule `N` of `R⟦X⟧` is rational if `N` is
stable under the shift `∑ aₙ Xⁿ ↦ ∑ aₙ₊₁ Xⁿ`. -/
theorem IsRational.of_mem_of_fg {N : Submodule R R⟦X⟧} (hN : N.FG)
    (hshift : ∀ g ∈ N, (mk fun n ↦ coeff (n + 1) g) ∈ N) (hf : f ∈ N) : IsRational f := by
  have : Module.Finite R N := .of_fg hN
  simp only [← cartier_one_apply] at hshift
  -- By Cayley–Hamilton the shift of `N` is a root of a monic polynomial, and every monic polynomial
  -- is the characteristic polynomial of a recurrence `E`.
  obtain ⟨p, hp, hT⟩ := LinearMap.exists_monic_and_aeval_eq_zero R ((cartier R 1 1).restrict hshift)
  obtain ⟨E, -, rfl⟩ := LinearRecurrence.exists_charPoly_eq_of_monic hp
  refine isRational_iff_exists_isSolution.2
    ⟨E, E.isSolution_iff_aeval_charPoly_apply.2 (funext fun n ↦ ?_)⟩
  rw [Polynomial.aeval_funLeft_succ_apply]
  simpa [aeval_eq_sum_range, Module.End.pow_restrict _ hshift] using
    congrArg (fun U : Module.End R N ↦ coeff n (U ⟨f, hf⟩ : R⟦X⟧)) hT

/-- **Rational series and shifts**: a power series `∑ aₙ Xⁿ` is rational if and only if its shifts
`∑ₙ aₙ₊ₘ Xⁿ`, for `m ≥ 0`, span a finitely generated submodule of `R⟦X⟧`. When `R` is a field this
says that the shifts span a finite-dimensional space. -/
theorem isRational_iff_finite_span_shifts :
    IsRational f ↔ Module.Finite R
      (Submodule.span R (Set.range fun m : ℕ ↦ mk fun n ↦ coeff (n + m) f)) := by
  refine ⟨fun hf ↦ ?_, fun h ↦ .of_mem_of_fg (Module.Finite.iff_fg.1 h)
    (fun a ha ↦ cartier_one_apply 1 a ▸ cartier_one_mem_span_shifts 1 ha) (mem_span_shifts f)⟩
  obtain ⟨E, hE⟩ := isRational_iff_exists_isSolution.1 hf
  -- The first `E.order` shifts span, by the recurrence.
  set s : ℕ → R⟦X⟧ := fun m ↦ mk fun n ↦ coeff (n + m) f
  have hs (m : ℕ) : s m ∈ Submodule.span R (Set.range fun i : Fin E.order ↦ s i) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases lt_or_ge m E.order with hm | hm
      · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
        have hrec : s (m + E.order) = ∑ i, E.coeffs i • s (m + i) := by
          ext n
          simpa [s, add_assoc] using hE (n + m)
        exact hrec ▸ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (ih _ (by omega))
  rw [Module.Finite.iff_fg, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hs))
    (Submodule.span_mono (Set.range_subset_iff.2 fun i ↦ ⟨i, rfl⟩))]
  exact Submodule.fg_span (Set.finite_range _)

/-! ### Hadamard products -/

/-- **Hadamard products of rational series**: the Hadamard product `∑ aₙ bₙ Xⁿ` of two rational
power series `∑ aₙ Xⁿ` and `∑ bₙ Xⁿ` over a commutative ring is rational. -/
protected theorem IsRational.hadamard (hf : IsRational f) (hg : IsRational g) :
    IsRational (hadamard f g) := by
  rw [isRational_iff_finite_span_shifts, Module.Finite.iff_fg] at hf hg
  rw [← hadamardBilin_apply]
  refine .of_mem_of_fg (hf.map₂ hadamardBilin hg) (fun a ha ↦ ?_)
    (Submodule.apply_mem_map₂ hadamardBilin (mem_span_shifts f) (mem_span_shifts g))
  rw [← cartier_one_apply, ← Submodule.mem_comap]
  refine Submodule.map₂_le.2 (fun b hb c hc ↦ ?_) ha
  rw [Submodule.mem_comap, hadamardBilin_apply, cartier_hadamard, ← hadamardBilin_apply]
  exact Submodule.apply_mem_map₂ _ (cartier_one_mem_span_shifts 1 hb)
    (cartier_one_mem_span_shifts 1 hc)

/-- Rescaling the variable of a rational series by any `a`, `a = 0` included, gives a rational
series `f(a X)`. -/
protected theorem IsRational.rescale (a : R) (hf : IsRational f) : IsRational (rescale a f) :=
  mk_pow_hadamard a f ▸ (isRational_mk_pow a).hadamard hf

end CommRing

/-! ### Arbitrary denominators -/

/-- Let `f` be a power series over a semiring with `f * Q = P` for polynomials `P` and `Q ≠ 0`. Then
`Q = Xᵏ Q₀` for some `k` and some polynomial `Q₀` with nonzero constant coefficient such that
`f * Q₀` is again a polynomial. -/
theorem exists_eq_X_pow_mul_and_mul_eq {R : Type*} [Semiring R] {f : R⟦X⟧} {P Q : R[X]}
    (hQ : Q ≠ 0) (h : f * (Q : R⟦X⟧) = P) :
    ∃ (k : ℕ) (Q₀ P₀ : R[X]), Q = Polynomial.X ^ k * Q₀ ∧ Q₀.coeff 0 ≠ 0 ∧
      f * (Q₀ : R⟦X⟧) = P₀ := by
  obtain ⟨k, q, hq, i, hi, h0⟩ := TauCeti.Polynomial.exists_common_X_pow_factor Set.univ
    (fun _ : Unit ↦ Q) ⟨(), Set.mem_univ _, hQ⟩
  have hQ₀ : Q = Polynomial.X ^ k * q i := hq i hi
  rw [hQ₀, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc, ← X_pow_mul,
    mul_assoc] at h
  obtain ⟨P₀, rfl⟩ : Polynomial.X ^ k ∣ P := Polynomial.X_pow_dvd_iff.2 fun j hj ↦ by
    rw [← Polynomial.coeff_coe, ← h, coeff_X_pow_mul', ite_eq_right hj.not_ge]
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at h
  exact ⟨k, q i, P₀, hQ₀, h0, X_pow_mul_cancel h⟩

section Field

variable {K : Type*} [Field K] {f : K⟦X⟧}

/-- **Arbitrary denominators**: over a field, `f` is rational if and only if `f * Q = P` for
polynomials `P` and `Q` with `Q ≠ 0`. -/
theorem isRational_iff_exists_ne_zero :
    IsRational f ↔ ∃ P Q : K[X], Q ≠ 0 ∧ f * (Q : K⟦X⟧) = P := by
  refine ⟨fun ⟨P, Q, hQ, h⟩ ↦ ⟨P, Q, fun h0 ↦ by simp [h0] at hQ, h⟩, fun ⟨P, Q, hQ, h⟩ ↦ ?_⟩
  obtain ⟨-, Q₀, P₀, -, hQ₀, h₀⟩ := exists_eq_X_pow_mul_and_mul_eq hQ h
  exact ⟨P₀, Q₀, hQ₀.isUnit, h₀⟩

/-- If a sequence `a` in a field satisfies the recurrence `∑_{i ≤ d} Qᵢ a(n + d - i) = 0` for all
`n`, for a polynomial `Q ≠ 0` of degree at most `d`, then `∑ a(n) Xⁿ` is rational. The coefficients
`Q₀` and `Q_d` may be zero. -/
theorem isRational_mk_of_sum_coeff_mul_eq_zero {Q : K[X]} {d : ℕ} (hQ : Q.natDegree ≤ d)
    (hQ0 : Q ≠ 0) {a : ℕ → K}
    (ha : ∀ n, ∑ i ∈ Finset.range (d + 1), Q.coeff i * a (n + d - i) = 0) : IsRational (mk a) := by
  obtain ⟨P, -, hP⟩ := (exists_coe_mul_mk_eq_iff hQ a).2 ha
  exact isRational_iff_exists_ne_zero.2 ⟨P, Q, hQ0, by rw [mul_comm, hP]⟩

/-- If `f : ℤ → K` satisfies the recurrence `∑_{i ≤ d} Qᵢ f(n + d - i) = 0` at every natural number
`n`, for a polynomial `Q ≠ 0` of degree at most `d`, then `∑_{n ≥ 0} f(n) Xⁿ` is a rational series.
This is `PowerSeries.isRational_mk_of_sum_coeff_mul_eq_zero` for the restriction of `f` to `ℕ`. -/
theorem isRational_mk_natCast_of_sum_coeff_mul_eq_zero {Q : K[X]} {d : ℕ} (hQ : Q.natDegree ≤ d)
    (hQ0 : Q ≠ 0) {f : ℤ → K}
    (hf : ∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), Q.coeff i * f (n + d - i) = 0) :
    IsRational (mk fun n : ℕ ↦ f n) :=
  isRational_mk_of_sum_coeff_mul_eq_zero hQ hQ0 (TauCeti.sum_coeff_mul_natCast_eq_zero hf)

/-- The inverse of a rational series over a field is rational. This includes the value `f⁻¹ = 0`
for a series `f` with constant coefficient `0`. -/
protected theorem IsRational.inv (hf : IsRational f) : IsRational f⁻¹ := by
  by_cases h : constantCoeff f = 0
  · rw [PowerSeries.inv_eq_zero.2 h]
    exact isRational_zero
  · exact hf.of_mul_eq_one (PowerSeries.mul_inv_cancel f h)

/-! ### Partial fractions -/

/-- **Partial fractions of a rational series.** Let `f` be a power series over a field `K` with
`f * Q = P` for polynomials `P` and `Q ≠ 0`, where `Q` splits over `K`. Then `f` is a `K`-linear
combination of polynomials and of the series `∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾` with
`m : ℕ` and `c : K`. The constant coefficient of `Q` may be zero. -/
theorem mem_span_coe_union_mk_choose_of_mul_eq {P Q : K[X]}
    (hQ : Q ≠ 0) (hs : Q.Splits) (h : f * (Q : K⟦X⟧) = P) :
    f ∈ Submodule.span K (Set.range ((↑) : K[X] → K⟦X⟧) ∪
      Set.range fun x : ℕ × K ↦ mk fun n ↦ ((x.1 + n).choose x.1 : K) * x.2 ^ n) := by
  classical
  obtain ⟨k, Q₀, P₀, rfl, h0, h₀⟩ := exists_eq_X_pow_mul_and_mul_eq hQ h
  have hQ₀ := right_ne_zero_of_mul hQ
  have hs₀ : Q₀.Splits := hs.of_dvd hQ (dvd_mul_left _ _)
  -- `g β` is the inverse of `X - β` for a root `β` of `Q₀`.
  let g : K → K⟦X⟧ := fun β ↦ C (-β⁻¹) * mk (β⁻¹ ^ ·)
  have hg (β) (hβ : β ∈ Q₀.roots.toFinset) :
      g β * algebraMap K[X] K⟦X⟧ (Polynomial.X - Polynomial.C β) = 1 := by
    have hβ0 : β ≠ 0 := by
      rintro rfl
      exact h0 (Q₀.coeff_zero_eq_eval_zero.trans
        (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 hβ)))
    have hgβ : g β = -invUnitsSub (Units.mk0 β hβ0) := by
      ext n
      simp [g, pow_succ]
    rw [hgβ, algebraMap_polynomial_powerSeries, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C, neg_mul, ← mul_neg, neg_sub]
    exact invUnitsSub_mul_sub (Units.mk0 β hβ0)
  obtain ⟨q, r, hr, hq⟩ := Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
    (P₀ * Polynomial.C Q₀.leadingCoeff⁻¹) (fun β _ ↦ Polynomial.monic_X_sub_C β)
    ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
    (fun β ↦ Q₀.rootMultiplicity β) hg
  have hprod : (Q₀ : K⟦X⟧) * ∏ β ∈ Q₀.roots.toFinset, g β ^ Q₀.rootMultiplicity β =
      C Q₀.leadingCoeff := by
    have h : (Q₀ : K⟦X⟧) = C Q₀.leadingCoeff * ∏ β ∈ Q₀.roots.toFinset,
        algebraMap K[X] K⟦X⟧ (Polynomial.X - Polynomial.C β) ^ Q₀.rootMultiplicity β := by
      simp_rw [← map_pow, ← map_prod, ← Polynomial.prod_multiset_root_eq_finset_root,
        algebraMap_polynomial_powerSeries, ← Polynomial.coe_C, ← Polynomial.coe_mul,
        ← hs₀.eq_prod_roots]
    rw [h, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun β hβ ↦ by
      rw [← mul_pow, mul_comm, hg β hβ, one_pow], mul_one]
  have hf : f = algebraMap K[X] K⟦X⟧ (P₀ * Polynomial.C Q₀.leadingCoeff⁻¹) *
      ∏ β ∈ Q₀.roots.toFinset, g β ^ Q₀.rootMultiplicity β := by
    have hC : (C Q₀.leadingCoeff * C Q₀.leadingCoeff⁻¹ : K⟦X⟧) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀), map_one]
    rw [algebraMap_polynomial_powerSeries, Polynomial.coe_mul, Polynomial.coe_C]
    linear_combination (C Q₀.leadingCoeff⁻¹ * ∏ β ∈ Q₀.roots.toFinset,
      g β ^ Q₀.rootMultiplicity β) * h₀ - f * C Q₀.leadingCoeff⁻¹ * hprod - f * hC
  rw [hf, hq]
  refine add_mem (Submodule.subset_span (.inl ⟨q, (algebraMap_polynomial_powerSeries q).symm⟩)) <|
    sum_mem fun β hβ ↦ sum_mem fun j _ ↦ ?_
  obtain ⟨a, ha⟩ : ∃ a, r β j = Polynomial.C a := ⟨_, Polynomial.eq_C_of_degree_le_zero <|
    Nat.WithBot.lt_one_iff_le_zero.1 <| (hr β hβ j).trans_eq (Polynomial.degree_X_sub_C β)⟩
  have hj : algebraMap K[X] K⟦X⟧ (r β j) * g β ^ (j.val + 1) =
      (a * (-β⁻¹) ^ (j.val + 1)) • mk fun n ↦ ((j.val + n).choose j.val : K) * β⁻¹ ^ n := by
    rw [ha, algebraMap_polynomial_powerSeries, Polynomial.coe_C, ← mk_pow_pow_succ,
      smul_eq_C_mul, mul_pow, map_mul, map_pow, mul_assoc]
  rw [hj]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨(j.val, β⁻¹), rfl⟩))

end Field

/-! ### Examples -/

section Examples

/-- Over a field the condition on the denominator is that its constant coefficient is not zero. -/
example {K : Type*} [Field K] (f : K⟦X⟧) :
    IsRational f ↔ ∃ P Q : K[X], Q.coeff 0 ≠ 0 ∧ f * (Q : K⟦X⟧) = P := by
  simp only [isRational_def, isUnit_iff_ne_zero]

/-- Over a field, a series is rational exactly when its shifts span a finite-dimensional space. -/
example {K : Type*} [Field K] (f : K⟦X⟧) : IsRational f ↔ FiniteDimensional K
    (Submodule.span K (Set.range fun m : ℕ ↦ mk fun n ↦ coeff (n + m) f)) :=
  isRational_iff_finite_span_shifts

/-- The denominator `X - X²` of `(1 - X)⁻¹ = X / (X - X²)` vanishes at `0`, but is not zero. -/
example : IsRational (mk 1 : ℚ⟦X⟧) := by
  refine isRational_iff_exists_ne_zero.2 ⟨Polynomial.X, Polynomial.X - Polynomial.X ^ 2,
    fun h ↦ by simpa [Polynomial.coeff_X_pow] using congrArg (fun p : ℚ[X] ↦ p.coeff 1) h, ?_⟩
  have h : ((Polynomial.X - Polynomial.X ^ 2 : ℚ[X]) : ℚ⟦X⟧) = (1 - X) * X := by
    rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X]
    ring
  rw [h, ← mul_assoc, mk_one_mul_one_sub_eq_one, one_mul, Polynomial.coe_X]

/-- Without the condition `Q ≠ 0` every series would be rational. -/
example (f : ℚ⟦X⟧) : ∃ P Q : ℚ[X], f * (Q : ℚ⟦X⟧) = P :=
  ⟨0, 0, by simp⟩

/-- Every shift of `(1 - 2 X)⁻¹ = ∑ 2ⁿ Xⁿ` is a multiple of the series. -/
example (m : ℕ) : (mk fun n ↦ coeff (n + m) (mk ((2 : ℚ) ^ ·))) = (2 : ℚ) ^ m • mk (2 ^ ·) := by
  ext n
  simp [pow_add, mul_comm]

/-- The exponential series is not rational, so its shifts span a space of infinite dimension. -/
example : ¬ FiniteDimensional ℚ
    (Submodule.span ℚ (Set.range fun m : ℕ ↦ mk fun n ↦ coeff (n + m) (exp ℚ))) :=
  fun h ↦ not_isRational_exp (isRational_iff_finite_span_shifts.2 h)

/-- The Hadamard product of `(1 - 2 X)⁻¹` and `(1 - 3 X)⁻¹` is `(1 - 6 X)⁻¹`. -/
example : hadamard (mk ((2 : ℚ) ^ ·)) (mk (3 ^ ·)) = mk (6 ^ ·) := by
  ext n
  rw [coeff_hadamard, coeff_mk, coeff_mk, coeff_mk, ← mul_pow]
  norm_num

/-- The squares of the Fibonacci numbers have the rational generating function
`X (1 - X) / ((1 + X) (1 - 3 X + X²))`. -/
example :
    IsRational (mk fun n ↦ (Nat.fib n : ℚ) ^ 2) ∧
      (mk fun n ↦ (Nat.fib n : ℚ) ^ 2) * ((1 + X) * (1 - 3 * X + X ^ 2)) = X * (1 - X) := by
  have hfib : IsRational (mk fun n ↦ (Nat.fib n : ℚ)) :=
    isRational_iff_exists_isSolution.2 ⟨⟨2, ![1, 1]⟩, fun n ↦ by simp [Nat.fib_add_two]⟩
  refine ⟨by convert hfib.hadamard hfib using 1; ext n; simp [sq], ?_⟩
  set F : ℚ⟦X⟧ := mk fun n ↦ (Nat.fib n : ℚ) ^ 2 with hF
  have h : F * ((1 + X) * (1 - 3 * X + X ^ 2)) =
      F - C 2 * (F * X ^ 1) - C 2 * (F * X ^ 2) + F * X ^ 3 := by
    rw [map_ofNat]
    ring
  rw [h, mul_sub, mul_one, ← sq]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X, coeff_X_pow, hF, coeff_mk]
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | n + 3 =>
    simp [Nat.fib_add_two]
    ring

end Examples

end PowerSeries

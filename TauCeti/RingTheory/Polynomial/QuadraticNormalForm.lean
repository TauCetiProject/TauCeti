/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.LinearCombination

/-!
# Normal forms of polynomials over a monic quadratic

Let `q` be a monic polynomial of degree two over a commutative ring `R`. Every polynomial
`f : R[X]` can be written uniquely as

`f = P(q) + X * Q(q)`

with `P, Q : R[X]`, where `P(q)` is the composition `P.comp q`. In other words `1, X` is a basis
of `R[X]` over the subring `R[q]`. Existence is by induction on `f`, using
`X ^ 2 = q - a X - b` for `q = X ^ 2 + a X + b`; uniqueness compares the leading terms: `P(q)` has
even degree and `X * Q(q)` odd degree, with leading coefficients those of `P` and `Q`.

No separability, irreducibility or characteristic assumption is made: for instance `q = X ^ 2`
over a field of characteristic two is allowed. These normal forms describe the pinched
polynomial algebra `R + q R[X]` of `TauCeti.RingTheory.Polynomial.Pinch`.

## Main results

* `Polynomial.Monic.natDegree_comp`, `Polynomial.Monic.leadingCoeff_comp`: degree and leading
  coefficient of a composition with a monic polynomial.
* `Polynomial.exists_comp_add_X_mul_comp_eq`: existence of the normal form.
* `Polynomial.comp_add_X_mul_comp_injective`: uniqueness of the normal form.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the conductor squares before Proposition 3.2).
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {q : R[X]}

/-- Composition with a monic polynomial multiplies degrees. Unlike `Polynomial.natDegree_comp`,
no assumption on zero divisors of `R` is needed. -/
theorem Monic.natDegree_comp (hq : q.Monic) (P : R[X]) :
    (P.comp q).natDegree = P.natDegree * q.natDegree := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  exact natDegree_comp_eq_of_mul_ne_zero (by simpa [hq.leadingCoeff] using hP)

/-- Composition with a monic polynomial of positive degree keeps the leading coefficient. -/
theorem Monic.leadingCoeff_comp (hq : q.Monic) (hdeg : q.natDegree ≠ 0) (P : R[X]) :
    (P.comp q).leadingCoeff = P.leadingCoeff := by
  rw [Polynomial.leadingCoeff, hq.natDegree_comp, coeff_comp_degree_mul_degree hdeg,
    hq.leadingCoeff, one_pow, mul_one]

/-- For a monic polynomial `q` of positive degree, `P(q) = 0` only for `P = 0`. -/
theorem Monic.comp_eq_zero_iff (hq : q.Monic) (hdeg : q.natDegree ≠ 0) {P : R[X]} :
    P.comp q = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hP
  have := hq.leadingCoeff_comp hdeg P
  rw [h, leadingCoeff_zero, eq_comm, leadingCoeff_eq_zero] at this
  exact hP this

/-- One step of the normal form: multiplying `P(q) + X * Q(q)` by `X` gives the normal form with
coefficients `((X - b) * Q, P - a * Q)`, for `q = X ^ 2 + a X + b`. -/
private theorem X_mul_comp_add_X_mul_comp {a b : R} (hq : q = X ^ 2 + C a * X + C b)
    (P Q : R[X]) :
    X * (P.comp q + X * Q.comp q) = ((X - C b) * Q).comp q + X * (P - C a * Q).comp q := by
  simp only [mul_comp, sub_comp, X_comp, C_comp]
  linear_combination (-Q.comp q) * hq

/-- **Existence of the quadratic normal form.** If `q` is monic of degree two, every polynomial
is `P(q) + X * Q(q)` for some polynomials `P` and `Q`. -/
theorem exists_comp_add_X_mul_comp_eq (hq : q.IsMonicOfDegree 2) (f : R[X]) :
    ∃ P Q : R[X], P.comp q + X * Q.comp q = f := by
  cases subsingleton_or_nontrivial R
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  obtain ⟨a, b, hab⟩ := isMonicOfDegree_two_iff.mp hq
  induction f using Polynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨P, Q, rfl⟩ := hf
    obtain ⟨P', Q', rfl⟩ := hg
    exact ⟨P + P', Q + Q', by simp only [add_comp]; ring⟩
  | monomial n c hf =>
    obtain ⟨P, Q, hPQ⟩ := hf
    refine ⟨_, _, (X_mul_comp_add_X_mul_comp hab P Q).symm.trans ?_⟩
    rw [hPQ, pow_succ]
    ring

/-- The normal form of zero is zero: if `q` is monic of degree two and `P(q) + X * Q(q) = 0`,
then `P = 0` and `Q = 0`. The two summands have degrees of different parity. -/
theorem comp_add_X_mul_comp_eq_zero_iff (hq : q.IsMonicOfDegree 2) {P Q : R[X]} :
    P.comp q + X * Q.comp q = 0 ↔ P = 0 ∧ Q = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hP, hQ⟩ ↦ by simp [hP, hQ]⟩
  have hdeg' : q.natDegree ≠ 0 := by simp [hq.natDegree_eq]
  nontriviality R
  have hQ : Q = 0 := by
    by_contra hQ
    have hQq : Q.comp q ≠ 0 := (hq.monic.comp_eq_zero_iff hdeg').not.mpr hQ
    -- `P(q) = -X * Q(q)` has both even and odd degree.
    have hdegs := congrArg natDegree (eq_neg_of_add_eq_zero_left h)
    rw [natDegree_neg, natDegree_X_mul hQq, hq.monic.natDegree_comp, hq.monic.natDegree_comp,
      hq.natDegree_eq] at hdegs
    omega
  subst hQ
  simpa [hq.monic.comp_eq_zero_iff hdeg'] using h

/-- **Uniqueness of the quadratic normal form.** If `q` is monic of degree two, the map
`(P, Q) ↦ P(q) + X * Q(q)` is injective. -/
theorem comp_add_X_mul_comp_injective (hq : q.IsMonicOfDegree 2) :
    Function.Injective fun PQ : R[X] × R[X] ↦ PQ.1.comp q + X * PQ.2.comp q := by
  rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
  have h0 : (P - P').comp q + X * (Q - Q').comp q = 0 := by
    simp only [sub_comp]
    linear_combination h
  obtain ⟨hP, hQ⟩ := (comp_add_X_mul_comp_eq_zero_iff hq).mp h0
  rw [sub_eq_zero] at hP hQ
  rw [hP, hQ]

end Polynomial

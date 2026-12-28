/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Monic
import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.Regular.SMul
import TauCeti.Logic.Function.Update

/-!
# The difference of two variables is prime

The polynomials divisible by `X i - X j` in `MvPolynomial σ R` are exactly those that vanish on
the diagonal `X i = X j`, that is, those killed by renaming the variable `i` to `j`
(`MvPolynomial.X_sub_X_dvd_iff`). Over a domain that renaming lands in a domain, so for `i ≠ j`
the difference `X i - X j` is prime (`MvPolynomial.prime_X_sub_X`). These differences are the
prime factors of the Vandermonde product, and so of the discriminant of the generic polynomial
written in its roots. Over any commutative ring, differences of distinct variables are regular,
and over any nontrivial one the class of `X i` modulo `X i - X j` is neither zero nor a unit.

## Main results

* `MvPolynomial.mk_rename_update_id`: modulo `X i - X j`, renaming `i` to `j` changes nothing.
* `MvPolynomial.X_sub_X_dvd_iff`: `X i - X j ∣ p` iff `rename (Function.update id i j) p = 0`.
* `MvPolynomial.mk_X_ne_zero`, `MvPolynomial.not_isUnit_mk_X`: modulo `X i - X j`, the class of
  `X i` is neither zero nor a unit.
* `MvPolynomial.X_sub_X_dvd_of_rename_swap`: if `2` is regular in `R`, `X i - X j` divides every
  polynomial that changes sign when `i` and `j` are exchanged.
* `TauCeti.isRegular_X_sub_C_mul_X`, `TauCeti.isRegular_X_sub_X`: for distinct variables and any
  scalar `r`, the elements `X i - r X j` and `X i - X j` are regular.
* `MvPolynomial.prime_X_sub_X`: over a domain, `X i - X j` is prime for `i ≠ j`.
* `MvPolynomial.prod_X_sub_X_dvd_of_forall_dvd`: such differences with distinct unordered
  endpoint pairs divide a polynomial jointly if they divide it individually.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

/-- Modulo `X i - X j`, substituting `X j` for `X i` does not change the class of a polynomial. -/
theorem mk_rename_update_id (i j : σ) (p : MvPolynomial σ R) :
    Ideal.Quotient.mk (Ideal.span {X i - X j}) (rename (Function.update id i j) p) =
      Ideal.Quotient.mk _ p := by
  have hcomp : (Ideal.Quotient.mkₐ R (Ideal.span {X i - X j})).comp
      (rename (Function.update id i j)) = Ideal.Quotient.mkₐ R (Ideal.span {X i - X j}) := by
    ext k
    rcases eq_or_ne k i with rfl | hk
    · simp only [AlgHom.comp_apply, rename_X, Function.update_self, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, ← neg_sub (X k)]
      exact neg_mem (Ideal.mem_span_singleton_self _)
    · simp [Function.update_of_ne hk]
  exact congr($hcomp p)

/-- The polynomial `p` is divisible by `X i - X j` exactly when substituting `X j` for `X i` in
`p` gives zero. -/
theorem X_sub_X_dvd_iff {i j : σ} {p : MvPolynomial σ R} :
    X i - X j ∣ p ↔ rename (Function.update id i j) p = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [Function.update_apply]
  · intro h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← mk_rename_update_id, h,
      map_zero]

omit [DecidableEq σ] in
/-- The class of the variable `X i` modulo `X i - X j` is not zero. -/
theorem mk_X_ne_zero [Nontrivial R] (i j : σ) :
    Ideal.Quotient.mk (Ideal.span {X i - X j}) (X i : MvPolynomial σ R) ≠ 0 := fun h => by
  -- Evaluating every variable at `1` kills `X i - X j` but not `X i`.
  have := congr(Ideal.Quotient.lift _ (eval fun _ => (1 : R)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp) $h)
  simp at this

omit [DecidableEq σ] in
/-- The class of the variable `X i` modulo `X i - X j` is not a unit. -/
theorem not_isUnit_mk_X [Nontrivial R] (i j : σ) :
    ¬IsUnit (Ideal.Quotient.mk (Ideal.span {X i - X j}) (X i : MvPolynomial σ R)) := fun h => by
  -- Evaluating every variable at `0` kills both `X i - X j` and `X i`.
  have := h.map (Ideal.Quotient.lift _ (eval fun _ => (0 : R)) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp)
  simp at this

/-- If `2` is regular in `R`, a polynomial that changes sign when the variables `i` and `j` are
exchanged is divisible by `X i - X j`. -/
theorem X_sub_X_dvd_of_rename_swap (p : MvPolynomial σ R) (h2 : IsLeftRegular (2 : R)) {i j : σ}
    (hp : rename (Equiv.swap i j) p = -p) : X i - X j ∣ p := by
  refine X_sub_X_dvd_iff.2 ?_
  -- On the diagonal `X i = X j` the transposition acts trivially, so the value of `p` there
  -- equals its own negative.
  have hcomp : Function.update id i j ∘ Equiv.swap i j = Function.update id i j := by
    funext k
    simpa only [Function.comp_apply, Equiv.swap_comm i j] using
      Function.update_id_swap_apply (a := j) (b := i) k
  have hneg : rename (Function.update id i j) p = -rename (Function.update id i j) p := by
    conv_lhs => rw [← neg_neg p, ← hp, map_neg, rename_rename, hcomp]
  exact (rename (Function.update id i j) p).eq_zero_of_add_self_eq_zero
    (fun _ ha ↦ h2 (by simpa using ha)) (add_eq_zero_iff_eq_neg.2 hneg)

omit [DecidableEq σ] in
/-- Over a domain, the difference `X i - X j` of two distinct variables is prime. -/
theorem prime_X_sub_X [IsDomain R] {i j : σ} (h : i ≠ j) :
    Prime (X i - X j : MvPolynomial σ R) := by
  classical
  exact ⟨sub_ne_zero.2 ((X_injective (σ := σ) (R := R)).ne h), fun hu ↦ by
    simpa [Function.update_apply] using hu.map (rename (R := R) (Function.update id i j)),
    fun a b hab ↦ by
    simpa only [X_sub_X_dvd_iff, map_mul, mul_eq_zero] using hab⟩

omit [DecidableEq σ] in
/-- For distinct variables, `X i - r X j` is regular over any commutative coefficient ring,
even when `r` is a zero divisor. -/
theorem _root_.TauCeti.isRegular_X_sub_C_mul_X {i j : σ} (h : i ≠ j) (r : R) :
    IsRegular (X i - C r * X j : MvPolynomial σ R) := by
  classical
  -- Viewed as a univariate polynomial in `X i`, the difference is monic.
  let e := (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft R _)
  have he : e (X i - C r * X j) = Polynomial.X - Polynomial.C (C r * X ⟨j, h.symm⟩) := by
    simp [e, optionEquivLeft_X_none, optionEquivLeft_C, Equiv.optionSubtypeNe_symm_of_ne h.symm]
  rw [← TauCeti.isRegular_map_iff e, he]
  exact (Polynomial.monic_X_sub_C _).isRegular

omit [DecidableEq σ] in
/-- The difference of two distinct variables is regular over any commutative coefficient ring. -/
theorem _root_.TauCeti.isRegular_X_sub_X {i j : σ} (h : i ≠ j) :
    IsRegular (X i - X j : MvPolynomial σ R) := by
  simpa using TauCeti.isRegular_X_sub_C_mul_X h (1 : R)

open Finset in
omit [DecidableEq σ] in
/-- A finite product of differences of variables divides a polynomial if each difference divides
it and no endpoint pair belongs to the indexing set along with its reverse. -/
theorem prod_X_sub_X_dvd_of_forall_dvd (P : MvPolynomial σ R)
    {s : Finset (σ × σ)} (hswap : ∀ x ∈ s, x.swap ∉ s) (h : ∀ x ∈ s, X x.2 - X x.1 ∣ P) :
    ∏ x ∈ s, (X x.2 - X x.1) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx]
    have hxs := mem_insert_self x s
    obtain ⟨Q, rfl⟩ := h x hxs
    refine mul_dvd_mul_left _ (ih Q (fun y hy hys ↦
      hswap y (mem_insert_of_mem hy) (mem_insert_of_mem hys)) ?_)
    intro y hy
    have hys : y ∈ insert x s := mem_insert_of_mem hy
    have hyQ := X_sub_X_dvd_iff.1 (h y hys)
    rw [map_mul, map_sub, rename_X, rename_X] at hyQ
    -- On the diagonal for `y`, the factor for `x` still has distinct endpoints.
    have hne : Function.update id y.2 y.1 x.2 ≠ Function.update id y.2 y.1 x.1 := by
      intro he
      have hdiag : x.1 ≠ x.2 := by
        intro heq
        have hself : x.swap = x := Prod.ext heq.symm heq
        exact hswap x hxs (by rwa [hself])
      have hends : y = x ∨ y.swap = x := Function.eq_or_swap_eq_of_update_id_eq hdiag he
      rcases hends with rfl | hxy
      · exact hx hy
      · apply hswap y hys
        rwa [hxy]
    exact X_sub_X_dvd_iff.2 ((TauCeti.isRegular_X_sub_X hne).left.mul_left_eq_zero_iff.1 hyQ)

end MvPolynomial

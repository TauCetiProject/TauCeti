/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.UniqueFactorizationDomain.JointlyRelPrime
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Families of polynomials without a common factor

Two or more variables of a polynomial ring over a domain have no common factor. Over a unique
factorization domain, homogeneous polynomials of a common degree are the multiples, by one
homogeneous polynomial, of homogeneous polynomials of a common degree without a common factor.

## Main results

* `TauCeti.MvPolynomial.isJointlyRelPrime_X`: two or more variables have no common factor.
* `TauCeti.MvPolynomial.exists_not_dvd_X`: a nonunit does not divide all of two or more variables.
* `TauCeti.MvPolynomial.exists_isJointlyRelPrime_forms_eq_mul`: a common factor can be split off
  from a nonempty family of forms of a common degree.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial

variable (R σ : Type*) [CommRing R] [IsDomain R]

/-- Two or more variables have no common factor. -/
theorem isJointlyRelPrime_X [Nontrivial σ] :
    IsJointlyRelPrime fun i : σ ↦ (X i : MvPolynomial σ R) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne σ
  exact isJointlyRelPrime_of_isRelPrime (i := i) (j := j) <|
    (prime_X (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr fun h ↦ hij (X_dvd_X.mp h)

variable {R σ}

/-- A polynomial over a domain that is not a unit fails to divide one of the variables, if there are
at least two of them. -/
theorem exists_not_dvd_X [Nontrivial σ] {G : MvPolynomial σ R} (hG : ¬ IsUnit G) :
    ∃ i : σ, ¬ G ∣ X i := by
  by_contra! h
  exact hG ((isJointlyRelPrime_X R σ).isUnit_of_forall_dvd h)

/-- **Reduction of forms.** Forms of a common degree are the multiples, by one form, of forms of a
common degree without a common factor. -/
theorem exists_isJointlyRelPrime_forms_eq_mul [UniqueFactorizationMonoid R] {ι : Type*} [Nonempty ι]
    {a : ℕ} (F : ι → homogeneousSubmodule σ R a) :
    ∃ (b c : ℕ) (h : homogeneousSubmodule σ R b) (G : ι → homogeneousSubmodule σ R c),
      IsJointlyRelPrime (fun i ↦ (G i : MvPolynomial σ R)) ∧
        b + c = a ∧ ∀ i, (F i : MvPolynomial σ R) = h * G i := by
  by_cases hF : F = 0
  · exact ⟨a, 0, 0, fun _ ↦ ⟨1, isHomogeneous_one σ R⟩,
      isJointlyRelPrime_of_isUnit (i := Classical.arbitrary ι) isUnit_one, add_zero a,
      fun i ↦ by simp [hF]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hF
  have hi' : (F i : MvPolynomial σ R) ≠ 0 := fun h ↦ hi (Subtype.ext h)
  obtain ⟨h, g, hg, hFg⟩ := exists_isJointlyRelPrime_eq_mul fun i ↦ (F i : MvPolynomial σ R)
  -- The factors `h` and `g j` of the forms `F j` are homogeneous.
  have hhom (j : ι) : (h * g j).IsHomogeneous a := hFg j ▸ (F j).property
  obtain ⟨b, c, hb, -, hbc⟩ := (hhom i).exists_add_eq_of_mul (hFg i ▸ hi')
  have hgc (j : ι) : (g j).IsHomogeneous c := by
    by_cases hj : h * g j = 0
    · rw [(mul_eq_zero.mp hj).resolve_left (left_ne_zero_of_mul (hFg i ▸ hi'))]
      exact isHomogeneous_zero _ _ _
    · obtain ⟨b', c', hb', hc', hbc'⟩ := (hhom j).exists_add_eq_of_mul hj
      have := hb.inj_right hb' (left_ne_zero_of_mul hj)
      rwa [show c = c' by omega]
  exact ⟨b, c, ⟨h, hb⟩, fun j ↦ ⟨g j, hgc j⟩, hg, hbc, hFg⟩

end TauCeti.MvPolynomial

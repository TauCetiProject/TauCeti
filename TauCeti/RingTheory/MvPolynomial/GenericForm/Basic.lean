/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Data.Finsupp.Weight

/-!
# Generic forms

Fix a finite type `σ` of variables and a family `d : ι → ℕ` of degrees. The generic forms of
degrees `d` are the homogeneous polynomials `P i = ∑_{|s| = d i} U_{i,s} X ^ s` in the variables
`X v`, `v : σ`, whose coefficients `U_{i,s}` are independent indeterminates. Every family of forms
of degrees `d` over a `k`-algebra is a specialization of the generic forms over `k`, so identities
and ideal memberships proved for the generic forms over `ℤ` hold for all forms over commutative
rings. This is the setting in which resultants of forms are constructed.

The usual case is `ι = σ`, with as many forms as variables. The definitions allow an arbitrary
index type `ι`.

## Main definitions

* `TauCeti.MvPolynomial.CoeffIndex σ d`: the pairs `⟨i, s⟩` of a form index and an exponent of
  degree `d i`.
* `TauCeti.MvPolynomial.CoeffRing k σ d`: the polynomial ring `k[U]` in the coefficients `U_{i,s}`.
* `TauCeti.MvPolynomial.genericForm k d i`: the generic form of index `i`.
* `TauCeti.MvPolynomial.coeffEval k d F`: the `k`-algebra map `k[U] → R` sending `U_{i,s}` to the
  coefficient of `X ^ s` in `F i`.

## Main results

* `TauCeti.MvPolynomial.isHomogeneous_genericForm`: the generic form of index `i` is homogeneous of
  degree `d i`.
* `TauCeti.MvPolynomial.map_coeffEval_genericForm_iff`,
  `TauCeti.MvPolynomial.map_coeffEval_genericForm`: the generic forms specialize to every family of
  forms of the given degrees.

## References

* L. Busé, J.-P. Jouanolou, *A computational approach to the discriminant of homogeneous
  polynomials*, arXiv:1210.4697, §2.1.
-/

public section

open MvPolynomial

namespace TauCeti.MvPolynomial

variable {σ ι : Type*}

/-- The coefficients of forms of degrees `d i` in the variables `σ`: the pairs of an index `i` and
an exponent of degree `d i`. -/
abbrev CoeffIndex (σ : Type*) {ι : Type*} (d : ι → ℕ) : Type _ :=
  Σ i : ι, {s : σ →₀ ℕ // s.degree = d i}

/-- The polynomial ring over `k` in the coefficients of forms of degrees `d i` in the variables
`σ`. -/
abbrev CoeffRing (k : Type*) [CommSemiring k] (σ : Type*) {ι : Type*} (d : ι → ℕ) : Type _ :=
  MvPolynomial (CoeffIndex σ d) k

section GenericForm

variable [Fintype σ] [DecidableEq σ] (k : Type*) [CommSemiring k] (d : ι → ℕ) (i : ι)

/-- The generic form of index `i` and degree `d i`: the sum of the `U_{i,s} X ^ s` over the
exponents `s` of degree `d i`, with coefficients the indeterminates of `CoeffRing k σ d`. -/
noncomputable def genericForm : MvPolynomial σ (CoeffRing k σ d) :=
  ∑ s : {s : σ →₀ ℕ // s.degree = d i}, monomial s.val (X ⟨i, s⟩)

/-- The generic form as a sum of monomials. -/
theorem genericForm_def :
    genericForm k d i = ∑ s : {s : σ →₀ ℕ // s.degree = d i}, monomial s.val (X ⟨i, s⟩) := (rfl)

/-- The coefficient of `X ^ s` in the generic form of index `i`, for `s` of degree `d i`, is the
indeterminate `U_{i,s}`. -/
@[simp]
theorem coeff_genericForm (s : {s : σ →₀ ℕ // s.degree = d i}) :
    (genericForm k d i).coeff s.val = X ⟨i, s⟩ := by
  simp [genericForm, coeff_monomial, Subtype.val_inj]

/-- The generic form of index `i` has no coefficients in degrees other than `d i`. -/
theorem coeff_genericForm_of_degree_ne {s : σ →₀ ℕ} (hs : s.degree ≠ d i) :
    (genericForm k d i).coeff s = 0 := by
  rw [genericForm, coeff_sum]
  exact Finset.sum_eq_zero fun t _ ↦ by
    rw [coeff_monomial, ite_eq_right]; rintro rfl; exact hs t.property

/-- The generic form of index `i` is homogeneous of degree `d i`. -/
theorem isHomogeneous_genericForm : (genericForm (σ := σ) k d i).IsHomogeneous (d i) := by
  rw [genericForm_def]
  exact IsHomogeneous.sum _ _ _ fun s _ ↦ isHomogeneous_monomial _ s.property

variable {k} in
/-- Generic forms are compatible with maps of the base ring. -/
@[simp]
theorem map_map_genericForm {k' : Type*} [CommSemiring k'] (φ : k →+* k') :
    (genericForm k d i : MvPolynomial σ _).map (MvPolynomial.map φ) = genericForm k' d i := by
  simp [genericForm_def, map_sum]

end GenericForm

section CoeffEval

variable (k : Type*) [CommSemiring k] {R : Type*} [CommSemiring R] [Algebra k R] (d : ι → ℕ)

/-- Specialization of the coefficients of the generic forms over `k` to those of a family `F` over a
`k`-algebra: the `k`-algebra map sending `U_{i,s}` to the coefficient of `X ^ s` in `F i`. -/
noncomputable def coeffEval (F : ι → MvPolynomial σ R) : CoeffRing k σ d →ₐ[k] R :=
  aeval fun c ↦ (F c.1).coeff c.2.val

/-- The specialization to `F` sends `U_{i,s}` to the coefficient of `X ^ s` in `F i`. -/
@[simp]
theorem coeffEval_X (F : ι → MvPolynomial σ R) (c : CoeffIndex σ d) :
    coeffEval k d F (X c) = (F c.1).coeff c.2.val :=
  aeval_X _ _

/-- Specialization commutes with algebra maps. -/
theorem coeffEval_map {S : Type*} [CommSemiring S] [Algebra k S] (φ : R →ₐ[k] S)
    (F : ι → MvPolynomial σ R) :
    coeffEval k d (fun i ↦ (F i).map (φ : R →+* S)) = φ.comp (coeffEval k d F) := by
  ext
  simp [coeff_map]

variable [Fintype σ] [DecidableEq σ]

/-- Specialization to the generic forms over a `k`-algebra `k'` is the coefficient map
`k[U] → k'[U]`. -/
theorem coeffEval_genericForm (k' : Type*) [CommSemiring k'] [Algebra k k'] :
    (coeffEval k d (genericForm (σ := σ) k' d) : CoeffRing k σ d →+* CoeffRing k' σ d) =
      MvPolynomial.map (algebraMap k k') := by
  ext <;> simp [algebraMap_apply]

/-- **The generic forms specialize to every family of forms of the given degrees**, and only to
those: specializing the coefficients to those of `F` takes the generic form of index `i` to `F i`
exactly when `F i` is homogeneous of degree `d i`. -/
theorem map_coeffEval_genericForm_iff {F : ι → MvPolynomial σ R} {i : ι} :
    (genericForm k d i).map (coeffEval k d F : CoeffRing k σ d →+* R) = F i ↔
      (F i).IsHomogeneous (d i) := by
  refine ⟨fun h ↦ h ▸ (isHomogeneous_genericForm k d i).map _, fun hF ↦ ?_⟩
  ext s
  rw [coeff_map]
  by_cases hs : s.degree = d i
  · rw [coeff_genericForm k d i ⟨s, hs⟩, RingHom.coe_coe, coeffEval_X]
  · rw [coeff_genericForm_of_degree_ne k d i hs, map_zero, hF.coeff_eq_zero hs]

/-- If `F i` is homogeneous of degree `d i`, then specializing the coefficients to those of `F`
takes the generic form of index `i` to `F i`. -/
alias ⟨_, map_coeffEval_genericForm⟩ := map_coeffEval_genericForm_iff

end CoeffEval

end TauCeti.MvPolynomial

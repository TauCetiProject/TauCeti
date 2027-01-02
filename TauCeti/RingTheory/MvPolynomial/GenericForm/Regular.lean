/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.MvPolynomial.GenericForm.Basic
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.RingTheory.Regular.Pair

/-!
# Generic forms are a regular sequence

Let `P i`, `i : ι`, be the generic forms of degrees `d i` in the variables `X v`, `v : σ`, with
coefficients in the polynomial ring `k[U]`. We prove that at most as many generic forms as there are
variables form a regular sequence in `k[U][X]`, and Hurwitz's theorem: modulo fewer generic forms
than there are variables, every variable is a nonzerodivisor. So the inertia forms of such a
family, the polynomials multiplied into its ideal by a power of a variable, are just the elements
of the ideal. These facts are used in the construction of the resultant, which is an inertia form of
as many generic forms as there are variables.

The bound in Hurwitz's theorem is sharp. For one variable and one form of degree `1`, `P = U X`, the
coefficient `U` is not a multiple of `P`, but `X U` is. What remains true for as many forms as
variables is that an inertia form in which some coefficient of the forms does not occur lies in the
ideal of the other forms.

The results hold over every commutative ring `k`, except that `k` has to be nontrivial for the
generic forms to be a regular sequence and not only a weakly regular one, and a domain for the
ideals they generate to be prime.

## Main definitions

* `TauCeti.MvPolynomial.kroneckerAlgHom S L j`: the Kronecker substitution, which solves the
  equations `P i = 0`, `i ∈ S`, for the coefficients of the pure powers of `X j` in an algebra `L`
  in which `X j` is invertible.

## Main results

* `TauCeti.MvPolynomial.kroneckerAlgHom_eq_zero_iff`: the kernel of the Kronecker substitution with
  values in the localization away from `X j` consists of the polynomials multiplied into the ideal
  of the forms by a power of `X j`.
* `TauCeti.MvPolynomial.isSMulRegular_X_quotient_span_genericForm`,
  `TauCeti.MvPolynomial.X_pow_mul_mem_span_genericForm_iff`: Hurwitz's theorem.
* `TauCeti.MvPolynomial.isWeaklyRegular_map_genericForm`,
  `TauCeti.MvPolynomial.isRegular_map_genericForm`: at most as many generic forms as there are
  variables, in any order, are a weakly regular sequence, and a regular sequence if `k` is
  nontrivial.
* `TauCeti.MvPolynomial.isPrime_span_genericForm`: over a domain, fewer generic forms than there are
  variables generate a prime ideal.
* `TauCeti.MvPolynomial.mem_span_genericForm_of_X_pow_mul_mem_span_insert`,
  `TauCeti.MvPolynomial.mem_span_genericForm_compl_of_X_pow_mul_mem_span_range`: inertia forms in
  which one coefficient does not occur.

## Implementation notes

Regularity and Hurwitz's theorem are proved together by induction on the number of forms. If `X j`
is invertible, the equations `P i = 0` can be solved for the coefficients of its pure powers;
this *Kronecker substitution* shows that a further form is a nonzerodivisor modulo the given ones
as soon as `X j` is one. In the induction step a variable is set to zero. We do not pass to a
polynomial ring in fewer variables, but keep the ring and remove the terms containing this variable
from the generic forms.

## References

* L. Busé, *Elimination theory in codimension one and applications*, INRIA Research Report RR-5918
  (2006), HAL inria-00077120v3, Lemma 3.3, Lemma 3.10, Proposition 3.11 and Corollary 3.12.
* L. Busé, J.-P. Jouanolou, *A computational approach to the discriminant of homogeneous
  polynomials*, arXiv:1210.4697, §2.1.
-/

public section

open MvPolynomial RingTheory.Sequence

namespace TauCeti.MvPolynomial

variable {k σ ι : Type*} [CommRing k] [Fintype σ] [DecidableEq σ] {d : ι → ℕ}

/-- The polynomial ring in which the generic forms live. -/
private abbrev FormRing (k σ : Type*) [CommRing k] {ι : Type*} (d : ι → ℕ) : Type _ :=
  MvPolynomial σ (CoeffRing k σ d)

/-- The exponent of the pure power of `X j` in the form of index `i`. -/
private noncomputable def purePower (d : ι → ℕ) (j : σ) (i : ι) :
    {s : σ →₀ ℕ // s.degree = d i} :=
  ⟨Finsupp.single j (d i), Finsupp.degree_single _ _⟩

section Truncated

/-! ### Truncated generic forms

The induction behind the main results sets variables to zero, one after the other. This removes
terms from the generic forms, so we work with the generic forms in which only the coefficients in a
given set are kept. -/

open scoped Classical in
/-- The generic form of index `i` in which only the coefficients in `T` are kept. -/
private noncomputable def truncForm (k : Type*) [CommRing k] (T : Set (CoeffIndex σ d)) (i : ι) :
    FormRing k σ d :=
  ∑ s : {s : σ →₀ ℕ // s.degree = d i},
    if (⟨i, s⟩ : CoeffIndex σ d) ∈ T then monomial s.val (X ⟨i, s⟩) else 0

private theorem truncForm_univ :
    truncForm k (Set.univ : Set (CoeffIndex σ d)) = genericForm k d := by
  ext1 i
  simp [truncForm, genericForm_def]

private theorem coeff_truncForm {T : Set (CoeffIndex σ d)} {i : ι}
    {s : {s : σ →₀ ℕ // s.degree = d i}} (hs : (⟨i, s⟩ : CoeffIndex σ d) ∈ T) :
    (truncForm k T i).coeff s.val = X ⟨i, s⟩ := by
  classical
  rw [truncForm, coeff_sum, Finset.sum_eq_single s]
  · simp [hs]
  · intro t _ hts
    split_ifs
    · rw [coeff_monomial, ite_eq_right fun h ↦ hts (Subtype.ext h.symm)]
    · simp
  · simp

private theorem coeff_truncForm_eq_zero_or (T : Set (CoeffIndex σ d)) (i : ι) (s : σ →₀ ℕ) :
    (truncForm k T i).coeff s = 0 ∨ ∃ c, (truncForm k T i).coeff s = X c := by
  classical
  by_cases h : ∃ hs : s.degree = d i, (⟨i, s, hs⟩ : CoeffIndex σ d) ∈ T
  · obtain ⟨hs, hT⟩ := h
    exact .inr ⟨_, coeff_truncForm (s := ⟨s, hs⟩) hT⟩
  · refine .inl ?_
    rw [truncForm, coeff_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with ht
    · rw [coeff_monomial, ite_eq_right]
      rintro rfl
      exact h ⟨t.property, ht⟩
    · simp

/-- A truncated generic form in which at least one coefficient is kept is a nonzerodivisor. -/
private theorem truncForm_mem_nonZeroDivisors {T : Set (CoeffIndex σ d)} {c : CoeffIndex σ d}
    (hc : c ∈ T) : truncForm k T c.1 ∈ nonZeroDivisors (FormRing k σ d) := by
  nontriviality FormRing k σ d
  have : Nontrivial k := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_subsingleton (FormRing k σ d) inferInstance
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m : MonomialOrder σ := .degLex
  refine m.mem_nonZeroDivisors_of_leadingCoeff_mem_nonZeroDivisors ?_
  have h0 : truncForm k T c.1 ≠ 0 := fun h ↦ by
    have := coeff_truncForm (k := k) (i := c.1) (s := c.2) hc
    exact X_ne_zero (R := k) (⟨c.1, c.2⟩ : CoeffIndex σ d) (by simpa [h] using this.symm)
  obtain h | ⟨c', h⟩ := coeff_truncForm_eq_zero_or (k := k) T c.1 (m.degree (truncForm k T c.1))
  · exact absurd (m.leadingCoeff_eq_zero_iff.mp h) h0
  · rw [MonomialOrder.leadingCoeff, h]
    exact isRegular_X.mem_nonZeroDivisors

/-- The substitution `X j ↦ 0`. -/
private noncomputable def setZero (k : Type*) [CommRing k] (d : ι → ℕ) (j : σ) :
    FormRing k σ d →+* FormRing k σ d :=
  (aeval (Function.update X j 0) : FormRing k σ d →ₐ[CoeffRing k σ d] FormRing k σ d)

omit [Fintype σ] in
private theorem setZero_X_self (j : σ) : setZero k d j (X j) = 0 := by simp [setZero]

omit [Fintype σ] in
private theorem sub_setZero_mem_span_X (j : σ) (f : FormRing k σ d) :
    f - setZero k d j f ∈ Ideal.span {(X j : FormRing k σ d)} := by
  rw [setZero, RingHom.coe_coe, Ideal.mem_span_singleton]
  exact X_dvd_sub_aeval_update_X_zero j f

/-- Setting the variable `X j` to `0` removes the terms containing `X j` from the truncated generic
forms. -/
private theorem setZero_truncForm (T : Set (CoeffIndex σ d)) (j : σ) (i : ι) :
    setZero k d j (truncForm k T i) = truncForm k (T ∩ {c | c.2.val j = 0}) i := by
  classical
  rw [truncForm, truncForm, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hT : (⟨i, s⟩ : CoeffIndex σ d) ∈ T
  · by_cases hj : s.val j = 0
    · simp only [hT, hj, Set.mem_inter_iff, Set.mem_ofPred_eq, and_self, ↓reduceIte, setZero,
        RingHom.coe_coe, aeval_monomial]
      rw [monomial_eq, algebraMap_eq]
      congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact Finsupp.mem_support_iff.mp hv hj
    · simp only [hT, hj, Set.mem_inter_iff, Set.mem_ofPred_eq, and_false, ↓reduceIte, setZero,
        RingHom.coe_coe, aeval_monomial]
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj), mul_zero]
      simp [hj]
  · simp [hT]

end Truncated

section Kronecker

/-! ### The Kronecker substitution

Solving the equations `P i = 0` for one coefficient of each form gives a map to the localization
away from a monomial. A polynomial in its kernel is multiplied into the ideal of the forms by a
power of that monomial. -/

variable (T : Set (CoeffIndex σ d)) (S : Set ι) (a : ∀ i : ι, {s : σ →₀ ℕ // s.degree = d i})
  (L : Type*) [CommRing L] [Algebra (MvPolynomial σ (CoeffRing k σ d)) L]

open scoped Classical in
/-- The Kronecker substitution for the truncated generic forms `P i`. For `i ∈ S`, it sends the
coefficient `U_{i, a i}` to `U_{i, a i} - P i / X ^ a i` if the monomial `X ^ a i` is invertible in
`L`, and fixes it otherwise. It fixes the other coefficients and the variables. -/
private noncomputable def kroneckerHom : FormRing k σ d →+* L :=
  eval₂Hom (eval₂Hom ((algebraMap (FormRing k σ d) L).comp (C.comp C)) fun c ↦
      algebraMap (FormRing k σ d) L (C (X c)) -
        if c.1 ∈ S ∧ c.2 = a c.1 then
          Ring.inverse (algebraMap (FormRing k σ d) L (monomial (a c.1).val 1)) *
            algebraMap (FormRing k σ d) L (truncForm k T c.1)
        else 0)
    fun v ↦ algebraMap (FormRing k σ d) L (X v)

private theorem kroneckerHom_X (v : σ) :
    kroneckerHom T S a L (X v : FormRing k σ d) = algebraMap (FormRing k σ d) L (X v) := by
  simp [kroneckerHom]

private theorem kroneckerHom_monomial_one (s : σ →₀ ℕ) :
    kroneckerHom T S a L (monomial s 1 : FormRing k σ d) =
      algebraMap (FormRing k σ d) L (monomial s 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod, map_prod]
  simp only [map_pow, kroneckerHom_X]

private theorem kroneckerHom_monomial (s : σ →₀ ℕ) (r : CoeffRing k σ d) :
    kroneckerHom T S a L (monomial s r : FormRing k σ d) =
      kroneckerHom T S a L (C r) * algebraMap (FormRing k σ d) L (monomial s 1) := by
  rw [← kroneckerHom_monomial_one T S a L, ← map_mul, C_mul_monomial, mul_one]

open scoped Classical in
private theorem kroneckerHom_C_X (c : CoeffIndex σ d) :
    kroneckerHom T S a L (C (X c) : FormRing k σ d) = algebraMap (FormRing k σ d) L (C (X c)) -
      if c.1 ∈ S ∧ c.2 = a c.1 then
        Ring.inverse (algebraMap (FormRing k σ d) L (monomial (a c.1).val 1)) *
          algebraMap (FormRing k σ d) L (truncForm k T c.1)
      else 0 := by
  simp [kroneckerHom]

/-- The Kronecker substitution fixes the terms whose coefficient it does not solve for. -/
private theorem kroneckerHom_monomial_X_of_not (s : σ →₀ ℕ) {c : CoeffIndex σ d}
    (h : ¬(c.1 ∈ S ∧ c.2 = a c.1)) :
    kroneckerHom T S a L (monomial s (X c) : FormRing k σ d) =
      algebraMap (FormRing k σ d) L (monomial s (X c)) := by
  classical
  rw [kroneckerHom_monomial, kroneckerHom_C_X, ite_eq_right h, sub_zero, ← map_mul, C_mul_monomial,
    mul_one]

/-- The Kronecker substitution subtracts the whole form from the term it solves for, if the monomial
of this term is invertible in the target. -/
private theorem kroneckerHom_monomial_X_self {i : ι} (hi : i ∈ S)
    (hu : IsUnit (algebraMap (FormRing k σ d) L (monomial (a i).val 1))) :
    kroneckerHom T S a L (monomial (a i).val (X ⟨i, a i⟩) : FormRing k σ d) =
      algebraMap (FormRing k σ d) L (monomial (a i).val (X ⟨i, a i⟩)) -
        algebraMap (FormRing k σ d) L (truncForm k T i) := by
  classical
  rw [kroneckerHom_monomial, kroneckerHom_C_X, ite_eq_left ⟨hi, rfl⟩, sub_mul, mul_right_comm,
    Ring.inverse_mul_cancel _ hu, one_mul, ← map_mul, C_mul_monomial, mul_one]

private theorem kroneckerHom_sub_algebraMap_mem_map_span (f : FormRing k σ d) :
    kroneckerHom T S a L f - algebraMap (FormRing k σ d) L f ∈
      (Ideal.span (truncForm k T '' S)).map (algebraMap (FormRing k σ d) L) := by
  classical
  rw [← Ideal.Quotient.eq]
  refine RingHom.congr_fun (f := (Ideal.Quotient.mk _).comp (kroneckerHom T S a L))
    (g := (Ideal.Quotient.mk _).comp (algebraMap (FormRing k σ d) L)) ?_ f
  ext c
  · simp [kroneckerHom]
  · simp only [RingHom.comp_apply, kroneckerHom_C_X]
    rw [Ideal.Quotient.eq, sub_sub_cancel_left, neg_mem_iff]
    split_ifs with h
    · exact Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_image_of_mem _ h.1)))
    · exact zero_mem _
  · simp [kroneckerHom_X]

private theorem kroneckerHom_truncForm_of_notMem {i : ι} (hi : i ∉ S) :
    kroneckerHom T S a L (truncForm k T i) = algebraMap (FormRing k σ d) L (truncForm k T i) := by
  classical
  simp only [truncForm, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs
  · exact kroneckerHom_monomial_X_of_not T S a L _ fun h ↦ hi h.1
  · simp

private theorem kroneckerHom_truncForm_of_mem {i : ι} (hi : i ∈ S)
    (hT : (⟨i, a i⟩ : CoeffIndex σ d) ∈ T)
    (hu : IsUnit (algebraMap (FormRing k σ d) L (monomial (a i).val 1))) :
    kroneckerHom T S a L (truncForm k T i) = 0 := by
  classical
  have key : ∀ s : {s : σ →₀ ℕ // s.degree = d i}, kroneckerHom T S a L
      (if (⟨i, s⟩ : CoeffIndex σ d) ∈ T then monomial s.val (X ⟨i, s⟩) else 0 : FormRing k σ d) =
      algebraMap (FormRing k σ d) L (if (⟨i, s⟩ : CoeffIndex σ d) ∈ T
        then monomial s.val (X ⟨i, s⟩) else 0) -
      if s = a i then algebraMap (FormRing k σ d) L (truncForm k T i) else 0 := by
    intro s
    by_cases hs : s = a i
    · subst hs
      rw [ite_eq_left hT, ite_eq_left rfl, kroneckerHom_monomial_X_self T S a L hi hu]
    · rw [ite_eq_right hs, sub_zero]
      split_ifs
      · exact kroneckerHom_monomial_X_of_not T S a L _ fun h ↦ hs h.2
      · simp
  conv_lhs => rw [truncForm, map_sum]
  rw [Finset.sum_congr rfl fun s _ ↦ key s, Finset.sum_sub_distrib, ← map_sum, ← truncForm]
  simp

/-- The Kronecker substitution fixes the polynomials in which the coefficients it solves for do not
occur. -/
private theorem kroneckerHom_of_notMem_vars {p : FormRing k σ d}
    (hp : ∀ i ∈ S, ∀ s, (⟨i, a i⟩ : CoeffIndex σ d) ∉ MvPolynomial.vars (p.coeff s)) :
    kroneckerHom T S a L p = algebraMap (FormRing k σ d) L p := by
  classical
  rw [← support_sum_monomial_coeff p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [kroneckerHom_monomial]
  conv_rhs => rw [← mul_one (p.coeff s), ← C_mul_monomial, map_mul]
  congr 1
  refine hom_congr_vars (f₁ := (kroneckerHom T S a L).comp C)
    (f₂ := (algebraMap (FormRing k σ d) L).comp C) ?_ (fun c hc _ ↦ ?_) rfl
  · ext
    simp [kroneckerHom]
  · rw [RingHom.comp_apply, kroneckerHom_C_X, ite_eq_right, sub_zero, RingHom.comp_apply]
    rintro ⟨hcS, hca⟩
    exact hp c.1 hcS s (hca ▸ hc)

variable {T S L} in
/-- The Kronecker substitution that solves for the coefficients of the pure powers of `X j`, with
values in the localization away from `X j`, kills the ideal of the truncated generic forms indexed
by `S`, if these coefficients are kept. -/
private theorem span_le_ker_kroneckerHom {j : σ} [IsLocalization.Away (X j : FormRing k σ d) L]
    (hT : ∀ i ∈ S, (⟨i, purePower d j i⟩ : CoeffIndex σ d) ∈ T) :
    Ideal.span (truncForm k T '' S) ≤ RingHom.ker (kroneckerHom T S (purePower d j) L) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, hi, rfl⟩
  refine kroneckerHom_truncForm_of_mem T S _ L hi (hT i hi) ?_
  rw [purePower, ← X_pow_eq_monomial, map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit _).pow _

variable {T S L} in
/-- A power of `x` multiplies an element killed by a Kronecker substitution with values in the
localization away from `x` into the ideal of the forms. -/
private theorem exists_pow_mul_mem_span_of_kroneckerHom_eq_zero (x : FormRing k σ d)
    [IsLocalization.Away x L] {f : FormRing k σ d} (hf : kroneckerHom T S a L f = 0) :
    ∃ n : ℕ, x ^ n * f ∈ Ideal.span (truncForm k T '' S) := by
  have hmem := kroneckerHom_sub_algebraMap_mem_map_span T S a L f
  rw [hf, zero_sub, neg_mem_iff,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers x)] at hmem
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem
  exact ⟨n, hn⟩

section KroneckerAlgHom

variable (j : σ) [Algebra k L] [IsScalarTower k (MvPolynomial σ (CoeffRing k σ d)) L]

/-- The **Kronecker substitution** for the generic forms `P i`, `i ∈ S`, and the variable `X j`,
with values in an algebra `L`. It is meant for an `L` in which `X j` is invertible, such as the
localization away from `X j`. Then it sends the coefficient `U` of `X j ^ d i` in `P i` to
`U - P i / X j ^ d i`, for `i ∈ S`, and fixes the other coefficients and the variables.

The definition does not require `X j` to be invertible: it divides by `X j ^ d i` with
`Ring.inverse`, so if `X j ^ d i` is not a unit in `L`, the coefficient of `X j ^ d i` in `P i` is
fixed as well. -/
-- `AlgHom` is spelled out because the source dot-notation lint reads a `→ₐ` result as a function
-- arrow taking an explicit `MvPolynomial` argument, which `kroneckerAlgHom` does not have.
noncomputable def kroneckerAlgHom : AlgHom k (MvPolynomial σ (CoeffRing k σ d)) L where
  toRingHom := kroneckerHom Set.univ S (purePower d j) L
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial σ (CoeffRing k σ d)) L]
    simp [kroneckerHom, algebraMap_apply]

private theorem kroneckerAlgHom_apply {f : MvPolynomial σ (CoeffRing k σ d)} :
    kroneckerAlgHom S L j f = kroneckerHom Set.univ S (purePower d j) L f := rfl

/-- The Kronecker substitution fixes the variables. -/
@[simp]
theorem kroneckerAlgHom_X (v : σ) :
    kroneckerAlgHom S L j (X v : MvPolynomial σ (CoeffRing k σ d)) =
      algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (X v) := by
  rw [kroneckerAlgHom_apply, kroneckerHom_X]

variable {S} in
/-- The Kronecker substitution sends the coefficient `U` of `X j ^ d i` in `P i`, for `i ∈ S`, to
`U - P i / X j ^ d i`, with values in any algebra `L`. The division is by `Ring.inverse`, so the
coefficient is fixed if `X j ^ d i` is not a unit in `L`. -/
theorem kroneckerAlgHom_C_X_eq_sub_inverse_mul {c : CoeffIndex σ d} (hc : c.1 ∈ S)
    (hcj : c.2.val = Finsupp.single j (d c.1)) :
    kroneckerAlgHom S L j (C (X c) : MvPolynomial σ (CoeffRing k σ d)) =
      algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (C (X c)) -
        Ring.inverse (algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (X j ^ d c.1)) *
          algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (genericForm k d c.1) := by
  classical
  rw [kroneckerAlgHom_apply, kroneckerHom_C_X, ite_eq_left ⟨hc, Subtype.ext hcj⟩, truncForm_univ,
    purePower, ← X_pow_eq_monomial]

variable {S} in
/-- With values in the localization away from `X j`, the Kronecker substitution sends the
coefficient `U` of `X j ^ d i` in `P i`, for `i ∈ S`, to `U - P i / X j ^ d i`. -/
theorem kroneckerAlgHom_C_X_of_mem
    [IsLocalization.Away (X j : MvPolynomial σ (CoeffRing k σ d)) L] {c : CoeffIndex σ d}
    (hc : c.1 ∈ S) (hcj : c.2.val = Finsupp.single j (d c.1)) :
    kroneckerAlgHom S L j (C (X c) : MvPolynomial σ (CoeffRing k σ d)) =
      algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (C (X c)) -
        IsLocalization.Away.invSelf (X j : MvPolynomial σ (CoeffRing k σ d)) ^ d c.1 *
          algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (genericForm k d c.1) := by
  have hinv : Ring.inverse (algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (X j)) =
      IsLocalization.Away.invSelf (X j : MvPolynomial σ (CoeffRing k σ d)) := by
    rw [← mul_one (Ring.inverse _), Ring.inverse_mul_eq_iff_eq_mul _ _ _
      (IsLocalization.Away.algebraMap_isUnit _), IsLocalization.Away.mul_invSelf]
  rw [kroneckerAlgHom_C_X_eq_sub_inverse_mul L j hc hcj, map_pow, ← Ring.inverse_pow, hinv]

/-- The Kronecker substitution fixes the coefficients it does not solve for. -/
theorem kroneckerAlgHom_C_X_of_not {c : CoeffIndex σ d}
    (h : ¬(c.1 ∈ S ∧ c.2.val = Finsupp.single j (d c.1))) :
    kroneckerAlgHom S L j (C (X c) : MvPolynomial σ (CoeffRing k σ d)) =
      algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (C (X c)) := by
  classical
  rw [kroneckerAlgHom_apply, kroneckerHom_C_X, ite_eq_right, sub_zero]
  exact fun hc ↦ h ⟨hc.1, congrArg Subtype.val hc.2⟩

variable {S} in
/-- The Kronecker substitution kills the generic forms indexed by `S`, if `X j` is invertible in
`L`. -/
@[simp]
theorem kroneckerAlgHom_genericForm_of_mem {i : ι} (hi : i ∈ S)
    (hj : IsUnit (algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (X j))) :
    kroneckerAlgHom S L j (genericForm k d i) = 0 := by
  rw [kroneckerAlgHom_apply, ← truncForm_univ]
  refine kroneckerHom_truncForm_of_mem _ S _ L hi (Set.mem_univ _) ?_
  rw [purePower, ← X_pow_eq_monomial, map_pow]
  exact hj.pow _

variable {S} in
/-- The Kronecker substitution fixes the generic forms not indexed by `S`. -/
@[simp]
theorem kroneckerAlgHom_genericForm_of_notMem {i : ι} (hi : i ∉ S) :
    kroneckerAlgHom S L j (genericForm k d i) =
      algebraMap (MvPolynomial σ (CoeffRing k σ d)) L (genericForm k d i) := by
  rw [kroneckerAlgHom_apply, ← truncForm_univ, kroneckerHom_truncForm_of_notMem _ S _ L hi]

/-- **The kernel of the Kronecker substitution.** With values in the localization away from `X j`,
the Kronecker substitution kills exactly the polynomials multiplied into the ideal of the generic
forms indexed by `S` by a power of `X j`. The set `S` is arbitrary. -/
theorem kroneckerAlgHom_eq_zero_iff
    [IsLocalization.Away (X j : MvPolynomial σ (CoeffRing k σ d)) L]
    {f : MvPolynomial σ (CoeffRing k σ d)} :
    kroneckerAlgHom S L j f = 0 ↔ ∃ n : ℕ, X j ^ n * f ∈ Ideal.span (genericForm k d '' S) := by
  rw [kroneckerAlgHom_apply, ← truncForm_univ]
  refine ⟨exists_pow_mul_mem_span_of_kroneckerHom_eq_zero _ _, fun ⟨n, hn⟩ ↦ ?_⟩
  have := span_le_ker_kroneckerHom (j := j) (L := L) (fun _ _ ↦ Set.mem_univ _) hn
  rw [RingHom.mem_ker, map_mul, map_pow, kroneckerHom_X] at this
  exact ((IsLocalization.Away.algebraMap_isUnit (X j : FormRing k σ d)).pow
    n).mul_right_eq_zero.mp this

end KroneckerAlgHom

end Kronecker

section Induction

/-! ### The induction -/

/-- If a pure power of `X j` occurs in every form and `X j` is regular modulo the forms indexed by
`S`, then so is every further form. -/
private theorem isSMulRegular_truncForm_quotient_span_truncForm {T : Set (CoeffIndex σ d)}
    {S : Set ι} {j : σ}
    (hT : ∀ i, (⟨i, purePower d j i⟩ : CoeffIndex σ d) ∈ T)
    (hX : IsSMulRegular (FormRing k σ d ⧸ Ideal.span (truncForm k T '' S)) (X j : FormRing k σ d))
    {i : ι} (hi : i ∉ S) :
    IsSMulRegular (FormRing k σ d ⧸ Ideal.span (truncForm k T '' S)) (truncForm k T i) := by
  let L := Localization.Away (X j : FormRing k σ d)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro f hf
  suffices h0 : kroneckerHom T S (purePower d j) L f = 0 by
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_span_of_kroneckerHom_eq_zero _ (X j) h0
    exact mem_of_isSMulRegular_quotient_of_smul_mem (hX.pow n) hn
  have := span_le_ker_kroneckerHom (L := L) (fun l _ ↦ hT l) hf
  rw [RingHom.mem_ker, smul_eq_mul, map_mul, kroneckerHom_truncForm_of_notMem T S _ L hi,
    mul_comm] at this
  exact (mul_right_mem_nonZeroDivisors_eq_zero_iff (IsLocalization.map_nonZeroDivisors_le
    (.powers (X j : FormRing k σ d)) L
      (Submonoid.mem_map_of_mem _ (truncForm_mem_nonZeroDivisors (hT i))))).mp this

private theorem map_setZero_span_truncForm (T : Set (CoeffIndex σ d)) (S : Set ι) (j : σ) :
    (Ideal.span (truncForm k T '' S)).map (setZero k d j) =
      Ideal.span (truncForm k (T ∩ {c | c.2.val j = 0}) '' S) := by
  rw [Ideal.map_span, Set.image_image]
  simp only [setZero_truncForm]

/-- If the form of index `i` is regular modulo the forms indexed by `S` after setting `X j` to
zero, then it is regular modulo `X j` and these forms. -/
private theorem isSMulRegular_truncForm_quotient_span_X_sup {T : Set (CoeffIndex σ d)} {S : Set ι}
    {i : ι} {j : σ}
    (h : IsSMulRegular
      (FormRing k σ d ⧸ Ideal.span (truncForm k (T ∩ {c | c.2.val j = 0}) '' S))
      (truncForm k (T ∩ {c | c.2.val j = 0}) i)) :
    IsSMulRegular (FormRing k σ d ⧸ (Ideal.span {X j} ⊔ Ideal.span (truncForm k T '' S)))
      (truncForm k T i) := by
  have hle : Ideal.span (truncForm k (T ∩ {c | c.2.val j = 0}) '' S) ≤
      Ideal.span {(X j : FormRing k σ d)} ⊔ Ideal.span (truncForm k T '' S) := by
    rw [← map_setZero_span_truncForm, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, ← sub_sub_cancel f (setZero k d j f)]
    exact sub_mem (Ideal.mem_sup_right hf) (Ideal.mem_sup_left (sub_setZero_mem_span_X j f))
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro c hc
  have hc' := Ideal.mem_map_of_mem (setZero k d j) hc
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, setZero_X_self,
    Ideal.span_singleton_eq_bot.mpr rfl, bot_sup_eq, map_setZero_span_truncForm, smul_eq_mul,
    map_mul, setZero_truncForm] at hc'
  rw [← sub_add_cancel c (setZero k d j c)]
  exact add_mem (Ideal.mem_sup_left (sub_setZero_mem_span_X j c))
    (hle (mem_of_isSMulRegular_quotient_of_smul_mem h hc'))

/-- Hurwitz's theorem for truncated generic forms: if `S` has fewer elements than `J` and the
coefficients of the pure powers of the variables in `J` are kept in every form, then every variable
in `J` is a nonzerodivisor modulo the truncated forms indexed by `S`. -/
private theorem isSMulRegular_X_quotient_span_truncForm (S : Finset ι) :
    ∀ (T : Set (CoeffIndex σ d)) (J : Finset σ),
      (∀ j ∈ J, ∀ i, (⟨i, purePower d j i⟩ : CoeffIndex σ d) ∈ T) → S.card < J.card → ∀ j ∈ J,
        IsSMulRegular (FormRing k σ d ⧸ Ideal.span (truncForm k T '' S))
          (X j : FormRing k σ d) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T J _ _ j _
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    simp
  | insert i S hi ih =>
    intro T J hT hcard j hj
    rw [Finset.card_insert_of_notMem hi] at hcard
    have hT' : ∀ v ∈ J.erase j, ∀ l,
        (⟨l, purePower d v l⟩ : CoeffIndex σ d) ∈ T ∩ {c | c.2.val j = 0} :=
      fun v hv l ↦ ⟨hT v (Finset.mem_of_mem_erase hv) l,
        Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase hv)⟩
    have hcard' : S.card < (J.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
    obtain ⟨v, hv⟩ : (J.erase j).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    exact isSMulRegular_quotient_span_singleton_sup_of_swap (ih T J hT (by omega) j hj)
      (isSMulRegular_truncForm_quotient_span_X_sup
        (isSMulRegular_truncForm_quotient_span_truncForm (hT' v hv) (ih _ _ hT' hcard' v hv)
          (Finset.mem_coe.not.mpr hi)))

end Induction

section Main

/-! ### Regularity of the generic forms -/

/-- **Hurwitz's theorem.** Every variable is a nonzerodivisor modulo fewer generic forms than there
are variables. -/
theorem isSMulRegular_X_quotient_span_genericForm {S : Finset ι} (hS : S.card < Fintype.card σ)
    (j : σ) : IsSMulRegular (MvPolynomial σ (CoeffRing k σ d) ⧸ Ideal.span (genericForm k d '' S))
      (X j : MvPolynomial σ (CoeffRing k σ d)) := by
  have := isSMulRegular_X_quotient_span_truncForm (k := k) S (Set.univ : Set (CoeffIndex σ d))
    Finset.univ (fun _ _ _ ↦ Set.mem_univ _) hS j (Finset.mem_univ j)
  rwa [truncForm_univ] at this

/-- Every monomial is a nonzerodivisor modulo fewer generic forms than there are variables. -/
theorem isSMulRegular_monomial_one_quotient_span_genericForm {S : Finset ι}
    (hS : S.card < Fintype.card σ) (s : σ →₀ ℕ) :
    IsSMulRegular (MvPolynomial σ (CoeffRing k σ d) ⧸ Ideal.span (genericForm k d '' S))
      (monomial s 1 : MvPolynomial σ (CoeffRing k σ d)) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod]
  exact Finset.prod_induction _ (IsSMulRegular _) (fun _ _ ↦ .mul) (.one _)
    fun j _ ↦ (isSMulRegular_X_quotient_span_genericForm hS j).pow _

/-- **Hurwitz's theorem**, in terms of inertia forms: a power of a variable multiplies `p` into the
ideal of fewer generic forms than there are variables if and only if `p` lies in this ideal. -/
theorem X_pow_mul_mem_span_genericForm_iff {S : Finset ι} (hS : S.card < Fintype.card σ)
    (j : σ) (n : ℕ) {p : MvPolynomial σ (CoeffRing k σ d)} :
    X j ^ n * p ∈ Ideal.span (genericForm k d '' S) ↔ p ∈ Ideal.span (genericForm k d '' S) :=
  ⟨mem_of_isSMulRegular_quotient_of_smul_mem
    ((isSMulRegular_X_quotient_span_genericForm hS j).pow n), Ideal.mul_mem_left _ _⟩

/-- A generic form is a nonzerodivisor modulo the forms indexed by a set `S` not containing its
index, if `S` has fewer elements than there are variables. -/
theorem isSMulRegular_genericForm_quotient_span_genericForm {S : Finset ι}
    (hS : S.card < Fintype.card σ) {i : ι} (hi : i ∉ S) :
    IsSMulRegular (MvPolynomial σ (CoeffRing k σ d) ⧸ Ideal.span (genericForm k d '' S))
      (genericForm (σ := σ) k d i) := by
  obtain ⟨j⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have := isSMulRegular_truncForm_quotient_span_truncForm (k := k)
    (T := (Set.univ : Set (CoeffIndex σ d))) (j := j) (fun _ ↦ Set.mem_univ _)
    (by rw [truncForm_univ]; exact isSMulRegular_X_quotient_span_genericForm hS j)
    (Finset.mem_coe.not.mpr hi)
  rwa [truncForm_univ] at this

/-- **The generic forms are a weakly regular sequence.** At most as many generic forms as there are
variables, in any order, form a weakly regular sequence. -/
theorem isWeaklyRegular_map_genericForm {l : List ι} (hl : l.Nodup)
    (hcard : l.length ≤ Fintype.card σ) :
    IsWeaklyRegular (MvPolynomial σ (CoeffRing k σ d)) (l.map (genericForm (σ := σ) k d)) := by
  classical
  rw [isWeaklyRegular_iff]
  intro n hn
  rw [List.length_map] at hn
  have := isSMulRegular_genericForm_quotient_span_genericForm (k := k) (σ := σ) (d := d)
    (S := (l.take n).toFinset) (i := l[n])
    ((List.toFinset_card_le _).trans_lt (by rw [List.length_take]; omega)) ?_
  · have hset : {r | r ∈ (l.take n).map (genericForm (σ := σ) k d)} =
        genericForm k d '' (l.take n).toFinset := by
      ext
      simp [-List.map_take]
    rwa [smul_eq_mul, Ideal.mul_top, ← List.map_take, List.getElem_map, Ideal.ofList, hset]
  · rw [List.mem_toFinset, List.mem_take_iff_getElem]
    rintro ⟨m, hm, h⟩
    exact absurd (hl.getElem_inj_iff.mp h) (by omega)

/-- **The generic forms are a regular sequence.** Over a nontrivial ring, at most as many generic
forms as there are variables, in any order, form a regular sequence. -/
theorem isRegular_map_genericForm [Nontrivial k] {l : List ι} (hl : l.Nodup)
    (hcard : l.length ≤ Fintype.card σ) :
    IsRegular (MvPolynomial σ (CoeffRing k σ d)) (l.map (genericForm (σ := σ) k d)) := by
  refine ⟨isWeaklyRegular_map_genericForm hl hcard, ?_⟩
  rw [smul_eq_mul, Ideal.mul_top]
  -- Setting all coefficients `U_{i,s}` to zero kills the forms.
  refine fun h ↦ RingHom.ker_ne_top (MvPolynomial.map (σ := σ)
    (constantCoeff : CoeffRing k σ d →+* k)) ?_
  rw [eq_top_iff, h, Ideal.ofList, Ideal.span_le]
  rintro _ hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  simp [genericForm_def, RingHom.mem_ker]

/-- Over a domain, fewer generic forms than there are variables generate a prime ideal. -/
theorem isPrime_span_genericForm [IsDomain k] {S : Finset ι} (hS : S.card < Fintype.card σ) :
    (Ideal.span (genericForm (σ := σ) k d '' S)).IsPrime := by
  obtain ⟨j⟩ : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  let L := Localization.Away (X j : FormRing k σ d)
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero j))
  have hker : Ideal.span (genericForm (σ := σ) k d '' S) =
      RingHom.ker (kroneckerAlgHom (k := k) (d := d) S L j : FormRing k σ d →+* L) := by
    ext f
    simp [RingHom.mem_ker, kroneckerAlgHom_eq_zero_iff, X_pow_mul_mem_span_genericForm_iff hS]
  rw [hker]
  exact RingHom.ker_isPrime _

/-- **Inertia forms free of one coefficient.** Let `S` have fewer elements than there are variables.
If a power of a variable multiplies `p` into the ideal of the generic forms indexed by `S` and one
further form, and some coefficient `U_c` of that further form does not occur in `p`, then `p`
already lies in the ideal of the forms indexed by `S`. -/
theorem mem_span_genericForm_of_X_pow_mul_mem_span_insert {S : Finset ι}
    (hS : S.card < Fintype.card σ) {c : CoeffIndex σ d} {p : MvPolynomial σ (CoeffRing k σ d)}
    (hp : ∀ s, c ∉ MvPolynomial.vars (p.coeff s)) {j : σ} {n : ℕ}
    (h : X j ^ n * p ∈ Ideal.span (genericForm k d '' insert c.1 (S : Set ι))) :
    p ∈ Ideal.span (genericForm k d '' S) := by
  classical
  by_cases hc : c.1 ∈ S
  · rw [Set.insert_eq_of_mem (Finset.mem_coe.mpr hc)] at h
    exact (X_pow_mul_mem_span_genericForm_iff hS j n).mp h
  let x : FormRing k σ d := monomial c.2.val 1
  let L := Localization.Away x
  let a := Function.update (purePower d j) c.1 c.2
  have ha : a c.1 = c.2 := Function.update_self ..
  let θ : FormRing k σ d →+* L := kroneckerHom Set.univ {c.1} a L
  -- The substitution that solves for `U_c` maps the ideal into the extension of the smaller ideal.
  have hθ : Ideal.span (genericForm k d '' insert c.1 (S : Set ι)) ≤
      ((Ideal.span (genericForm k d '' S)).map (algebraMap (FormRing k σ d) L)).comap θ := by
    rw [Ideal.span_le, ← truncForm_univ]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    obtain rfl | hiS := hi
    · rw [kroneckerHom_truncForm_of_mem _ _ a L rfl (Set.mem_univ _)
        (by rw [ha]; exact IsLocalization.Away.algebraMap_isUnit x)]
      exact zero_mem _
    · rw [kroneckerHom_truncForm_of_notMem _ _ a L fun h : i = c.1 ↦ hc (h ▸ hiS)]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_image_of_mem _ hiS))
  have hmem := hθ h
  have hθp : θ p = algebraMap (FormRing k σ d) L p :=
    kroneckerHom_of_notMem_vars _ _ a L (by rintro _ rfl; rwa [ha])
  rw [Ideal.mem_comap, map_mul, map_pow, kroneckerHom_X, hθp, ← map_pow, ← map_mul,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers x)] at hmem
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hmem
  exact (X_pow_mul_mem_span_genericForm_iff hS j n).mp (mem_of_isSMulRegular_quotient_of_smul_mem
    ((isSMulRegular_monomial_one_quotient_span_genericForm hS c.2.val).pow m) hm)

/-- Let there be at most as many generic forms as variables. If a power of a variable multiplies `p`
into the ideal of all the forms, and some coefficient `U_c` of the form of index `c.1` does not
occur in `p`, then `p` lies in the ideal of the other forms. -/
theorem mem_span_genericForm_compl_of_X_pow_mul_mem_span_range [Fintype ι]
    (hcard : Fintype.card ι ≤ Fintype.card σ) {c : CoeffIndex σ d}
    {p : MvPolynomial σ (CoeffRing k σ d)} (hp : ∀ s, c ∉ MvPolynomial.vars (p.coeff s)) {j : σ}
    {n : ℕ} (h : X j ^ n * p ∈ Ideal.span (Set.range (genericForm k d))) :
    p ∈ Ideal.span (genericForm k d '' {c.1}ᶜ) := by
  classical
  have hS : (Finset.univ.erase c.1).card < Fintype.card σ :=
    (Finset.card_erase_lt_of_mem (Finset.mem_univ _)).trans_le hcard
  have := mem_span_genericForm_of_X_pow_mul_mem_span_insert (k := k) hS hp (j := j) (n := n) (by
    rwa [← Finset.coe_insert, Finset.insert_erase (Finset.mem_univ _), Finset.coe_univ,
      Set.image_univ])
  rwa [Finset.coe_erase, Finset.coe_univ, ← Set.compl_eq_univ_sdiff] at this

end Main

end TauCeti.MvPolynomial

/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.GenericForm.Regular
public import TauCeti.RingTheory.MvPolynomial.Ideal.Inertia

/-!
# Inertia forms of the generic forms

Let `P i`, `i : ι`, be the generic forms of degrees `d i` in the variables `X v`, `v : σ`, with
coefficients in the polynomial ring `k[U]` over a commutative ring `k`. A polynomial `p` is an
inertia form of the `P i` if a power of every variable multiplies it into the ideal `(P)` they
generate. For the generic forms one variable suffices: if `X j ^ N * p ∈ (P)` for one `j`, then
`p` is an inertia form. So the inertia forms are the kernel of the Kronecker substitution with
values in the localization away from `X j`, which solves the equations `P i = 0` for the
coefficients of the pure powers of `X j`, and over a domain they form a prime ideal, as soon as
there is a variable. Without variables every polynomial is an inertia form.

For as many generic forms as variables, the universal resultant is meant to generate the
degree-zero part of this prime ideal, the resultant ideal.

## Main results

* `TauCeti.MvPolynomial.mem_inertiaIdeal_genericForm_iff`,
  `TauCeti.MvPolynomial.mem_resultantIdeal_genericForm_iff`: one variable suffices to test whether a
  polynomial is an inertia form of the generic forms, or a coefficient lies in their resultant
  ideal.
* `TauCeti.MvPolynomial.inertiaIdeal_genericForm_eq_ker_kroneckerAlgHom`: the inertia forms of the
  generic forms are the kernel of the Kronecker substitution with values in the localization away
  from any variable.
* `TauCeti.MvPolynomial.isPrime_inertiaIdeal_genericForm`,
  `TauCeti.MvPolynomial.isPrime_resultantIdeal_genericForm`: over a domain, and with at least one
  variable, the inertia forms of the generic forms, and their degree-zero part, form prime ideals.

## Implementation notes

For each variable `X j`, the polynomials `p` with `X j ^ N * p ∈ (P)` for some `N` form the kernel
of the Kronecker substitution to the localization away from `X j`. In that localization every
variable is a nonzerodivisor, so a variable `X i` multiplies no polynomial outside this kernel into
it. Taking `X i` to be another variable `X l`, a polynomial with `X l ^ N * p ∈ (P)` has
`X l ^ N * p` in the kernel, hence lies in it: the kernels for `X j` and `X l` coincide.

## References

* L. Busé, J.-P. Jouanolou, *A computational approach to the discriminant of homogeneous
  polynomials*, arXiv:1210.4697, §2.1, (2.1.1)–(2.1.4).
* L. Busé, *Elimination theory in codimension one and applications*, INRIA Research Report RR-5918
  (2006), HAL inria-00077120v3, Lemma 3.10 and (3.3).
-/

public section

open MvPolynomial

namespace TauCeti.MvPolynomial

variable {k σ ι : Type*} [CommRing k] [Fintype σ] [DecidableEq σ] {d : ι → ℕ}

/-- A variable `X i` multiplies no polynomial outside the ideal of the `p` with
`X j ^ N * p ∈ (P)` for some `N` into it: this ideal is the kernel of the Kronecker substitution
with values in the localization away from `X j`, in which `X i` is a nonzerodivisor. -/
private theorem exists_X_pow_mul_mem_span_genericForm_of_X_pow_mul (i j : σ) (m : ℕ)
    {p : MvPolynomial σ (CoeffRing k σ d)}
    (h : ∃ n : ℕ, X j ^ n * (X i ^ m * p) ∈ Ideal.span (Set.range (genericForm k d))) :
    ∃ n : ℕ, X j ^ n * p ∈ Ideal.span (Set.range (genericForm k d)) := by
  let x : MvPolynomial σ (CoeffRing k σ d) := X j
  let L := Localization.Away x
  rw [← Set.image_univ] at h ⊢
  have h' := (kroneckerAlgHom_eq_zero_iff Set.univ L j).mpr h
  rw [map_mul, map_pow, kroneckerAlgHom_X, ← map_pow] at h'
  refine (kroneckerAlgHom_eq_zero_iff Set.univ L j).mp
    ((mul_left_mem_nonZeroDivisors_eq_zero_iff ?_).mp h')
  exact IsLocalization.map_nonZeroDivisors_le (.powers x) L
    (Submonoid.mem_map_of_mem _ (isRegular_X_pow m).mem_nonZeroDivisors)

/-- **One variable suffices for the generic forms.** A polynomial is an inertia form of the
generic forms if and only if a power of one given variable `X j` multiplies it into the ideal of
the forms. The degrees are arbitrary. -/
theorem mem_inertiaIdeal_genericForm_iff (j : σ) {p : MvPolynomial σ (CoeffRing k σ d)} :
    p ∈ inertiaIdeal (genericForm k d) ↔
      ∃ n : ℕ, X j ^ n * p ∈ Ideal.span (Set.range (genericForm k d)) := by
  rw [inertiaIdeal_def, idealOfVars,
    Ideal.mem_iSup_colon_pow_span_range_iff_forall_exists _ X p (fg_idealOfVars σ _)]
  exact ⟨fun h ↦ h j, fun ⟨n, hn⟩ i ↦
    exists_X_pow_mul_mem_span_genericForm_of_X_pow_mul j i n ⟨0, by rwa [pow_zero, one_mul]⟩⟩

/-- **One variable suffices for the resultant ideal of the generic forms.** A coefficient lies in
the resultant ideal of the generic forms if and only if a power of one given variable `X j`
multiplies its constant polynomial into the ideal of the forms. -/
theorem mem_resultantIdeal_genericForm_iff (j : σ) (a : CoeffRing k σ d) :
    a ∈ resultantIdeal (genericForm k d) ↔
      ∃ n : ℕ, X j ^ n * C a ∈ Ideal.span (Set.range (genericForm k d)) := by
  rw [← C_mem_inertiaIdeal_iff, mem_inertiaIdeal_genericForm_iff j]

/-- **The Kronecker substitution.** The inertia forms of the generic forms are the kernel of the
Kronecker substitution with values in the localization away from any variable `X j`, which solves
the equations `P i = 0` for the coefficients of the pure powers of `X j`. -/
theorem inertiaIdeal_genericForm_eq_ker_kroneckerAlgHom (L : Type*) [CommRing L]
    [Algebra (MvPolynomial σ (CoeffRing k σ d)) L] [Algebra k L]
    [IsScalarTower k (MvPolynomial σ (CoeffRing k σ d)) L] (j : σ)
    [IsLocalization.Away (X j : MvPolynomial σ (CoeffRing k σ d)) L] :
    inertiaIdeal (genericForm k d) =
      RingHom.ker (kroneckerAlgHom (k := k) (d := d) Set.univ L j :
        MvPolynomial σ (CoeffRing k σ d) →+* L) := by
  ext p
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, kroneckerAlgHom_eq_zero_iff, Set.image_univ,
    mem_inertiaIdeal_genericForm_iff j]

/-- Over a domain, and with at least one variable, the inertia forms of the generic forms form a
prime ideal. -/
theorem isPrime_inertiaIdeal_genericForm [IsDomain k] [Nonempty σ] :
    (inertiaIdeal (genericForm (σ := σ) k d)).IsPrime := by
  obtain ⟨j⟩ : Nonempty σ := inferInstance
  let L := Localization.Away (X j : MvPolynomial σ (CoeffRing k σ d))
  have : IsDomain L := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero j))
  rw [inertiaIdeal_genericForm_eq_ker_kroneckerAlgHom L j]
  exact RingHom.ker_isPrime _

/-- Over a domain, and with at least one variable, the resultant ideal of the generic forms, the
degree-zero part of their inertia ideal, is prime. -/
theorem isPrime_resultantIdeal_genericForm [IsDomain k] [Nonempty σ] :
    (resultantIdeal (genericForm (σ := σ) k d)).IsPrime := by
  rw [resultantIdeal_def]
  exact isPrime_inertiaIdeal_genericForm.comap C

end TauCeti.MvPolynomial

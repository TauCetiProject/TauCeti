/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Spectrum.Prime.BasicCondition

/-!
# Polynomial presentations of basic conditions and their certificates

Let `c = (a, s)` be a basic condition on a commutative ring `A`. Its coordinate ring
`(A ⧸ a)[1/s]` is the quotient of the polynomial ring `A[z]` in one variable by the ideal
`(a, s z - 1)`, with `z` mapping to the inverse of `s`. So an element of the coordinate ring is
represented by a polynomial in `A[z]`, and two representatives give the same element exactly when
their difference lies in `(a, s z - 1)`.

When the equations are given by finitely many generators `g₁, …, gₙ`, membership of `f` in
`(g₁, …, gₙ, s z - 1)` is witnessed by finitely many polynomials `h₁, …, hₙ, h` with
`∑ hᵢ gᵢ + h (s z - 1) = f`. Such a combination is a finite certificate. For a parameter ring
`A = k[u]` over a field it is a finite list of polynomials in `u` and `z` over `k`, and checking
it means expanding one polynomial identity. This file proves that each kind of certificate is
sound, and that it exists whenever the property it certifies holds:

* a combination for `f - g` certifies that the representatives `f` and `g` give the same element
  of the coordinate ring;
* combinations for the coefficients of two polynomials over `A[z]`, at the finitely many
  exponents of their supports, certify that the two give the same polynomial over the coordinate
  ring;
* a combination for `1` certifies that the condition is empty, since a nonzero ring has a prime
  ideal;
* emptiness witnesses for the pairwise intersections certify that finitely many conditions are
  pairwise disjoint;
* emptiness witnesses for the pieces of the expanded intersection of the complements
  `V(s) ∪ ⋃ i, D(gᵢ)` certify that finitely many conditions cover the prime spectrum.

## Main definitions

* `TauCeti.BasicCondition.presentationIdeal`: the ideal `(a, s z - 1)` of `A[z]`.
* `TauCeti.BasicCondition.presentationHom`: the ring map `A[z] → (A ⧸ a)[1/s]` sending `z` to
  the inverse of `s`.
* `TauCeti.BasicCondition.presentationEquiv`: the `A`-algebra isomorphism
  `A[z] ⧸ (a, s z - 1) ≃ₐ[A] (A ⧸ a)[1/s]`.
* `TauCeti.BasicCondition.Presentation`: a basic condition given by a family of generators of the
  equations and the inequation.
* `PrimeSpectrum.BasicConstructibleSetData.toPresentation`: Mathlib's data of a basic
  constructible set, as a presentation.
* `TauCeti.BasicCondition.Presentation.Combination`: an expression of a polynomial of `A[z]` as a
  combination of the relations `gᵢ` and `s z - 1`.
* `TauCeti.BasicCondition.Presentation.PolynomialEqCertificate`,
  `TauCeti.BasicCondition.Presentation.DisjointnessCertificate`,
  `TauCeti.BasicCondition.Presentation.CoverageCertificate`: certificates for equality of
  polynomials over the coordinate ring, for pairwise disjointness and for coverage.

## Main statements

* `TauCeti.BasicCondition.ker_presentationHom`: the kernel of `A[z] → (A ⧸ a)[1/s]` is
  `(a, s z - 1)`.
* `TauCeti.BasicCondition.carrier_eq_empty_iff_one_mem_presentationIdeal`: the condition is empty
  exactly when `1 ∈ (a, s z - 1)`.
* `TauCeti.BasicCondition.Presentation.nonempty_combination_iff_presentationHom_eq_zero`,
  `TauCeti.BasicCondition.Presentation.nonempty_combination_sub_iff`,
  `TauCeti.BasicCondition.Presentation.nonempty_polynomialEqCertificate_iff`,
  `TauCeti.BasicCondition.Presentation.exists_nonempty_polynomialEqCertificate_sum_iff`,
  `TauCeti.BasicCondition.Presentation.nonempty_combination_one_iff`,
  `TauCeti.BasicCondition.Presentation.nonempty_disjointnessCertificate_iff` and
  `TauCeti.BasicCondition.Presentation.nonempty_coverageCertificate_iff`: soundness and existence
  of the certificates.

## References

* Volker Weispfenning, *Comprehensive Gröbner bases*, J. Symbolic Comput. 14 (1992), 1-29.
  The parameter conditions there are finite conjunctions of equations and inequations.
* The ideal `(a, s z - 1)` is the one of the Rabinowitsch trick: `1 ∈ (a, s z - 1)` exactly when
  some power of `s` lies in `a` (`Ideal.mem_comap_C_map_C_sup_span_C_mul_X_sub_one_iff`).
-/

public section

open Polynomial PrimeSpectrum

namespace TauCeti.BasicCondition

variable {A : Type*} [CommRing A] (c : BasicCondition A)

/-! ### The coordinate ring as a quotient of `A[z]` -/

/-- The ideal `(a, s z - 1)` of `A[z]` whose quotient is the coordinate ring `(A ⧸ a)[1/s]`. -/
noncomputable def presentationIdeal : Ideal A[X] :=
  c.equations.map C ⊔ Ideal.span {C c.inequation * X - 1}

theorem presentationIdeal_def :
    c.presentationIdeal = c.equations.map C ⊔ Ideal.span {C c.inequation * X - 1} := by
  rw [presentationIdeal]

/-- The equations, as constant polynomials, lie in the presentation ideal. -/
theorem C_mem_presentationIdeal {x : A} (hx : x ∈ c.equations) : C x ∈ c.presentationIdeal :=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem C hx)

/-- The relation `s z - 1` lies in the presentation ideal. -/
theorem C_inequation_mul_X_sub_one_mem_presentationIdeal :
    C c.inequation * X - 1 ∈ c.presentationIdeal :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The ring map `A[z] → (A ⧸ a)[1/s]` that is the coefficient map on constants and sends `z` to
the inverse of `s`. -/
noncomputable def presentationHom : A[X] →+* c.coordinateRing :=
  eval₂RingHom c.coefficientMap
    (IsLocalization.Away.invSelf (Ideal.Quotient.mk c.equations c.inequation))

/-- The presentation map sends a constant to its image under the coefficient map. -/
@[simp]
theorem presentationHom_C (x : A) : c.presentationHom (C x) = c.coefficientMap x := by
  rw [presentationHom, coe_eval₂RingHom, eval₂_C]

/-- The presentation map sends `z` to an inverse of the inequation. -/
@[simp]
theorem coefficientMap_inequation_mul_presentationHom_X :
    c.coefficientMap c.inequation * c.presentationHom X = 1 := by
  rw [presentationHom, coe_eval₂RingHom, eval₂_X, coefficientMap_apply]
  exact IsLocalization.Away.mul_invSelf _

private theorem presentationHom_algebraMap (x : A) :
    c.presentationHom (algebraMap A A[X] x) = algebraMap A c.coordinateRing x := by
  rw [algebraMap_eq, presentationHom_C, algebraMap_eq_coefficientMap]

/-- The presentation ideal lies in the kernel of the presentation map. -/
theorem presentationIdeal_le_ker : c.presentationIdeal ≤ RingHom.ker c.presentationHom := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) ((Ideal.span_singleton_le_iff_mem
    _).mpr ?_)
  · simp [RingHom.mem_ker, c.coefficientMap_eq_zero_of_mem hx]
  · simp [RingHom.mem_ker]

/-- In `A[z] ⧸ (a, s z - 1)` the class of `z` is an inverse of the class of `s`. -/
private theorem mk_C_inequation_mul_mk_X :
    Ideal.Quotient.mk c.presentationIdeal (C c.inequation) *
      Ideal.Quotient.mk c.presentationIdeal X = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk c.presentationIdeal), Ideal.Quotient.eq]
  exact c.C_inequation_mul_X_sub_one_mem_presentationIdeal

/-- The inverse of the presentation isomorphism: the map out of the coordinate ring that the
universal property gives for the quotient map `A → A[z] ⧸ (a, s z - 1)`. -/
private noncomputable def presentationInv :
    c.coordinateRing →+* A[X] ⧸ c.presentationIdeal :=
  c.lift ((Ideal.Quotient.mk c.presentationIdeal).comp C)
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (c.C_mem_presentationIdeal hx))
    (IsUnit.of_mul_eq_one (Ideal.Quotient.mk c.presentationIdeal X) c.mk_C_inequation_mul_mk_X)

private theorem presentationInv_coefficientMap (x : A) :
    c.presentationInv (c.coefficientMap x) = Ideal.Quotient.mk c.presentationIdeal (C x) := by
  rw [presentationInv, lift_coefficientMap, RingHom.comp_apply]

private theorem presentationInv_presentationHom (f : A[X]) :
    c.presentationInv (c.presentationHom f) = Ideal.Quotient.mk c.presentationIdeal f := by
  -- Both sides are ring maps of `f`, so it suffices to compare them on constants and on `z`.
  suffices h : c.presentationInv.comp c.presentationHom =
      Ideal.Quotient.mk c.presentationIdeal from congrArg (· f) h
  refine Polynomial.ringHom_ext (fun x ↦ ?_) ?_
  · simp [presentationInv_coefficientMap]
  · -- `presentationInv` sends the inverse of `s` to an inverse of the class of `C s`, and the
    -- class of `z` is one too.
    have h₁ := congrArg c.presentationInv c.coefficientMap_inequation_mul_presentationHom_X
    rw [map_mul, map_one, presentationInv_coefficientMap] at h₁
    rw [RingHom.comp_apply]
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact h₁) c.mk_C_inequation_mul_mk_X

/-- The ring map out of the quotient `A[z] ⧸ (a, s z - 1)` induced by the presentation map. -/
private noncomputable def presentationQuotientHom :
    A[X] ⧸ c.presentationIdeal →+* c.coordinateRing :=
  Ideal.Quotient.lift c.presentationIdeal c.presentationHom fun _ hf ↦
    RingHom.mem_ker.mp (c.presentationIdeal_le_ker hf)

private theorem presentationQuotientHom_mk (f : A[X]) :
    c.presentationQuotientHom (Ideal.Quotient.mk c.presentationIdeal f) = c.presentationHom f := by
  rw [presentationQuotientHom, Ideal.Quotient.lift_mk]

/-- The coordinate ring `(A ⧸ a)[1/s]` is the quotient of `A[z]` by `(a, s z - 1)`. -/
noncomputable def presentationEquiv :
    (A[X] ⧸ c.presentationIdeal) ≃ₐ[A] c.coordinateRing :=
  AlgEquiv.ofCommutes
    (RingEquiv.ofRingHom c.presentationQuotientHom c.presentationInv
      (c.ringHom_ext (RingHom.ext fun x ↦ by
        simp [presentationInv_coefficientMap, presentationQuotientHom_mk]))
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun f ↦ by
        simp [presentationQuotientHom_mk, presentationInv_presentationHom])))
    fun x ↦ by
      rw [RingEquiv.ofRingHom_apply, ← Ideal.Quotient.mk_algebraMap, presentationQuotientHom_mk,
        presentationHom_algebraMap]

/-- The presentation isomorphism sends the class of `f` to its image under the presentation
map. -/
@[simp]
theorem presentationEquiv_mk (f : A[X]) :
    c.presentationEquiv (Ideal.Quotient.mk c.presentationIdeal f) = c.presentationHom f :=
  c.presentationQuotientHom_mk f

/-- The presentation map is surjective. -/
theorem presentationHom_surjective : Function.Surjective c.presentationHom := by
  intro y
  obtain ⟨x, rfl⟩ := c.presentationEquiv.surjective y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨f, (c.presentationEquiv_mk f).symm⟩

/-- The kernel of the presentation map `A[z] → (A ⧸ a)[1/s]` is the ideal `(a, s z - 1)`. -/
theorem ker_presentationHom : RingHom.ker c.presentationHom = c.presentationIdeal := by
  ext f
  rw [RingHom.mem_ker, ← c.presentationEquiv_mk, map_eq_zero_iff _ c.presentationEquiv.injective,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Two polynomials of `A[z]` represent the same element of the coordinate ring exactly when their
difference lies in `(a, s z - 1)`. -/
theorem presentationHom_eq_presentationHom_iff {f g : A[X]} :
    c.presentationHom f = c.presentationHom g ↔ f - g ∈ c.presentationIdeal := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_presentationHom]

/-- Two polynomials over `A[z]` have the same image over the coordinate ring exactly when the
differences of their coefficients lie in `(a, s z - 1)`. -/
theorem map_presentationHom_eq_map_presentationHom_iff {σ : Type*} {F G : MvPolynomial σ A[X]} :
    MvPolynomial.map c.presentationHom F = MvPolynomial.map c.presentationHom G ↔
      ∀ m, F.coeff m - G.coeff m ∈ c.presentationIdeal := by
  simp only [MvPolynomial.ext_iff, MvPolynomial.coeff_map,
    presentationHom_eq_presentationHom_iff]

/-- A polynomial over `A`, viewed over `A[z]` through the constants, maps along the presentation
map to its image under the coefficient map. -/
@[simp]
theorem map_presentationHom_map_C {σ : Type*} (f : MvPolynomial σ A) :
    MvPolynomial.map c.presentationHom (MvPolynomial.map C f) =
      MvPolynomial.map c.coefficientMap f := by
  rw [MvPolynomial.map_map]
  exact congrArg (MvPolynomial.map · f) (RingHom.ext c.presentationHom_C)

/-- A basic condition is empty exactly when `1` lies in the ideal `(a, s z - 1)` of `A[z]`. -/
theorem carrier_eq_empty_iff_one_mem_presentationIdeal :
    c.carrier = ∅ ↔ 1 ∈ c.presentationIdeal := by
  rw [← subsingleton_coordinateRing_iff, ← sub_zero (1 : A[X]),
    ← presentationHom_eq_presentationHom_iff, map_one, map_zero]
  exact subsingleton_iff_zero_eq_one.symm.trans eq_comm

/-! ### Finite presentations and combinations -/

/-- A basic condition presented by a family of generators of its equations and its inequation.
For a finite family this is the finite data from which certificates are built. -/
@[ext]
structure Presentation (A : Type*) (ι : Type*) where
  /-- The generators of the ideal of equations. -/
  equations : ι → A
  /-- The element that does not vanish on the condition. -/
  inequation : A

namespace Presentation

variable {ι : Type*} (P : Presentation A ι)

/-- The basic condition `(span {gᵢ}, s)` that a presentation describes. -/
def toBasicCondition : BasicCondition A :=
  ⟨Ideal.span (Set.range P.equations), P.inequation⟩

@[simp]
theorem toBasicCondition_equations :
    P.toBasicCondition.equations = Ideal.span (Set.range P.equations) := (rfl)

@[simp]
theorem toBasicCondition_inequation : P.toBasicCondition.inequation = P.inequation := (rfl)

/-- A prime satisfies a presented condition when it contains every generator of the equations and
misses the inequation. -/
theorem mem_carrier_toBasicCondition {p : PrimeSpectrum A} :
    p ∈ P.toBasicCondition.carrier ↔
      (∀ i, P.equations i ∈ p.asIdeal) ∧ P.inequation ∉ p.asIdeal := by
  simp [Ideal.span_le, Set.range_subset_iff]

/-- The kernel of a ring map `ψ` to a semiring without zero divisors lies in a presented condition
exactly when `ψ` kills the generators of the equations and not the inequation. This is the form of
`TauCeti.BasicCondition.mem_carrier_ker_iff` in terms of the generators. -/
theorem mem_carrier_toBasicCondition_ker_iff {K : Type*} [Semiring K] [Nontrivial K]
    [NoZeroDivisors K] (ψ : A →+* K) :
    (⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ : PrimeSpectrum A) ∈ P.toBasicCondition.carrier ↔
      (∀ i, ψ (P.equations i) = 0) ∧ ψ P.inequation ≠ 0 := by
  rw [mem_carrier_toBasicCondition]
  simp only [RingHom.mem_ker]

/-- The presentation ideal of a presented condition is spanned by the generators of the equations
and the relation `s z - 1`. -/
theorem presentationIdeal_toBasicCondition :
    P.toBasicCondition.presentationIdeal =
      Ideal.span (insert (C P.inequation * X - 1) (Set.range fun i ↦ C (P.equations i))) := by
  simp only [presentationIdeal_def, toBasicCondition_equations, toBasicCondition_inequation,
    Ideal.map_span, ← Set.range_comp, Function.comp_def, Ideal.span_insert, sup_comm]

omit [CommRing A] in
/-- Mathlib's data `(f, g₁, …, gₙ)` of a basic constructible set, as the presentation of the
condition `(span {gᵢ}, f)`, so that certificates apply to it. -/
def _root_.PrimeSpectrum.BasicConstructibleSetData.toPresentation
    (C : BasicConstructibleSetData A) : Presentation A (Fin C.n) :=
  ⟨C.g, C.f⟩

omit [CommRing A] in
@[simp]
theorem _root_.PrimeSpectrum.BasicConstructibleSetData.toPresentation_equations
    (C : BasicConstructibleSetData A) : C.toPresentation.equations = C.g := (rfl)

omit [CommRing A] in
@[simp]
theorem _root_.PrimeSpectrum.BasicConstructibleSetData.toPresentation_inequation
    (C : BasicConstructibleSetData A) : C.toPresentation.inequation = C.f := (rfl)

/-- The condition presented by the data of a basic constructible set has that set as carrier. -/
theorem _root_.PrimeSpectrum.BasicConstructibleSetData.carrier_toBasicCondition_toPresentation
    (C : BasicConstructibleSetData A) : C.toPresentation.toBasicCondition.carrier = C.toSet :=
  C.toSet_eq_carrier.symm

/-! ### Intersections -/

variable {κ : Type*}

/-- The presentation `(g ⊔ g', s s')` of the intersection of two presented conditions. -/
def inter (Q : Presentation A κ) : Presentation A (ι ⊕ κ) :=
  ⟨Sum.elim P.equations Q.equations, P.inequation * Q.inequation⟩

@[simp]
theorem inter_equations (Q : Presentation A κ) :
    (P.inter Q).equations = Sum.elim P.equations Q.equations := (rfl)

@[simp]
theorem inter_inequation (Q : Presentation A κ) :
    (P.inter Q).inequation = P.inequation * Q.inequation := (rfl)

/-- The presented intersection has as carrier the intersection of the carriers. -/
@[simp]
theorem carrier_inter (Q : Presentation A κ) :
    (P.inter Q).toBasicCondition.carrier =
      P.toBasicCondition.carrier ∩ Q.toBasicCondition.carrier := by
  -- Both sides are carriers of `(span (range g) ⊔ span (range g'), s * s')`.
  rw [← carrier_sup_mul]
  simp only [toBasicCondition, inter_equations, inter_inequation, Set.Sum.elim_range,
    Ideal.span_union]

section Combination

variable [Fintype ι]

/-- An expression `∑ i, hᵢ gᵢ + h (s z - 1) = f` of a polynomial `f` of `A[z]` in terms of the
generators `gᵢ` of the equations and the relation `s z - 1`. It certifies that `f` lies in the
presentation ideal (`TauCeti.BasicCondition.Presentation.nonempty_combination_iff`). -/
structure Combination (f : A[X]) where
  /-- The coefficient of each generator of the equations. -/
  coeff : ι → A[X]
  /-- The coefficient of the relation `s z - 1`. -/
  relationCoeff : A[X]
  sum_add_eq : ∑ i, coeff i * C (P.equations i) + relationCoeff * (C P.inequation * X - 1) = f

variable {P}

/-- A combination certifies membership in the presentation ideal. -/
theorem Combination.mem_presentationIdeal {f : A[X]} (w : P.Combination f) :
    f ∈ P.toBasicCondition.presentationIdeal := by
  rw [← w.sum_add_eq]
  refine add_mem (sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (C_mem_presentationIdeal _ ?_))
    (Ideal.mul_mem_left _ _ (C_inequation_mul_X_sub_one_mem_presentationIdeal _))
  exact Ideal.subset_span (Set.mem_range_self i)

/-- A polynomial of `A[z]` has a combination exactly when it lies in the presentation ideal. -/
theorem nonempty_combination_iff {f : A[X]} :
    Nonempty (P.Combination f) ↔ f ∈ P.toBasicCondition.presentationIdeal := by
  refine ⟨fun ⟨w⟩ ↦ w.mem_presentationIdeal, fun hf ↦ ?_⟩
  rw [presentationIdeal_toBasicCondition, Ideal.mem_span_insert] at hf
  obtain ⟨k, g, hg, rfl⟩ := hf
  obtain ⟨h, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hg
  exact ⟨⟨h, k, add_comm _ _⟩⟩

/-- A combination for `f` certifies that `f` represents zero in the coordinate ring. -/
theorem Combination.presentationHom_eq_zero {f : A[X]} (w : P.Combination f) :
    P.toBasicCondition.presentationHom f = 0 := by
  rw [← RingHom.mem_ker, ker_presentationHom]
  exact w.mem_presentationIdeal

/-- A coefficient of a polynomial over `A[z]` maps to zero in the coordinate ring if it has a
combination whenever it is nonzero. -/
theorem coeff_map_presentationHom_eq_zero {σ : Type*} {F : MvPolynomial σ A[X]} {β : σ →₀ ℕ}
    (h : β ∈ F.support → P.Combination (F.coeff β)) :
    (MvPolynomial.map P.toBasicCondition.presentationHom F).coeff β = 0 := by
  rw [MvPolynomial.coeff_map]
  by_cases hβ : β ∈ F.support
  · exact (h hβ).presentationHom_eq_zero
  · rw [MvPolynomial.notMem_support_iff.1 hβ, map_zero]

/-- A polynomial of `A[z]` has a combination exactly when it represents zero in the coordinate
ring. -/
theorem nonempty_combination_iff_presentationHom_eq_zero {f : A[X]} :
    Nonempty (P.Combination f) ↔ P.toBasicCondition.presentationHom f = 0 := by
  rw [nonempty_combination_iff, ← ker_presentationHom, RingHom.mem_ker]

/-! ### Equality certificates -/

/-- A combination for `f - g` certifies that `f` and `g` represent the same element of the
coordinate ring. -/
theorem Combination.presentationHom_eq {f g : A[X]} (w : P.Combination (f - g)) :
    P.toBasicCondition.presentationHom f = P.toBasicCondition.presentationHom g :=
  (presentationHom_eq_presentationHom_iff _).mpr w.mem_presentationIdeal

/-- Two polynomials of `A[z]` represent the same element of the coordinate ring exactly when their
difference has a combination. -/
theorem nonempty_combination_sub_iff {f g : A[X]} :
    Nonempty (P.Combination (f - g)) ↔
      P.toBasicCondition.presentationHom f = P.toBasicCondition.presentationHom g := by
  rw [nonempty_combination_iff, presentationHom_eq_presentationHom_iff]

variable (P) in
/-- A certificate that two polynomials over `A[z]` have the same image over the coordinate ring: a
combination for the difference of their coefficients at each exponent of their supports. -/
structure PolynomialEqCertificate {σ : Type*} [DecidableEq σ] (F G : MvPolynomial σ A[X]) where
  /-- The combination for the difference of the coefficients at an exponent of the supports. -/
  combination : ∀ m ∈ F.support ∪ G.support, P.Combination (F.coeff m - G.coeff m)

/-- A polynomial equality certificate shows that the two polynomials have the same image over the
coordinate ring. -/
theorem PolynomialEqCertificate.map_eq {σ : Type*} [DecidableEq σ] {F G : MvPolynomial σ A[X]}
    (w : P.PolynomialEqCertificate F G) :
    MvPolynomial.map P.toBasicCondition.presentationHom F =
      MvPolynomial.map P.toBasicCondition.presentationHom G := by
  refine (map_presentationHom_eq_map_presentationHom_iff _).mpr fun m ↦ ?_
  by_cases hm : m ∈ F.support ∪ G.support
  · exact (w.combination m hm).mem_presentationIdeal
  · simp only [Finset.mem_union, MvPolynomial.mem_support_iff, not_or, not_not] at hm
    simp [hm.1, hm.2]

/-- Two polynomials over `A[z]` have the same image over the coordinate ring exactly when they
have a polynomial equality certificate. -/
theorem nonempty_polynomialEqCertificate_iff {σ : Type*} [DecidableEq σ]
    {F G : MvPolynomial σ A[X]} :
    Nonempty (P.PolynomialEqCertificate F G) ↔
      MvPolynomial.map P.toBasicCondition.presentationHom F =
        MvPolynomial.map P.toBasicCondition.presentationHom G := by
  refine ⟨fun ⟨w⟩ ↦ w.map_eq, fun h ↦ ?_⟩
  rw [map_presentationHom_eq_map_presentationHom_iff] at h
  exact ⟨⟨fun m _ ↦ (nonempty_combination_iff.mpr (h m)).some⟩⟩

/-- A polynomial `F` over `A[z]` has a certified expression `∑ i, cᵢ Gᵢ` in terms of finitely many
polynomials `Gᵢ` exactly when its image over the coordinate ring lies in the ideal generated by the
images of the `Gᵢ`. -/
theorem exists_nonempty_polynomialEqCertificate_sum_iff {σ ν : Type*} [DecidableEq σ] [Fintype ν]
    {F : MvPolynomial σ A[X]} {G : ν → MvPolynomial σ A[X]} :
    (∃ c : ν → MvPolynomial σ A[X], Nonempty (P.PolynomialEqCertificate F (∑ i, c i * G i))) ↔
      MvPolynomial.map P.toBasicCondition.presentationHom F ∈
        Ideal.span (Set.range fun i ↦
          MvPolynomial.map P.toBasicCondition.presentationHom (G i)) := by
  simp only [nonempty_polynomialEqCertificate_iff, map_sum, map_mul,
    Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, hc.symm⟩
  · rintro ⟨c, hc⟩
    choose c' hc' using fun i ↦ MvPolynomial.map_surjective (σ := σ) _
      P.toBasicCondition.presentationHom_surjective (c i)
    exact ⟨c', by simp only [hc', hc]⟩

/-! ### Emptiness witnesses -/

/-- A combination for `1` is an emptiness witness: it certifies that the condition is empty. -/
theorem Combination.carrier_eq_empty (w : P.Combination 1) : P.toBasicCondition.carrier = ∅ :=
  (carrier_eq_empty_iff_one_mem_presentationIdeal _).mpr w.mem_presentationIdeal

/-- A presented condition is empty exactly when it has an emptiness witness, a combination
for `1`. -/
theorem nonempty_combination_one_iff :
    Nonempty (P.Combination 1) ↔ P.toBasicCondition.carrier = ∅ := by
  rw [nonempty_combination_iff, carrier_eq_empty_iff_one_mem_presentationIdeal]

/-- The identity `1 = z a - (a z - 1)` is an emptiness witness for `V(a) ∩ D(a)`, presented as the
intersection of `V(a) = (a, 1)` with `D(a) = (∅, a)`. -/
example (a : A) :
    ((⟨![a], 1⟩ : Presentation A (Fin 1)).inter (⟨Fin.elim0, a⟩ : Presentation A (Fin 0))
      ).toBasicCondition.carrier = ∅ :=
  Combination.carrier_eq_empty
    { coeff := Sum.elim ![X] Fin.elim0
      relationCoeff := -1
      sum_add_eq := by simp [Fintype.sum_sum_type] }

end Combination

/-! ### Disjointness certificates -/

variable {J : Type*} {ι : J → Type*}

section Disjointness

variable [∀ j, Fintype (ι j)]

/-- A certificate that finitely many presented conditions are pairwise disjoint: an emptiness
witness for the intersection of each pair of distinct conditions. -/
structure DisjointnessCertificate (P : ∀ j, Presentation A (ι j)) where
  /-- The emptiness witness for the intersection of two distinct conditions. -/
  combination : ∀ j k, j ≠ k → ((P j).inter (P k)).Combination 1

/-- A disjointness certificate shows that the conditions are pairwise disjoint. -/
theorem DisjointnessCertificate.pairwise_disjoint {P : ∀ j, Presentation A (ι j)}
    (w : DisjointnessCertificate P) :
    Pairwise fun j k ↦ Disjoint (P j).toBasicCondition.carrier (P k).toBasicCondition.carrier :=
  fun j k hjk ↦ Set.disjoint_iff_inter_eq_empty.mpr
    ((carrier_inter (P j) (P k)) ▸ (w.combination j k hjk).carrier_eq_empty)

/-- Presented conditions are pairwise disjoint exactly when they have a disjointness
certificate. -/
theorem nonempty_disjointnessCertificate_iff {P : ∀ j, Presentation A (ι j)} :
    Nonempty (DisjointnessCertificate P) ↔ Pairwise fun j k ↦
      Disjoint (P j).toBasicCondition.carrier (P k).toBasicCondition.carrier := by
  refine ⟨fun ⟨w⟩ ↦ w.pairwise_disjoint, fun h ↦ ⟨⟨fun j k hjk ↦ ?_⟩⟩⟩
  refine (nonempty_combination_one_iff.mpr ?_).some
  rw [carrier_inter, ← Set.disjoint_iff_inter_eq_empty]
  exact h hjk

end Disjointness

/-! ### Coverage certificates -/

variable [Fintype J]

/-- The complement of the condition `(span {gᵢ}, s)` is `V(s) ∪ ⋃ i, D(gᵢ)`
(`TauCeti.BasicCondition.compl_carrier_of_eq_span`). Distributing the
intersection over `j` of these complements over the unions gives one piece for each choice
`φ j`, either `V(s_j)` (for `none`) or `D(g_{j, i})` (for `some i`). This is the presentation of
the piece for `φ`; its equations at the indices `j` with `φ j = some i` are `0`. -/
def complementPiece (P : ∀ j, Presentation A (ι j)) (φ : ∀ j, Option (ι j)) : Presentation A J :=
  ⟨fun j ↦ (φ j).elim (P j).inequation fun _ ↦ 0, ∏ j, (φ j).elim 1 (P j).equations⟩

@[simp]
theorem complementPiece_equations (P : ∀ j, Presentation A (ι j)) (φ : ∀ j, Option (ι j))
    (j : J) : (complementPiece P φ).equations j = (φ j).elim (P j).inequation fun _ ↦ 0 := (rfl)

@[simp]
theorem complementPiece_inequation (P : ∀ j, Presentation A (ι j)) (φ : ∀ j, Option (ι j)) :
    (complementPiece P φ).inequation = ∏ j, (φ j).elim 1 (P j).equations := (rfl)

/-- A prime lies on the piece for `φ` when, for each `j`, it contains `s_j` if `φ j = none` and
misses `g_{j, i}` if `φ j = some i`. -/
theorem mem_carrier_complementPiece {P : ∀ j, Presentation A (ι j)} {φ : ∀ j, Option (ι j)}
    {p : PrimeSpectrum A} :
    p ∈ (complementPiece P φ).toBasicCondition.carrier ↔
      ∀ j, (φ j).elim ((P j).inequation ∈ p.asIdeal) fun i ↦ (P j).equations i ∉ p.asIdeal := by
  rw [mem_carrier_toBasicCondition]
  simp only [complementPiece_equations, complementPiece_inequation, Ideal.IsPrime.prod_mem_iff,
    not_exists, not_and, ← forall_and]
  refine forall_congr' fun j ↦ ?_
  cases φ j with
  | none => simp [p.isPrime.ne_top', ← Ideal.eq_top_iff_one]
  | some i => simp

/-- Finitely many presented conditions cover the prime spectrum exactly when every piece of the
expanded intersection of their complements is empty. -/
theorem forall_exists_mem_carrier_iff_carrier_complementPiece_eq_empty
    {P : ∀ j, Presentation A (ι j)} :
    (∀ p : PrimeSpectrum A, ∃ j, p ∈ (P j).toBasicCondition.carrier) ↔
      ∀ φ : ∀ j, Option (ι j), (complementPiece P φ).toBasicCondition.carrier = ∅ := by
  -- The part of the complement `V(s_j) ∪ ⋃ i, D(g_{j, i})` of the `j`-th condition indexed by `o`.
  let piece (j : J) (o : Option (ι j)) : Set (PrimeSpectrum A) :=
    o.elim (zeroLocus {(P j).inequation}) fun i ↦ basicOpen ((P j).equations i)
  have hcompl (j : J) : (P j).toBasicCondition.carrierᶜ = ⋃ o, piece j o := by
    rw [compl_carrier_of_eq_span _ (toBasicCondition_equations _), Set.iUnion_option]
    simp only [piece, toBasicCondition_inequation, Option.elim_none, Option.elim_some]
  have hpiece (φ : ∀ j, Option (ι j)) :
      (complementPiece P φ).toBasicCondition.carrier = ⋂ j, piece j (φ j) := by
    ext p
    rw [mem_carrier_complementPiece, Set.mem_iInter]
    refine forall_congr' fun j ↦ ?_
    cases φ j <;> simp [piece]
  -- The conditions cover exactly when the intersection of their complements, which distributes
  -- into the union of the pieces, is empty.
  rw [← Set.iUnion_eq_univ_iff, ← Set.compl_empty_iff, Set.compl_iUnion]
  simp only [hcompl, hpiece]
  rw [show (⋂ j, ⋃ o, piece j o) = ⋃ φ : ∀ j, Option (ι j), ⋂ j, piece j (φ j) from
    iInf_iSup_eq, Set.iUnion_eq_empty]

/-- A certificate that finitely many presented conditions cover the prime spectrum: an emptiness
witness for each piece of the expanded intersection of their complements. -/
structure CoverageCertificate (P : ∀ j, Presentation A (ι j)) where
  /-- The emptiness witness for the piece of the expanded intersection of the complements. -/
  combination : ∀ φ : ∀ j, Option (ι j), (complementPiece P φ).Combination 1

/-- A coverage certificate shows that the conditions cover the prime spectrum. -/
theorem CoverageCertificate.forall_exists_mem_carrier {P : ∀ j, Presentation A (ι j)}
    (w : CoverageCertificate P) (p : PrimeSpectrum A) :
    ∃ j, p ∈ (P j).toBasicCondition.carrier :=
  forall_exists_mem_carrier_iff_carrier_complementPiece_eq_empty.mpr
    (fun φ ↦ (w.combination φ).carrier_eq_empty) p

/-- Finitely many presented conditions cover the prime spectrum exactly when they have a coverage
certificate. -/
theorem nonempty_coverageCertificate_iff {P : ∀ j, Presentation A (ι j)} :
    Nonempty (CoverageCertificate P) ↔
      ∀ p : PrimeSpectrum A, ∃ j, p ∈ (P j).toBasicCondition.carrier := by
  refine ⟨fun ⟨w⟩ ↦ w.forall_exists_mem_carrier, fun h ↦ ⟨⟨fun φ ↦ ?_⟩⟩⟩
  exact (nonempty_combination_one_iff.mpr
    (forall_exists_mem_carrier_iff_carrier_complementPiece_eq_empty.mp h φ)).some

end Presentation

end TauCeti.BasicCondition

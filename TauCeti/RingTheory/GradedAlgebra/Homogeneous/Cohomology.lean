/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Cocycle

/-!
# The group of grading cocycles up to cohomology

Let `A` be a commutative `R`-algebra graded by `ℤ` through `𝒜`, so that the multiplicative group
`𝔾_m` acts on `Spec A` with coaction `ρ = decomposeLaurent 𝒜 : A → A[T;T⁻¹]`. A
`𝔾_m`-linearisation of the trivial line bundle on `Spec A` is a grading cocycle
`u ∈ A[T;T⁻¹]` (`TauCeti.GradedAlgebra.IsGradingCocycle`), and two of them give isomorphic
linearised bundles exactly when they are cohomologous, `ρ(v) u' = v u` for a unit `v` of `A`.
This file shows that these classes form an abelian group, the group law being the tensor product
of linearisations, that is, the product of cocycles, and compares it with the shift classes.

Writing `s` for a second variable, the cocycle identity `u(s t) = ρₜ(u(s)) u(t)` holds in
`A[t;t⁻¹][s;s⁻¹]`, where both sides are multiplicative in `u`. So the cocycles are a subgroup
`gradingCocycles 𝒜` of the units of `A[T;T⁻¹]`, the coboundaries `v ρ(v)⁻¹` form the range of a
homomorphism `gradingCoboundary 𝒜 : Aˣ →* gradingCocycles 𝒜`, and the quotient is
`GradingCohomology 𝒜`, the group of `𝔾_m`-linearisations of the trivial line bundle on `Spec A`
up to isomorphism. Two cocycles have the same class exactly when the gradings of the `A`-module
`A` that they define are isomorphic (`GradingCohomology.mk_eq_mk_iff_exists_linearEquiv`).

The shift `A(d)` is the grading defined by the cocycle `T (-d)` (`shiftCocycle 𝒜 d`). This gives
an injective homomorphism `shiftClassToGradingCohomology 𝒜` from `ShiftClassGroup 𝒜`, and when
`Spec A` is connected it is an isomorphism (`shiftClassGroupEquivGradingCohomology`): every
linearisation of the trivial line bundle is then isomorphic to that of a character.

## Main definitions

* `TauCeti.GradedAlgebra.gradingCocycles 𝒜`: the grading cocycles, as a subgroup of the units of
  `A[T;T⁻¹]`.
* `TauCeti.GradedAlgebra.gradingCoboundary 𝒜`: the coboundary `v ↦ v ρ(v)⁻¹` of a unit of `A`.
* `TauCeti.GradedAlgebra.GradingCohomology 𝒜`: grading cocycles modulo coboundaries.
* `TauCeti.GradedAlgebra.shiftCocycle 𝒜 d`: the cocycle `T (-d)` of the shift `A(d)`.
* `TauCeti.GradedAlgebra.shiftClassToGradingCohomology 𝒜`: the class of the shift `A(d)`, as a
  homomorphism from `ShiftClassGroup 𝒜`.

## Main results

* `TauCeti.GradedAlgebra.GradingCohomology.mk_eq_mk_iff`: two cocycles have the same class iff
  they are cohomologous.
* `TauCeti.GradedAlgebra.GradingCohomology.mk_eq_mk_iff_exists_linearEquiv`: two cocycles have
  the same class iff the gradings they define are isomorphic.
* `TauCeti.GradedAlgebra.shiftClassToGradingCohomology_injective`: distinct shift classes give
  non-isomorphic linearisations.
* `TauCeti.GradedAlgebra.shiftClassGroupEquivGradingCohomology`: on a connected spectrum, the shift
  class group is isomorphic to the group of linearisations of the trivial line bundle.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer (1994),
  Chapter 1, §3.
-/

public section

open DirectSum LaurentPolynomial

namespace TauCeti.GradedAlgebra

noncomputable section

section Semiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜]

/-! ### The cocycle identity in two variables -/

section TwoVariables

variable (A) in
/-- The substitution `u(s) ↦ u(t s)` from `A[s;s⁻¹]` to `A[t;t⁻¹][s;s⁻¹]`, with `t` the inner and
`s` the outer variable: the comultiplication of the Laurent ring. -/
private def comul : A[T;T⁻¹] →+* A[T;T⁻¹][T;T⁻¹] :=
  (rescale A[T;T⁻¹] (genericUnit A)).toRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ C)

private theorem comul_apply (u : A[T;T⁻¹]) :
    comul A u = rescale A[T;T⁻¹] (genericUnit A) (AddMonoidAlgebra.mapRingHom ℤ C u) :=
  (rfl)

private theorem comul_C (a : A) : comul A (C a) = C (C a) := by
  rw [comul_apply, mapRingHom_C, rescale_C]

private theorem coeff_comul (u : A[T;T⁻¹]) (e : ℤ) :
    (comul A u).coeff e = C (u.coeff e) * T e := by
  rw [comul_apply, coeff_rescale, genericUnit_zpow_val, AddMonoidAlgebra.coeff_mapRingHom, mul_comm]

/-- The coaction applied to the coefficients of `u`, times `u`, has the coefficient
`ρ(uₑ) * u` at `sᵉ`. -/
private theorem coeff_mapRingHom_mul_C (u : A[T;T⁻¹]) (e : ℤ) :
    (AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜) u * C u).coeff e =
      decomposeLaurent 𝒜 (u.coeff e) * u := by
  rw [mul_comm, coeff_C_mul, AddMonoidAlgebra.coeff_mapRingHom, coe_decomposeLaurentRingHom,
    mul_comm]

/-- The cocycle identity `u(t s) = ρₜ(u(s)) u(t)` in `A[t;t⁻¹][s;s⁻¹]`, which is multiplicative
in `u`. -/
private theorem isGradingCocycle_iff {u : A[T;T⁻¹]} :
    IsGradingCocycle 𝒜 u ↔
      AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜) u * C u = comul A u ∧
        eval₂ (RingHom.id A) 1 u = 1 := by
  refine ⟨fun h ↦ ⟨LaurentPolynomial.ext fun e ↦ ?_, h.eval₂_one⟩, fun ⟨h, h1⟩ ↦ ⟨fun e ↦ ?_, h1⟩⟩
  · rw [coeff_mapRingHom_mul_C, coeff_comul, h.decomposeLaurent_coeff_mul]
  · have := congrArg (·.coeff e) h
    simpa only [coeff_mapRingHom_mul_C, coeff_comul] using this

/-- The coaction is coassociative: applying it to the coefficients of `ρ(a)` gives `ρ(a)(t s)`. -/
private theorem mapRingHom_decomposeLaurent (a : A) :
    AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜) (decomposeLaurent 𝒜 a) =
      comul A (decomposeLaurent 𝒜 a) := by
  ext e : 1
  rw [coeff_comul, AddMonoidAlgebra.coeff_mapRingHom, coe_decomposeLaurentRingHom,
    coeff_decomposeLaurent, decomposeLaurent_of_mem 𝒜 (decompose 𝒜 a e).property]

end TwoVariables

/-! ### Cocycles and coboundaries -/

/-- The grading cocycles for `𝒜`, the `𝔾_m`-linearisations of the trivial line bundle on
`Spec A`, as a subgroup of the units of `A[T;T⁻¹]`. The product of two cocycles is the cocycle
of the tensor product of the linearisations. -/
def gradingCocycles : Subgroup A[T;T⁻¹]ˣ where
  carrier := {u | IsGradingCocycle 𝒜 u}
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, isGradingCocycle_iff] at hu hv ⊢
    simp only [Units.val_mul, map_mul]
    rw [← hu.1, ← hv.1, hu.2, hv.2, one_mul]
    exact ⟨by ring, rfl⟩
  one_mem' := by simpa using isGradingCocycle_T 𝒜 0
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq, isGradingCocycle_iff] at hu ⊢
    -- The identity for `u` is an identity of units in `A[t;t⁻¹][s;s⁻¹]`; invert it.
    have h : Units.map (C : A[T;T⁻¹] →+* A[T;T⁻¹][T;T⁻¹]).toMonoidHom u *
        Units.map (AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜)).toMonoidHom u =
          Units.map (comul A).toMonoidHom u :=
      Units.ext (by simpa [mul_comm] using hu.1)
    have h₁ : Units.map (eval₂ (RingHom.id A) 1).toMonoidHom u = 1 :=
      Units.ext (by simpa using hu.2)
    constructor
    · simpa using congrArg (fun w ↦ ((w⁻¹ : Units _) : A[T;T⁻¹][T;T⁻¹])) h
    · simpa using congrArg (fun w ↦ ((w⁻¹ : Aˣ) : A)) h₁

/-- A unit of `A[T;T⁻¹]` lies in `gradingCocycles 𝒜` exactly when it is a grading cocycle. -/
@[simp]
theorem mem_gradingCocycles {u : A[T;T⁻¹]ˣ} : u ∈ gradingCocycles 𝒜 ↔ IsGradingCocycle 𝒜 u :=
  Iff.rfl

/-- The coaction sends a unit and its inverse to mutually inverse Laurent polynomials. -/
private theorem decomposeLaurent_mul_decomposeLaurent_inv (v : Aˣ) :
    decomposeLaurent 𝒜 (v : A) * decomposeLaurent 𝒜 ↑v⁻¹ = 1 := by
  rw [← decomposeLaurent_mul 𝒜 𝒜, Units.mul_inv, decomposeLaurent_one]

/-- The coboundary `v ρ(v)⁻¹ = v ρ(v⁻¹)` of a unit `v` of `A`, as a unit of `A[T;T⁻¹]`. -/
private def coboundaryUnit (v : Aˣ) : A[T;T⁻¹]ˣ where
  val := C (v : A) * decomposeLaurent 𝒜 ↑v⁻¹
  inv := C ↑v⁻¹ * decomposeLaurent 𝒜 v
  val_inv := by
    rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, one_mul, mul_comm,
      decomposeLaurent_mul_decomposeLaurent_inv]
  inv_val := by
    rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, one_mul,
      decomposeLaurent_mul_decomposeLaurent_inv]

/-- The coboundary of a unit of `A` is a cocycle. -/
private theorem isGradingCocycle_coboundaryUnit (v : Aˣ) :
    IsGradingCocycle 𝒜 (coboundaryUnit 𝒜 v : A[T;T⁻¹]) := by
  have hρ := mapRingHom_decomposeLaurent 𝒜 ↑v⁻¹
  rw [isGradingCocycle_iff]
  refine ⟨?_, ?_⟩
  · simp only [coboundaryUnit, map_mul, mapRingHom_C, comul_C, coe_decomposeLaurentRingHom, ← hρ]
    calc _ = C (C (v : A)) * AddMonoidAlgebra.mapRingHom ℤ (decomposeLaurentRingHom 𝒜)
          (decomposeLaurent 𝒜 ↑v⁻¹) *
          C (decomposeLaurent 𝒜 (v : A) * decomposeLaurent 𝒜 ↑v⁻¹) := by
            rw [map_mul]; ring
      _ = _ := by rw [decomposeLaurent_mul_decomposeLaurent_inv, map_one, mul_one]
  · simp [coboundaryUnit]

/-- The coboundary `v ↦ v ρ(v)⁻¹` of a unit of `A`, with `ρ` the coaction. Multiplying a cocycle
by a coboundary does not change the isomorphism class of the linearisation it defines. -/
def gradingCoboundary : Aˣ →* gradingCocycles 𝒜 where
  toFun v := ⟨coboundaryUnit 𝒜 v, isGradingCocycle_coboundaryUnit 𝒜 v⟩
  map_one' := Subtype.ext (Units.ext (by simp [coboundaryUnit]))
  map_mul' v w := Subtype.ext (Units.ext (by
    simp only [coboundaryUnit, Subgroup.coe_mul, Units.val_mul, mul_inv_rev, map_mul,
      decomposeLaurent_mul 𝒜 𝒜]
    ring))

/-- The coboundary of `v` is `v ρ(v⁻¹)`. -/
@[simp]
theorem coe_gradingCoboundary (v : Aˣ) :
    ((gradingCoboundary 𝒜 v : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = C (v : A) * decomposeLaurent 𝒜 ↑v⁻¹ :=
  (rfl)

/-- The group of grading cocycles modulo coboundaries: the `𝔾_m`-linearisations of the trivial
line bundle on `Spec A` up to isomorphism, with the group law of the tensor product. -/
abbrev GradingCohomology : Type _ :=
  gradingCocycles 𝒜 ⧸ (gradingCoboundary 𝒜).range

variable {𝒜}

/-- Two cocycles have the same class exactly when they are cohomologous: `ρ(v) * u' = v * u` for
a unit `v` of `A`. -/
theorem GradingCohomology.mk_eq_mk_iff {u u' : gradingCocycles 𝒜} :
    (u : GradingCohomology 𝒜) = u' ↔
      ∃ v : Aˣ, decomposeLaurent 𝒜 (v : A) * ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) =
        C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) := by
  have hv (v : Aˣ) := decomposeLaurent_mul_decomposeLaurent_inv 𝒜 v
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  refine ⟨fun ⟨v, h⟩ ↦ ⟨v, ?_⟩, fun ⟨v, h⟩ ↦ ⟨v, ?_⟩⟩
  · rw [eq_inv_mul_iff_mul_eq] at h
    rw [← h, Subgroup.coe_mul, Units.val_mul, coe_gradingCoboundary]
    calc _ = C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) *
          (decomposeLaurent 𝒜 (v : A) * decomposeLaurent 𝒜 ↑v⁻¹) := by ring
      _ = _ := by rw [hv, mul_one]
  · rw [eq_inv_mul_iff_mul_eq]
    refine Subtype.ext (Units.ext ?_)
    rw [Subgroup.coe_mul, Units.val_mul, coe_gradingCoboundary]
    calc _ = decomposeLaurent 𝒜 ↑v⁻¹ * (C (v : A) * ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹])) := by ring
      _ = decomposeLaurent 𝒜 ↑v⁻¹ * decomposeLaurent 𝒜 (v : A) *
          ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) := by rw [← h, mul_assoc]
      _ = _ := by rw [mul_comm (decomposeLaurent 𝒜 ↑v⁻¹), hv, one_mul]

/-- **Classes of cocycles are isomorphism classes of gradings.** Two cocycles have the same class
exactly when the gradings of the `A`-module `A` that they define are isomorphic. -/
theorem GradingCohomology.mk_eq_mk_iff_exists_linearEquiv {u u' : gradingCocycles 𝒜} :
    (u : GradingCohomology 𝒜) = u' ↔
      ∃ φ : A ≃ₗ[A] A, ∀ n x, φ x ∈ cocycleGrading 𝒜 ((u' : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n ↔
        x ∈ cocycleGrading 𝒜 ((u : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n := by
  rw [mk_eq_mk_iff, exists_linearEquiv_iff_exists_mul_eq u.property]

/-! ### Shifts -/

variable (𝒜)

/-- The cocycle `T (-d)` of the shift `A(d)`, the grading whose degree-`n` piece is `𝒜 (n + d)`. -/
def shiftCocycle (d : ℤ) : gradingCocycles 𝒜 :=
  ⟨genericUnit A ^ (-d), by
    rw [mem_gradingCocycles, genericUnit_zpow_val]
    exact isGradingCocycle_T 𝒜 (-d)⟩

/-- The cocycle of the shift `A(d)` is the monomial `T (-d)`. -/
@[simp]
theorem coe_shiftCocycle (d : ℤ) :
    ((shiftCocycle 𝒜 d : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T (-d) :=
  genericUnit_zpow_val A (-d)

/-- The grading defined by the cocycle of the shift `A(d)` is `A(d)`. -/
theorem cocycleGrading_shiftCocycle (d n : ℤ) :
    cocycleGrading 𝒜 ((shiftCocycle 𝒜 d : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) n = 𝒜 (n + d) := by
  rw [coe_shiftCocycle, cocycleGrading_T, sub_neg_eq_add]

/-- The cocycle of the shift `A(0) = A` is the trivial cocycle. -/
@[simp]
theorem shiftCocycle_zero : shiftCocycle 𝒜 0 = 1 :=
  Subtype.ext (by simp [shiftCocycle])

/-- The cocycle of `A(d + e) = A(d) ⊗ A(e)` is the product of the cocycles. -/
@[simp]
theorem shiftCocycle_add (d e : ℤ) :
    shiftCocycle 𝒜 (d + e) = shiftCocycle 𝒜 d * shiftCocycle 𝒜 e :=
  Subtype.ext (by simp only [shiftCocycle, Subgroup.coe_mul, neg_add, zpow_add])

/-- The cocycles of two shifts have the same class exactly when the shifts differ by the degree of
a homogeneous unit. -/
theorem mk_shiftCocycle_eq_mk_shiftCocycle_iff {d e : ℤ} :
    (shiftCocycle 𝒜 d : GradingCohomology 𝒜) = shiftCocycle 𝒜 e ↔
      e - d ∈ homogeneousUnitDegrees 𝒜 := by
  rw [GradingCohomology.mk_eq_mk_iff, coe_shiftCocycle, coe_shiftCocycle, exists_mul_T_eq_iff,
    neg_sub_neg]

/-- The cocycle of a shift `A(d)` is a coboundary exactly when `d` is the degree of a homogeneous
unit. -/
theorem mk_shiftCocycle_eq_one_iff {d : ℤ} :
    (shiftCocycle 𝒜 d : GradingCohomology 𝒜) = 1 ↔ d ∈ homogeneousUnitDegrees 𝒜 := by
  rw [← QuotientGroup.mk_one, ← shiftCocycle_zero, mk_shiftCocycle_eq_mk_shiftCocycle_iff,
    zero_sub, neg_mem_iff]

/-- The class of the shift `A(d)` in the group of linearisations of the trivial line bundle, as a
homomorphism from the shift class group. It is injective
(`shiftClassToGradingCohomology_injective`), and bijective when `Spec A` is connected
(`shiftClassGroupEquivGradingCohomology`). -/
def shiftClassToGradingCohomology : ShiftClassGroup 𝒜 →+ Additive (GradingCohomology 𝒜) :=
  QuotientAddGroup.lift _
    { toFun d := Additive.ofMul (shiftCocycle 𝒜 d : GradingCohomology 𝒜)
      map_zero' := by simp
      map_add' d e := by simp only [shiftCocycle_add, QuotientGroup.mk_mul, ofMul_mul] }
    fun d hd ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        (mk_shiftCocycle_eq_one_iff 𝒜).2 hd, ofMul_one]

/-- The image of the class of `d` is the class of the cocycle of the shift `A(d)`. -/
@[simp]
theorem shiftClassToGradingCohomology_mk (d : ℤ) :
    shiftClassToGradingCohomology 𝒜 (d : ShiftClassGroup 𝒜) =
      Additive.ofMul (shiftCocycle 𝒜 d : GradingCohomology 𝒜) :=
  (rfl)

/-- Distinct shift classes give non-isomorphic linearisations of the trivial line bundle. -/
theorem shiftClassToGradingCohomology_injective :
    Function.Injective (shiftClassToGradingCohomology 𝒜) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with | _ d
  rw [shiftClassToGradingCohomology_mk, ← ofMul_one, EmbeddingLike.apply_eq_iff_eq,
    mk_shiftCocycle_eq_one_iff] at hx
  exact (QuotientAddGroup.eq_zero_iff d).2 hx

end Semiring

section Ring

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] [PreconnectedSpace (PrimeSpectrum A)]

/-- On a connected spectrum, every linearisation of the trivial line bundle is isomorphic to that
of a shift. -/
theorem shiftClassToGradingCohomology_surjective :
    Function.Surjective (shiftClassToGradingCohomology 𝒜) := by
  intro x
  obtain ⟨x, rfl⟩ := Additive.ofMul.surjective x
  induction x using QuotientGroup.induction_on with | _ u
  obtain ⟨v, c, hv⟩ := u.property.exists_mul_eq_T
  refine ⟨((-c : ℤ) : ShiftClassGroup 𝒜), ?_⟩
  rw [shiftClassToGradingCohomology_mk, EmbeddingLike.apply_eq_iff_eq,
    GradingCohomology.mk_eq_mk_iff]
  exact ⟨v, by rw [hv, coe_shiftCocycle, neg_neg]⟩

/-- **Linearisations of the trivial line bundle on a connected spectrum.** When `Spec A` is
connected, the shift class group is isomorphic to the group of `𝔾_m`-linearisations of the trivial
line bundle on `Spec A` up to isomorphism, the class of `d` going to that of the shift `A(d)`. -/
def shiftClassGroupEquivGradingCohomology :
    ShiftClassGroup 𝒜 ≃+ Additive (GradingCohomology 𝒜) :=
  AddEquiv.ofBijective (shiftClassToGradingCohomology 𝒜)
    ⟨shiftClassToGradingCohomology_injective 𝒜, shiftClassToGradingCohomology_surjective 𝒜⟩

/-- The isomorphism is the class map `shiftClassToGradingCohomology`. -/
@[simp]
theorem shiftClassGroupEquivGradingCohomology_apply (x : ShiftClassGroup 𝒜) :
    shiftClassGroupEquivGradingCohomology 𝒜 x = shiftClassToGradingCohomology 𝒜 x :=
  (rfl)

end Ring

end

end TauCeti.GradedAlgebra

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import TauCeti.RingTheory.SimpleModule.CoefficientField

/-!
# Lifting a simple monoid-algebra module to its coefficient field

Let `S` be a finite simple module over the monoid algebra `R[Δ]`, killed by a prime `ℓ`, and
let `I` be an ideal of `R` such that every element of `I` annihilates `S` through the algebra
map — as provided, for a suitable `I` with `R ⧸ I` a finite field of characteristic `ℓ`, by
`TauCeti.exists_isField_quotient_forall_algebraMap_smul_eq_zero`. The scalar action of `R` on
`S` then factors through the quotient `R ⧸ I`, and the whole monoid-algebra action lifts along
`R → R ⧸ I`: `S` carries a module structure over `(R ⧸ I)[Δ]`, namely
`Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)`, whose generators act exactly
as the original generators of `R[Δ]` do. With this structure `S` is still simple, and a group
element `z` that does not act as the identity on `S` over `R[Δ]` still does not over
`(R ⧸ I)[Δ]`: the lifted module satisfies the nontriviality condition on `z`.

The actions are assembled in the endomorphism ring over `ℤ`: recording both the scalar and
the group action as additive endomorphisms puts them in a single ring, where they commute,
without introducing an additional module structure over the base ring on `S`.

## Main definitions

* `TauCeti.coefficientFieldLiftHom`: the action of `(R ⧸ I)[Δ]` on `S` by additive
  endomorphisms, assembled from the factored scalar action and the group action. The lifted
  module structure on `S` is `Module.compHom S` of this homomorphism.

## Main results

* `TauCeti.isSimpleModule_monoidAlgebraQuotient`: the lifted module structure is simple.
* `TauCeti.exists_isField_quotient_monoidAlgebra_lift`: for a finite simple `R[Δ]`-module
  killed by `ℓ` on which `z` does not act as the identity, some quotient of `R` is a finite
  field of characteristic `ℓ` and the lifted `(R ⧸ I)[Δ]`-module structure on `S` is simple
  with `z` still not acting as the identity.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §12 (the coefficient field
  of a simple module in characteristic `ℓ`).
-/

public section

namespace TauCeti

/-- A scalar of the base ring commutes, as an action on a monoid-algebra module, with the
action of a group element. -/
theorem algebraMap_smul_of_smul {R Δ S : Type*} [CommRing R] [Monoid Δ] [AddCommGroup S]
    [Module (MonoidAlgebra R Δ) S] (r : R) (m : Δ) (s : S) :
    (algebraMap R (MonoidAlgebra R Δ) r) • (MonoidAlgebra.of R Δ m • s) =
      MonoidAlgebra.of R Δ m • ((algebraMap R (MonoidAlgebra R Δ) r) • s) := by
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- The action of a monoid-algebra module, as a ring homomorphism into the additive
endomorphism ring: `Module.toModuleEnd` for the `ℤ`-module structure on `S`. -/
noncomputable def monoidAlgebraEndRingHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] :
    MonoidAlgebra R Δ →+* Module.End ℤ S :=
  Module.toModuleEnd ℤ S

@[simp]
theorem monoidAlgebraEndRingHom_apply {R Δ S : Type*} [CommRing R] [Monoid Δ] [AddCommGroup S]
    [Module (MonoidAlgebra R Δ) S] (a : MonoidAlgebra R Δ) (s : S) :
    monoidAlgebraEndRingHom R Δ S a s = a • s := by
  rw [monoidAlgebraEndRingHom, Module.toModuleEnd_apply]
  exact DistribSMul.toLinearMap_apply ℤ S a s

/-- The scalar action of the base ring on a monoid-algebra module, as a ring homomorphism
into the additive endomorphism ring: the scalar `r` acts through `algebraMap R R[Δ] r`. -/
noncomputable def centralScalarIntRingHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] : R →+* Module.End ℤ S :=
  (monoidAlgebraEndRingHom R Δ S).comp (algebraMap R (MonoidAlgebra R Δ))

@[simp]
theorem centralScalarIntRingHom_apply {R Δ S : Type*} [CommRing R] [Monoid Δ] [AddCommGroup S]
    [Module (MonoidAlgebra R Δ) S] (r : R) (s : S) :
    centralScalarIntRingHom R Δ S r s = (algebraMap R (MonoidAlgebra R Δ) r) • s :=
  monoidAlgebraEndRingHom_apply _ _

/-- The scalar action of the quotient `R ⧸ I` on a monoid-algebra module whose annihilator
contains `I`: the scalar action of `R` descends along `R → R ⧸ I`. -/
noncomputable def quotientScalarIntRingHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    (R ⧸ I) →+* Module.End ℤ S :=
  Ideal.Quotient.lift I (centralScalarIntRingHom R Δ S) (fun r hr ↦ by
    ext s
    rw [centralScalarIntRingHom_apply]
    exact hann r hr s)

@[simp]
theorem quotientScalarIntRingHom_apply_mk {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    quotientScalarIntRingHom R Δ S I hann (Ideal.Quotient.mk I r) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s :=
  centralScalarIntRingHom_apply r s

/-- The action of a group element on a monoid-algebra module, as an additive
endomorphism. -/
noncomputable def monoidAlgebraOfIntEnd (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (m : Δ) : Module.End ℤ S :=
  monoidAlgebraEndRingHom R Δ S (MonoidAlgebra.of R Δ m)

@[simp]
theorem monoidAlgebraOfIntEnd_apply {R Δ S : Type*} [CommRing R] [Monoid Δ] [AddCommGroup S]
    [Module (MonoidAlgebra R Δ) S] (m : Δ) (s : S) :
    monoidAlgebraOfIntEnd R Δ S m s = MonoidAlgebra.of R Δ m • s :=
  monoidAlgebraEndRingHom_apply _ _

/-- The group action on a monoid-algebra module, as a monoid homomorphism into the additive
endomorphism ring. -/
noncomputable def monoidAlgebraOfIntMonoidHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] : Δ →* Module.End ℤ S :=
  (monoidAlgebraEndRingHom R Δ S).toMonoidHom.comp (MonoidAlgebra.of R Δ)

@[simp]
theorem monoidAlgebraOfIntMonoidHom_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (m : Δ) (s : S) :
    monoidAlgebraOfIntMonoidHom R Δ S m s = MonoidAlgebra.of R Δ m • s :=
  monoidAlgebraEndRingHom_apply _ _

/-- The scalar action of `R ⧸ I` commutes with the group action on `S`. -/
theorem commute_quotientScalarIntRingHom_of {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0)
    (c : R ⧸ I) (m : Δ) :
    Commute (quotientScalarIntRingHom R Δ S I hann c) (monoidAlgebraOfIntMonoidHom R Δ S m) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  -- Definitional: `Commute` unfolds to equality of the two products in `Module.End ℤ S`.
  change quotientScalarIntRingHom R Δ S I hann (Ideal.Quotient.mk I r) *
      monoidAlgebraOfIntMonoidHom R Δ S m =
    monoidAlgebraOfIntMonoidHom R Δ S m * quotientScalarIntRingHom R Δ S I hann
      (Ideal.Quotient.mk I r)
  ext s
  rw [mul_apply_eq_comp, mul_apply_eq_comp, quotientScalarIntRingHom_apply_mk,
    monoidAlgebraOfIntMonoidHom_apply, monoidAlgebraOfIntMonoidHom_apply,
    quotientScalarIntRingHom_apply_mk]
  exact algebraMap_smul_of_smul r m s

/-- The action of the monoid algebra `(R ⧸ I)[Δ]` on `S` by additive endomorphisms,
assembled from the factored scalar action of `R ⧸ I` and the action of `Δ`. -/
noncomputable def coefficientFieldLiftHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    MonoidAlgebra (R ⧸ I) Δ →+* Module.End ℤ S :=
  MonoidAlgebra.liftNCRingHom (quotientScalarIntRingHom R Δ S I hann)
    (monoidAlgebraOfIntMonoidHom R Δ S) (commute_quotientScalarIntRingHom_of I hann)

@[simp]
theorem coefficientFieldLiftHom_of_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    coefficientFieldLiftHom R Δ S I hann (MonoidAlgebra.single m 1) s =
      MonoidAlgebra.of R Δ m • s := by
  -- Definitional: unfold `coefficientFieldLiftHom` to the `liftNCRingHom` defining it,
  -- so that `liftNCRingHom_single` applies.
  change MonoidAlgebra.liftNCRingHom (quotientScalarIntRingHom R Δ S I hann)
      (monoidAlgebraOfIntMonoidHom R Δ S) (commute_quotientScalarIntRingHom_of I hann)
      (MonoidAlgebra.single m 1) s = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one (quotientScalarIntRingHom R Δ S I hann),
    one_mul]
  exact monoidAlgebraOfIntMonoidHom_apply m s

@[simp]
theorem coefficientFieldLiftHom_algebraMap_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    coefficientFieldLiftHom R Δ S I hann
        (MonoidAlgebra.single 1 (Ideal.Quotient.mk I r)) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s := by
  -- Definitional: unfold `coefficientFieldLiftHom` to the `liftNCRingHom` defining it,
  -- so that `liftNCRingHom_single` applies.
  change MonoidAlgebra.liftNCRingHom (quotientScalarIntRingHom R Δ S I hann)
      (monoidAlgebraOfIntMonoidHom R Δ S) (commute_quotientScalarIntRingHom_of I hann)
      (MonoidAlgebra.single 1 (Ideal.Quotient.mk I r)) s = _
  rw [MonoidAlgebra.liftNCRingHom_single, map_one (monoidAlgebraOfIntMonoidHom R Δ S),
    mul_one]
  exact quotientScalarIntRingHom_apply_mk I hann r s

/-- Under the lifted module structure, the group elements act as they did originally. -/
@[simp]
theorem coefficientFieldLift_smul_of {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single m (1 : R ⧸ I) • s = MonoidAlgebra.of R Δ m • s :=
  coefficientFieldLiftHom_of_apply I hann m s

/-- Under the lifted module structure, the scalars of `R ⧸ I` act through their lifts to
`R`. -/
@[simp]
theorem coefficientFieldLift_smul_algebraMap_mk {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) • s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s :=
  coefficientFieldLiftHom_algebraMap_apply I hann r s

/-- **Simplicity of the lifted module.** With the `(R ⧸ I)[Δ]`-module structure lifted along
`R → R ⧸ I`, a simple `R[Δ]`-module is still simple: the identity map is semilinear along
`MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`, since the lifted action of the group
elements and of the scalars agrees with the original one, so simplicity transfers along it
by `LinearMap.isSimpleModule_iff_of_bijective`. -/
theorem isSimpleModule_monoidAlgebraQuotient {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] [IsSimpleModule (MonoidAlgebra R Δ) S]
    (I : Ideal R) (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    IsSimpleModule (MonoidAlgebra (R ⧸ I) Δ) S := by
  let := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
  have hσ : RingHomSurjective (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) :=
    ⟨by
      rw [MonoidAlgebra.coe_mapRingHom]
      exact MonoidAlgebra.map_surjective _ Ideal.Quotient.mk_surjective⟩
  -- The identity is a semilinear map along `R[Δ] → (R ⧸ I)[Δ]`: the lifted action of every
  -- generator of `R[Δ]` agrees with the original action.
  have compat : ∀ (a : MonoidAlgebra R Δ) (s : S),
      a • s = (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) a • s := by
    intro a s
    induction a using MonoidAlgebra.induction_on with
    | of m =>
      have h1 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) (MonoidAlgebra.of R Δ m)
          = MonoidAlgebra.of (R ⧸ I) Δ m := by
        rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single,
          map_one]
      rw [h1]
      change (MonoidAlgebra.of R Δ) m • s = MonoidAlgebra.single m (1 : R ⧸ I) • s
      rw [coefficientFieldLift_smul_of]
    | add x y hx hy => rw [map_add, add_smul, add_smul, hx, hy]
    | smul r x hx =>
      have h2 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
          (algebraMap R (MonoidAlgebra R Δ) r)
          = algebraMap (R ⧸ I) (MonoidAlgebra (R ⧸ I) Δ) (Ideal.Quotient.mk I r) := by
        have h := RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap
          (M := Δ) (Ideal.Quotient.mk I)) r
        simpa only [RingHom.comp_apply] using h
      rw [Algebra.smul_def, map_mul, h2, mul_smul, mul_smul, hx]
      change (algebraMap R (MonoidAlgebra R Δ) r) •
          ((MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) x • s) =
        MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) •
          ((MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) x • s)
      rw [coefficientFieldLift_smul_algebraMap_mk]
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (σ := MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
    ⟨⟨id, fun _ _ ↦ rfl⟩, fun a s ↦ compat a s⟩ Function.bijective_id).mp inferInstance

/-- **The coefficient field of a finite simple monoid-algebra module, with the lifted
action.** Let `S` be a finite simple module over the monoid algebra `R[Δ]`, killed by a prime
`ℓ`, and suppose `z : Δ` does not act as the identity on `S`. Then some ideal `I` of `R` has
`R ⧸ I` a finite field of characteristic `ℓ`, every element of `I` annihilates `S` through the
algebra map, the lifted `(R ⧸ I)[Δ]`-module structure on `S` is simple, and `z` does not act
as the identity for the lifted action either. -/
theorem exists_isField_quotient_monoidAlgebra_lift {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] [IsSimpleModule (MonoidAlgebra R Δ) S]
    [Finite S] {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ s : S, ℓ • s = 0) {z : Δ}
    (hz : ∃ s : S, MonoidAlgebra.of R Δ z • s ≠ s) :
    ∃ I : Ideal R, IsField (R ⧸ I) ∧ Finite (R ⧸ I) ∧ CharP (R ⧸ I) ℓ ∧
      ∃ hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0,
        letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
        IsSimpleModule (MonoidAlgebra (R ⧸ I) Δ) S ∧
          ∃ s : S, MonoidAlgebra.of (R ⧸ I) Δ z • s ≠ s := by
  obtain ⟨I, hI, hfin, hchar, hann⟩ :=
    exists_isField_quotient_forall_algebraMap_smul_eq_zero (R := R) (A := MonoidAlgebra R Δ)
      (S := S) hℓ hkill
  refine ⟨I, hI, hfin, hchar, hann, isSimpleModule_monoidAlgebraQuotient I hann, ?_⟩
  obtain ⟨s, hs⟩ := hz
  refine ⟨s, ?_⟩
  rw [MonoidAlgebra.of_apply, coefficientFieldLift_smul_of]
  exact hs

end TauCeti

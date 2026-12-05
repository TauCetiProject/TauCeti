/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import TauCeti.RingTheory.SimpleModule.CoefficientField.CoefficientField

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
without introducing an additional module structure over the base ring on `S`. The scalar
half of the assembly is stated for a general `R`-algebra `A`, at the same level of generality
as PR-1's `TauCeti.centralScalarRingHom`.

## Main definitions

* `TauCeti.coefficientFieldLiftHom`: the action of `(R ⧸ I)[Δ]` on `S` by additive
  endomorphisms, assembled from the factored scalar action and the group action. The lifted
  module structure on `S` is `Module.compHom S` of this homomorphism.
* `TauCeti.centralScalarIntRingHom` and `TauCeti.quotientScalarIntRingHom`: for a module `S`
  over an `R`-algebra `A`, the scalar action of `R` on `S` recorded in `Module.End ℤ S`, and
  its descent to `R ⧸ I` when `I` annihilates `S`.

## Main results

* `TauCeti.coefficientFieldLift_smul_mapRingHom`: under the lifted module structure, the
  action of `(R ⧸ I)[Δ]` on `S` agrees with the original action of `R[Δ]` along
  `MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`.
* `TauCeti.isSimpleModule_monoidAlgebraQuotient`: the lifted module structure is simple.
* `TauCeti.exists_isField_quotient_monoidAlgebra_lift`: for a finite simple `R[Δ]`-module
  killed by `ℓ` on which `z` does not act as the identity, some quotient of `R` is a finite
  field of characteristic `ℓ` and the lifted `(R ⧸ I)[Δ]`-module structure on `S` is simple
  with `z` still not acting as the identity.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (the coefficient field
  of a simple module in characteristic `ℓ`).
-/

public section

namespace TauCeti

/-- The scalar action of the base ring on a module over an `R`-algebra, as a ring
homomorphism into the additive endomorphism ring: the scalar `r` acts through
`algebraMap R A r`, recorded as an additive endomorphism via `Module.toModuleEnd ℤ S`. -/
noncomputable def centralScalarIntRingHom (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] : R →+* Module.End ℤ S :=
  (Module.toModuleEnd ℤ S).comp (algebraMap R A)

@[simp]
theorem centralScalarIntRingHom_apply {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (r : R) (s : S) :
    centralScalarIntRingHom R A S r s = (algebraMap R A r) • s := by
  simp only [centralScalarIntRingHom, RingHom.comp_apply, Module.toModuleEnd_apply,
    DistribSMul.toLinearMap_apply]

/-- The scalar action of the quotient `R ⧸ I` on a module over an `R`-algebra whose
annihilator contains `I`: the scalar action of `R` descends along `R → R ⧸ I`. -/
noncomputable def quotientScalarIntRingHom (R A S : Type*) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) :
    (R ⧸ I) →+* Module.End ℤ S :=
  Ideal.Quotient.lift I (centralScalarIntRingHom R A S) (fun r hr ↦ by
    ext s
    rw [centralScalarIntRingHom_apply]
    exact hann r hr s)

@[simp]
theorem quotientScalarIntRingHom_apply_mk {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) (r : R) (s : S) :
    quotientScalarIntRingHom R A S I hann (Ideal.Quotient.mk I r) s =
      (algebraMap R A r) • s :=
  centralScalarIntRingHom_apply r s

/-- The descended scalar action of `R ⧸ I` commutes with every endomorphism coming from the
`A`-action on `S`: this is the centrality of the algebra map, transported along
`Module.toModuleEnd ℤ S`. -/
theorem commute_quotientScalarIntRingHom {R A S : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup S] [Module A S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R A r) • s = 0) (c : R ⧸ I) (a : A) :
    Commute (quotientScalarIntRingHom R A S I hann c) (Module.toModuleEnd ℤ S a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact (Algebra.commute_algebraMap_left r a).map (Module.toModuleEnd ℤ S)

/-- The group action on a monoid-algebra module, as a monoid homomorphism into the additive
endomorphism ring. -/
noncomputable def monoidAlgebraOfIntMonoidHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] : Δ →* Module.End ℤ S :=
  (Module.toModuleEnd ℤ S).toMonoidHom.comp (MonoidAlgebra.of R Δ)

@[simp]
theorem monoidAlgebraOfIntMonoidHom_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (m : Δ) (s : S) :
    monoidAlgebraOfIntMonoidHom R Δ S m s = MonoidAlgebra.single m (1 : R) • s := by
  have h : monoidAlgebraOfIntMonoidHom R Δ S m s = MonoidAlgebra.of R Δ m • s := rfl
  rw [h, MonoidAlgebra.of_apply]

/-- The scalar action of `R ⧸ I` commutes with the group action on `S`. -/
theorem commute_quotientScalarIntRingHom_of {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0)
    (c : R ⧸ I) (m : Δ) :
    Commute (quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann c)
      (monoidAlgebraOfIntMonoidHom R Δ S m) :=
  commute_quotientScalarIntRingHom I hann c (MonoidAlgebra.of R Δ m)

/-- The action of the monoid algebra `(R ⧸ I)[Δ]` on `S` by additive endomorphisms,
assembled from the factored scalar action of `R ⧸ I` and the action of `Δ`. -/
noncomputable def coefficientFieldLiftHom (R Δ S : Type*) [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    MonoidAlgebra (R ⧸ I) Δ →+* Module.End ℤ S :=
  MonoidAlgebra.liftNCRingHom (quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann)
    (monoidAlgebraOfIntMonoidHom R Δ S) (commute_quotientScalarIntRingHom_of I hann)

@[simp]
theorem coefficientFieldLiftHom_single_one_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    coefficientFieldLiftHom R Δ S I hann (MonoidAlgebra.single m 1) s =
      MonoidAlgebra.single m (1 : R) • s := by
  unfold coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single,
    map_one (quotientScalarIntRingHom R (MonoidAlgebra R Δ) S I hann), one_mul]
  exact monoidAlgebraOfIntMonoidHom_apply m s

@[simp]
theorem coefficientFieldLiftHom_single_one_mk_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    coefficientFieldLiftHom R Δ S I hann
        (MonoidAlgebra.single 1 (Ideal.Quotient.mk I r)) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s := by
  unfold coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single, map_one (monoidAlgebraOfIntMonoidHom R Δ S),
    mul_one]
  exact quotientScalarIntRingHom_apply_mk I hann r s

/-- The lifted action of a general monomial `single m (mk I r)` of `(R ⧸ I)[Δ]`: the scalar
`r` and the group element `m` act through their original actions on `S`. -/
theorem coefficientFieldLiftHom_single_apply {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (r : R)
    (s : S) :
    coefficientFieldLiftHom R Δ S I hann
        (MonoidAlgebra.single m (Ideal.Quotient.mk I r)) s =
      (algebraMap R (MonoidAlgebra R Δ) r) • (MonoidAlgebra.of R Δ m • s) := by
  unfold coefficientFieldLiftHom
  rw [MonoidAlgebra.liftNCRingHom_single, mul_apply_eq_comp,
    quotientScalarIntRingHom_apply_mk, monoidAlgebraOfIntMonoidHom_apply,
    MonoidAlgebra.of_apply]

/-- Under the lifted module structure, the group elements act as they did originally. -/
@[simp]
theorem coefficientFieldLift_single_one_smul {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (m : Δ) (s : S) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single m (1 : R ⧸ I) • s = MonoidAlgebra.single m (1 : R) • s :=
  coefficientFieldLiftHom_single_one_apply I hann m s

/-- Under the lifted module structure, the scalars of `R ⧸ I` act through their lifts to
`R`. -/
@[simp]
theorem coefficientFieldLift_single_mk_smul {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) (r : R) (s : S) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) • s =
      (algebraMap R (MonoidAlgebra R Δ) r) • s :=
  coefficientFieldLiftHom_single_one_mk_apply I hann r s

/-- Under the lifted module structure, the action of `(R ⧸ I)[Δ]` on `S` agrees with the
original action of `R[Δ]` along `MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`: the
lifted action of the image of every `a : R[Δ]` is the original action of `a`. -/
@[simp]
theorem coefficientFieldLift_smul_mapRingHom {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0)
    (a : MonoidAlgebra R Δ) (s : S) :
    letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
    (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) a • s = a • s := by
  let := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    have h1 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) (MonoidAlgebra.of R Δ m)
        = MonoidAlgebra.single m (1 : R ⧸ I) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]
    rw [h1, coefficientFieldLift_single_one_smul, MonoidAlgebra.of_apply]
  | add x y hx hy => rw [map_add, add_smul, add_smul, hx, hy]
  | smul r x hx =>
    have h2 : (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
        (algebraMap R (MonoidAlgebra R Δ) r)
        = MonoidAlgebra.single (1 : Δ) (Ideal.Quotient.mk I r) := by
      have h := RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_algebraMap
        (M := Δ) (Ideal.Quotient.mk I)) r
      simp only [RingHom.comp_apply] at h
      rw [h]
      have h3 := congr_fun (MonoidAlgebra.coe_algebraMap (R := R ⧸ I) (A := R ⧸ I)
        (M := Δ)) (Ideal.Quotient.mk I r)
      simpa only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] using h3
    rw [Algebra.smul_def, map_mul, h2, mul_smul, mul_smul,
      coefficientFieldLift_single_mk_smul, hx]

/-- The lift homomorphism, precomposed with the coefficient map
`MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`, is the original action of `R[Δ]` on `S`
recorded in the endomorphism ring. -/
theorem coefficientFieldLiftHom_comp_mapRingHom {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] (I : Ideal R)
    (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    (coefficientFieldLiftHom R Δ S I hann).comp
        (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) = Module.toModuleEnd ℤ S := by
  refine RingHom.ext fun a ↦ DFunLike.ext _ _ fun s ↦ ?_
  exact coefficientFieldLift_smul_mapRingHom I hann a s

/-- **Simplicity of the lifted module.** With the `(R ⧸ I)[Δ]`-module structure on `S`
lifted along `R → R ⧸ I` — that is, `Module.compHom S
(TauCeti.coefficientFieldLiftHom R Δ S I hann)` — a simple `R[Δ]`-module `S` is simple as
an `(R ⧸ I)[Δ]`-module. -/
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
  -- The identity is a semilinear map along `R[Δ] → (R ⧸ I)[Δ]`: by
  -- `coefficientFieldLift_smul_mapRingHom`, the lifted action of every element of `R[Δ]`
  -- agrees with the original action, so simplicity transfers along the identity by
  -- `LinearMap.isSimpleModule_iff_of_bijective`.
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (σ := MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
    ⟨⟨id, fun _ _ ↦ rfl⟩, fun a s ↦
      (coefficientFieldLift_smul_mapRingHom I hann a s).symm⟩
    Function.bijective_id).mp inferInstance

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
  rw [MonoidAlgebra.of_apply, coefficientFieldLift_single_one_smul]
  simpa only [MonoidAlgebra.of_apply] using hs

end TauCeti

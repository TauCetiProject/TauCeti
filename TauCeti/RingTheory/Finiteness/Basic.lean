/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finiteness of modules under change of scalars

For a surjective ring homomorphism `f : S →+* R`, an `R`-module `M` is finitely generated over `S`
under scalar pullback `Module.compHom M f` if and only if it is finitely generated over `R`.
Consequently a finite product of finitely generated modules `M i` over semirings `R i` is finitely
generated over the product semiring `∀ i, R i`, acting coordinatewise.

For a scalar tower `R`, `A`, `M`, the `A`-submodules of `M` that are finitely generated over `R`
are closed under binary sups and under images by `A`-linear maps.

For an `R`-algebra `S`, the module structure `(algebraMap R S).toModule` is the given one, so
finiteness for it, as in hypotheses stated for `f.toModule` with `f : R →+* S`, follows from the
instance `Module.Finite R S`.

## Main results

* `Module.Finite.compHom_iff_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves and reflects `Module.Finite`.
* `Module.Finite.compHom_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves `Module.Finite`.
* `RingHom.finite_toModule_algebraMap`: a finite `R`-algebra `S` is finite for
  `(algebraMap R S).toModule`.
* `RingHom.finite_toModule_of_surjective`: a surjective ring homomorphism `f : R →+* S` makes `S` a
  finitely generated `R`-module.
* `Module.Finite.pi'`: a finite product of finite `R i`-modules is finite over `∀ i, R i`.
* `Submodule.FG.restrictScalars_sup`, `Submodule.FG.restrictScalars_map`: finite generation over
  `R` of `A`-submodules passes to sups and to images under `A`-linear maps.
-/

public section

namespace Module.Finite

/-- Scalar pullback along a surjective ring homomorphism `f : S →+* R` preserves and reflects
`Module.Finite`. -/
theorem compHom_iff_of_surjective {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] (f : S →+* R) (hf : Function.Surjective f) :
    (letI : Module S M := Module.compHom M f; Module.Finite S M) ↔ Module.Finite R M := by
  let : Module S M := Module.compHom M f
  have : RingHomSurjective f := ⟨hf⟩
  exact LinearMap.finite_iff_of_bijective
    ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      M →ₛₗ[f] M)
    Function.bijective_id

/-- If `M` is a finite `R`-module and `f : S →+* R` is surjective, then `M` is a finite `S`-module
under scalar pullback `Module.compHom M f`. -/
theorem compHom_of_surjective {R S M : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] (f : S →+* R) (hf : Function.Surjective f) :
    letI : Module S M := Module.compHom M f
    Module.Finite S M :=
  (compHom_iff_of_surjective f hf).2 inferInstance

/-- For a finite family of semirings `R i` and finite `R i`-modules `M i`, the product `∀ i, M i`
is a finite module over `∀ i, R i` with coordinatewise scalar multiplication. -/
theorem pi' {ι : Type*} [Finite ι] {R M : ι → Type*} [∀ i, Semiring (R i)]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)] [∀ i, Module.Finite (R i) (M i)] :
    Module.Finite (∀ i, R i) (∀ i, M i) := by
  let _ : ∀ i, Module (∀ j, R j) (M i) := fun i ↦ Module.compHom (M i) (Pi.evalRingHom R i)
  have : ∀ i, Module.Finite (∀ j, R j) (M i) := fun i ↦
    .compHom_of_surjective (Pi.evalRingHom R i) (Function.surjective_eval i)
  -- Unfolding `Module.compHom`, the product of the restricted actions is the coordinatewise one.
  exact Module.Finite.pi

end Module.Finite

/-- A finite `R`-algebra `S` is finite for the module structure given by `algebraMap R S`. For
commutative `S` this is Mathlib's `RingHom.finite_algebraMap`. -/
theorem RingHom.finite_toModule_algebraMap (R S : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] [Module.Finite R S] :
    letI := (algebraMap R S).toModule; Module.Finite R S := by
  rwa [Module.ext' (algebraMap R S).toModule Algebra.toModule fun r s ↦ (Algebra.smul_def r s).symm]

/-- A surjective ring homomorphism `f : R →+* S` makes `S` a finitely generated `R`-module. For
commutative rings this is Mathlib's `RingHom.Finite.of_surjective`. -/
theorem RingHom.finite_toModule_of_surjective {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    letI := f.toModule; Module.Finite R S :=
  -- `RingHom.toModule` is by definition the scalar pullback of the regular module.
  Module.Finite.compHom_of_surjective f hf

namespace Submodule.FG

variable {R A M M' : Type*} [Semiring R] [Semiring A] [AddCommMonoid M] [Module R M] [Module A M]
  [SMul R A] [IsScalarTower R A M]

/-- Finite generation over `R` passes to the sup of two `A`-submodules. -/
theorem restrictScalars_sup {N N' : Submodule A M} (hN : (N.restrictScalars R).FG)
    (hN' : (N'.restrictScalars R).FG) : ((N ⊔ N').restrictScalars R).FG := by
  rw [Submodule.restrictScalars_sup]
  exact hN.sup hN'

/-- Finite generation over `R` passes to the image of an `A`-submodule under an `A`-linear map. -/
theorem restrictScalars_map [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    {N : Submodule A M} (hN : (N.restrictScalars R).FG) (f : M →ₗ[A] M') :
    ((N.map f).restrictScalars R).FG := by
  rw [Submodule.restrictScalars_map]
  exact hN.map _

end Submodule.FG

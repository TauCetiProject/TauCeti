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

For a scalar tower `R`, `A`, `M`, the `A`-submodules of `M` that are finitely generated over `R`
are closed under binary sups and under images by `A`-linear maps.

For an `R`-algebra `S`, the module structure `(algebraMap R S).toModule` is the given one, so
hypotheses stated for `f.toModule` with `f : R →+* S` can be supplied from instances when
`f = algebraMap R S`.

## Main results

* `Module.Finite.compHom_iff_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves and reflects `Module.Finite`.
* `Module.Finite.compHom_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves `Module.Finite`.
* `RingHom.toModule_algebraMap`, `RingHom.finite_toModule_algebraMap`: for an `R`-algebra `S`,
  `(algebraMap R S).toModule` is the given module structure, and it is finite if `S` is.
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

end Module.Finite

namespace RingHom

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]

/-- The `R`-module structure on an `R`-algebra `S` given by `algebraMap R S` is that of the
algebra. -/
theorem toModule_algebraMap : (algebraMap R S).toModule = Algebra.toModule :=
  Module.ext' _ _ fun r s ↦ (Algebra.smul_def r s).symm

/-- A finite `R`-algebra `S` is finite for the module structure given by `algebraMap R S`. For
commutative `S` this is Mathlib's `RingHom.finite_algebraMap`. -/
theorem finite_toModule_algebraMap [Module.Finite R S] :
    letI := (algebraMap R S).toModule; Module.Finite R S := by
  rwa [toModule_algebraMap]

end RingHom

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

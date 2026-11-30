/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Ring.Opposite

/-!
# Finiteness of modules under scalar pullback and change of rings

For a surjective ring homomorphism `f : S →+* R`, an `R`-module `M` is finitely generated over `S`
under scalar pullback `Module.compHom M f` if and only if it is finitely generated over `R`.
Similarly, a surjective ring homomorphism `f : R →+* S` makes `S` a finitely generated `R`-module
via `f.toModule`, including the factor projections of a binary product ring `R × S` and their
opposites.

## Main results

* `Module.Finite.compHom_iff_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves and reflects `Module.Finite`.
* `Module.Finite.compHom_of_surjective`: scalar pullback along a surjective ring homomorphism
  preserves `Module.Finite`.
* `RingHom.finite_toModule_fst`, `RingHom.finite_toModule_snd`, `RingHom.finite_toModule_op_fst`,
  `RingHom.finite_toModule_op_snd`: factor projections of `R × S` (and their opposites) make
  each factor finitely generated.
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

/-- `R` is finitely generated as an `(R × S)`-module via `RingHom.fst R S`. -/
theorem finite_toModule_fst (R S : Type*) [Ring R] [Ring S] :
    letI := (fst R S).toModule; Module.Finite (R × S) R :=
  Module.Finite.compHom_of_surjective (M := _) _ Prod.fst_surjective

/-- `S` is finitely generated as an `(R × S)`-module via `RingHom.snd R S`. -/
theorem finite_toModule_snd (R S : Type*) [Ring R] [Ring S] :
    letI := (snd R S).toModule; Module.Finite (R × S) S :=
  Module.Finite.compHom_of_surjective (M := _) _ Prod.snd_surjective

/-- `Rᵐᵒᵖ` is finitely generated as an `(R × S)ᵐᵒᵖ`-module via `RingHom.op (RingHom.fst R S)`. -/
theorem finite_toModule_op_fst (R S : Type*) [Ring R] [Ring S] :
    letI := (op (fst R S)).toModule; Module.Finite (R × S)ᵐᵒᵖ Rᵐᵒᵖ :=
  Module.Finite.compHom_of_surjective (M := _) _
    ((RingHom.surjective_op_iff _).2 Prod.fst_surjective)

/-- `Sᵐᵒᵖ` is finitely generated as an `(R × S)ᵐᵒᵖ`-module via `RingHom.op (RingHom.snd R S)`. -/
theorem finite_toModule_op_snd (R S : Type*) [Ring R] [Ring S] :
    letI := (op (snd R S)).toModule; Module.Finite (R × S)ᵐᵒᵖ Sᵐᵒᵖ :=
  Module.Finite.compHom_of_surjective (M := _) _
    ((RingHom.surjective_op_iff _).2 Prod.snd_surjective)

end RingHom

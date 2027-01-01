/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# A criterion for effective descent

An `R`-algebra `S` satisfies `Algebra.IsEffective R S` when `R → S ⇉ S ⊗[R] S` is an equalizer
diagram. Mathlib proves this if `S` is faithfully flat over `R`, or if `R → S` has a retraction of
algebras. This file gives a common generalization: it is enough that `S` maps to some faithfully
flat `R`-algebra.
-/

public section

/-- An `R`-algebra `S` which maps to a faithfully flat `R`-algebra `T` satisfies effective descent.
Here `S` itself need not be flat. -/
theorem Algebra.IsEffective.of_algHom_of_faithfullyFlat {R S T : Type*} [CommRing R] [Ring S]
    [Algebra R S] [CommRing T] [Algebra R T] [Module.FaithfullyFlat R T] (g : S →ₐ[R] T) :
    Algebra.IsEffective R S :=
  .of_isEffective_tensorProduct_of_faithfullyFlat _ _ T <|
    .of_section <| Algebra.TensorProduct.lift (.id T T) g fun _ _ ↦ .all _ _

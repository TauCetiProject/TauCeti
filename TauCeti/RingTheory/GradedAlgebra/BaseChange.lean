/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of homomorphisms of graded algebras

Let `S` be a commutative algebra over a commutative semiring `R`. Mathlib grades the base change
`S ⊗ A` of a graded `R`-algebra by the submodules `S ⊗ 𝒜 i`. This file defines the base change of a
homomorphism of graded algebras.

## Main definitions

* `GradedAlgHom.baseChange`: the homomorphism `S ⊗ A → S ⊗ B` of graded `S`-algebras obtained from a
  homomorphism `A → B` of graded `R`-algebras.
-/

public section

open scoped TensorProduct

namespace GradedAlgHom

variable {R G A B : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {ℬ : G → Submodule R B} [GradedAlgebra ℬ]

/-- The base change `S ⊗ A → S ⊗ B` of a homomorphism `A → B` of graded `R`-algebras. -/
noncomputable def baseChange (f : 𝒜 →ₐᵍ[R] ℬ) :
    (fun i ↦ (𝒜 i).baseChange S) →ₐᵍ[S] fun i ↦ (ℬ i).baseChange S where
  toAlgHom := Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom
  map_mem {i _} hx := Submodule.baseChange_le_iff_le_comap
    (q := ((ℬ i).baseChange S).comap
      (Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom).toLinearMap) |>.mpr
    (fun _ ha ↦ Submodule.tmul_mem_baseChange_of_mem 1 (f.map_mem ha)) hx

@[simp]
theorem baseChange_toAlgHom (f : 𝒜 →ₐᵍ[R] ℬ) :
    (f.baseChange S).toAlgHom = Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom := (rfl)

@[simp]
theorem baseChange_tmul (f : 𝒜 →ₐᵍ[R] ℬ) (s : S) (a : A) :
    f.baseChange S (s ⊗ₜ a) = s ⊗ₜ f a :=
  Algebra.TensorProduct.map_tmul _ _ _ _

end GradedAlgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.GradedFunLike

/-!
# Base change of homomorphisms of graded algebras

Let `S` be a commutative algebra over a commutative semiring `R`. Mathlib grades the base change
`S ⊗ A` of a graded `R`-algebra by the submodules `S ⊗ 𝒜 i`, and `GradedAlgHom.liftEquiv` is the
adjunction between base change and restriction of scalars. This file uses the adjunction to define
the base change of a homomorphism of graded algebras, and proves a descent criterion.

## Main definitions

* `GradedAlgHom.baseChange`: the homomorphism `S ⊗ A → S ⊗ B` of graded `S`-algebras obtained from a
  homomorphism `A → B` of graded `R`-algebras.

## Main results

* `GradedAlgHom.baseChange_id` and `GradedAlgHom.baseChange_comp`: base change is functorial.
* `GradedAlgHom.baseChange_injective`: a homomorphism `A → B` is determined by its base change if
  `B → S ⊗ B` is injective.
* `GradedAlgHom.exists_baseChange_eq_of_injective`: if `B → S ⊗ B` is injective, a homomorphism
  `S ⊗ A → S ⊗ B` descends to `A → B` when its values on generators of `A` do.
-/

public section

open scoped TensorProduct

namespace GradedAlgHom

variable {R G A B C : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddMonoid G] [DecidableEq G] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C] {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜]
  {ℬ : G → Submodule R B} [GradedAlgebra ℬ] {𝒞 : G → Submodule R C} [GradedAlgebra 𝒞]

/-- The base change `S ⊗ A → S ⊗ B` of a homomorphism `A → B` of graded `R`-algebras. Under
`GradedAlgHom.liftEquiv` it corresponds to the composite `A → B → S ⊗ B`. -/
noncomputable def baseChange (f : 𝒜 →ₐᵍ[R] ℬ) :
    (fun i ↦ (𝒜 i).baseChange S) →ₐᵍ[S] fun i ↦ (ℬ i).baseChange S :=
  liftEquiv 𝒜 (fun i ↦ (ℬ i).baseChange S) ((includeRight S ℬ).comp f)

@[simp]
theorem baseChange_tmul (f : 𝒜 →ₐᵍ[R] ℬ) (s : S) (a : A) :
    f.baseChange S (s ⊗ₜ a) = s ⊗ₜ f a := by
  rw [baseChange, liftEquiv_tmul, comp_apply, includeRight_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

@[simp]
theorem baseChange_toAlgHom (f : 𝒜 →ₐᵍ[R] ℬ) :
    (f.baseChange S).toAlgHom = Algebra.TensorProduct.map (AlgHom.id S S) f.toAlgHom := by
  ext a
  simp

@[simp]
theorem baseChange_id :
    (GradedAlgHom.id R 𝒜).baseChange S = .id S fun i ↦ (𝒜 i).baseChange S :=
  coe_toAlgHom_injective (by simp)

@[simp]
theorem baseChange_comp (g : ℬ →ₐᵍ[R] 𝒞) (f : 𝒜 →ₐᵍ[R] ℬ) :
    (g.comp f).baseChange S = (g.baseChange S).comp (f.baseChange S) :=
  coe_toAlgHom_injective <| by
    ext a
    simp

variable {S}

/-- If `B → S ⊗ B` is injective, then a homomorphism `A → B` of graded `R`-algebras is determined by
its base change to `S`. -/
theorem baseChange_injective
    (hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B)) :
    Function.Injective (baseChange S : (𝒜 →ₐᵍ[R] ℬ) → _) := fun f g h ↦ by
  ext a
  apply hinj
  simpa only [baseChange_tmul, Algebra.TensorProduct.includeRight_apply] using congr($h (1 ⊗ₜ a))

/-- **Descent of graded homomorphisms.** Suppose that `B → S ⊗ B` is injective, and let `φ` be a
homomorphism `S ⊗ A → S ⊗ B` of graded `S`-algebras. If `A` is generated as an algebra by elements
`x i` such that `φ (1 ⊗ x i) = 1 ⊗ y i` for elements `y i` of `B`, then `φ` is the base change of a
homomorphism `A → B` of graded `R`-algebras, which sends `x i` to `y i`. The `x i` need not be
homogeneous. By `GradedAlgHom.baseChange_injective` the homomorphism `A → B` is unique.

The homomorphism of algebras comes from `AlgHom.range_comp_left_eq_of_adjoin_eq_top`, and it
preserves degrees by `Graded.map_mem_iff_of_injective`. -/
theorem exists_baseChange_eq_of_injective
    (hinj : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B))
    (φ : (fun i ↦ (𝒜 i).baseChange S) →ₐᵍ[S] fun i ↦ (ℬ i).baseChange S)
    {κ : Type*} {x : κ → A} (hx : Algebra.adjoin R (Set.range x) = ⊤) {y : κ → B}
    (h : ∀ i, φ (1 ⊗ₜ x i) = 1 ⊗ₜ y i) :
    ∃ f : 𝒜 →ₐᵍ[R] ℬ, f.baseChange S = φ ∧ ∀ i, f (x i) = y i := by
  -- the homomorphism `A → S ⊗ B` corresponding to `φ`
  let ψ := (liftEquiv 𝒜 fun i ↦ (ℬ i).baseChange S).symm φ
  have hψ_mem : ψ.toAlgHom ∈ Set.range fun g : A →ₐ[R] B ↦
      (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).comp g := by
    rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top _ hinj hx]
    refine fun i ↦ ⟨y i, ?_⟩
    rw [Algebra.TensorProduct.includeRight_apply, coe_toAlgHom, liftEquiv_symm_apply, h]
  obtain ⟨g, hg⟩ := hψ_mem
  have hg_apply (a : A) : (1 : S) ⊗ₜ[R] g a = φ (1 ⊗ₜ a) := by
    rw [← liftEquiv_symm_apply, ← coe_toAlgHom, ← hg, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply]
  have hinj' : Function.Injective (includeRight S ℬ) := fun a b hab ↦ hinj <| by
    simpa only [includeRight_apply, Algebra.TensorProduct.includeRight_apply] using hab
  refine ⟨{ toAlgHom := g, map_mem := fun {i a} ha ↦ ?_ }, ?_, fun i ↦ hinj ?_⟩
  · refine (Graded.map_mem_iff_of_injective (includeRight S ℬ) hinj').mp ?_
    rw [includeRight_apply]
    exact (hg_apply a).symm ▸ φ.map_mem (Submodule.tmul_mem_baseChange_of_mem 1 ha)
  · refine (liftEquiv 𝒜 fun i ↦ (ℬ i).baseChange S).symm.injective (GradedAlgHom.ext fun a ↦ ?_)
    rw [liftEquiv_symm_apply, liftEquiv_symm_apply, baseChange_tmul, ← hg_apply, coe_mk]
  · simp only [coe_mk, Algebra.TensorProduct.includeRight_apply, hg_apply, h]

end GradedAlgHom

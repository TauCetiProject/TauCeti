/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Semilinear maps that exhibit a base change

Let `σ : R →+* S` be a homomorphism of commutative semirings, `M` an `R`-module and `N` an
`S`-module. A `σ`-semilinear map `f : M →ₛₗ[σ] N` has a linearization
`S ⊗[R, σ] M →ₗ[S] N`, `s ⊗ m ↦ s • f m`. This file names the condition that the linearization is
an isomorphism, that is, that `f` exhibits `N` as the base change of `M` along `σ`, and records the
resulting universal property for semilinear maps.

It is Mathlib's `IsBaseChange` for the algebra structure on `S` given by `σ`. Stating it for a ring
homomorphism allows `S = R` with `σ` an endomorphism, such as the Frobenius, where the algebra
structure given by `σ` must not compete with the standard one.

For bundled modules in a common universe, `ModuleCat.extendScalarsHomEquivSemilinearMap` linearizes
semilinear maps through the extension-restriction adjunction. Here the modules are unbundled, lie in
arbitrary universes, and `N` is any module satisfying the universal property.

## Main definitions

* `LinearMap.IsSemilinearBaseChange`: the linearization of `f` is an isomorphism.
* `LinearMap.IsSemilinearBaseChange.lift`: the `S`-linear map out of `N` induced by a semilinear map
  out of `M`.
* `LinearMap.IsSemilinearBaseChange.map`: the base change of an `R`-linear map.

## Main results

* `LinearMap.IsSemilinearBaseChange.hom_ext`: an `S`-linear map out of `N` is determined by its
  values on the image of `f`.
* `LinearMap.IsSemilinearBaseChange.map_id`, `LinearMap.IsSemilinearBaseChange.map_comp`:
  functoriality of the base change.
* `LinearEquiv.isSemilinearBaseChange`: a semilinear equivalence along a ring isomorphism is a base
  change.
-/

public section

namespace LinearMap

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
  {M N P : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
  [AddCommMonoid P] [Module S P]

/-- A `σ`-semilinear map `f : M →ₛₗ[σ] N` exhibits `N` as the base change of `M` along `σ` if its
linearization `S ⊗[R, σ] M → N`, `s ⊗ m ↦ s • f m`, is an isomorphism. -/
def IsSemilinearBaseChange (f : M →ₛₗ[σ] N) : Prop :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange S ({ f with map_smul' := f.map_smulₛₗ } : M →ₗ[R] N)

namespace IsSemilinearBaseChange

variable {f : M →ₛₗ[σ] N}

/-- The `S`-linear map out of the base change `N` of `M` induced by a `σ`-semilinear map out of
`M`. -/
noncomputable def lift (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) : N →ₗ[S] P :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  letI := Module.compHom P σ
  haveI : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange.lift h ({ g with map_smul' := g.map_smulₛₗ } : M →ₗ[R] P)

@[simp]
theorem lift_apply (h : f.IsSemilinearBaseChange) (g : M →ₛₗ[σ] P) (m : M) :
    h.lift g (f m) = g m :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  letI := Module.compHom P σ
  haveI : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange.lift_eq h ({ g with map_smul' := g.map_smulₛₗ } : M →ₗ[R] P) m

/-- An `S`-linear map out of the base change `N` of `M` is determined by its values on the image
of `M`. -/
theorem hom_ext (h : f.IsSemilinearBaseChange) {g₁ g₂ : N →ₗ[S] P}
    (hg : ∀ m, g₁ (f m) = g₂ (f m)) : g₁ = g₂ :=
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange.algHom_ext h g₁ g₂ hg

section Map

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N₁] [Module S N₁]
  [AddCommMonoid N₂] [Module S N₂] [AddCommMonoid N₃] [Module S N₃]
  {f₁ : M₁ →ₛₗ[σ] N₁} {f₂ : M₂ →ₛₗ[σ] N₂}

/-- The base change along `σ` of an `R`-linear map `g : M₁ →ₗ[R] M₂`: the unique `S`-linear map
`N₁ → N₂` sending `f₁ m` to `f₂ (g m)`. -/
noncomputable def map (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) :
    N₁ →ₗ[S] N₂ :=
  h.lift (f₂.comp g)

@[simp]
theorem map_apply (h : f₁.IsSemilinearBaseChange) (f₂ : M₂ →ₛₗ[σ] N₂) (g : M₁ →ₗ[R] M₂) (m : M₁) :
    h.map f₂ g (f₁ m) = f₂ (g m) :=
  h.lift_apply _ m

/-- The base change of the identity is the identity. -/
@[simp]
theorem map_id (h : f₁.IsSemilinearBaseChange) : h.map f₁ LinearMap.id = LinearMap.id :=
  h.hom_ext fun m ↦ by simp

/-- Base change preserves composition. -/
theorem map_comp (h₁ : f₁.IsSemilinearBaseChange) (h₂ : f₂.IsSemilinearBaseChange)
    (f₃ : M₃ →ₛₗ[σ] N₃) (g₂ : M₂ →ₗ[R] M₃) (g₁ : M₁ →ₗ[R] M₂) :
    h₁.map f₃ (g₂.comp g₁) = (h₂.map f₃ g₂).comp (h₁.map f₂ g₁) :=
  h₁.hom_ext fun m ↦ by simp

end Map

end IsSemilinearBaseChange

end LinearMap

/-- A semilinear equivalence along a ring isomorphism exhibits its target as a base change of its
source. -/
theorem LinearEquiv.isSemilinearBaseChange {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    (e : M ≃ₛₗ[σ] N) : e.toLinearMap.IsSemilinearBaseChange := by
  let := σ.toAlgebra
  let := Module.compHom N σ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  refine IsBaseChange.of_lift_unique _ fun Q _ _ _ _ g ↦ ?_
  refine ⟨{ toFun := fun n ↦ g (e.symm n)
            map_add' := by simp
            map_smul' := fun s n ↦ ?_ }, LinearMap.ext fun m ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [map_smulₛₗ, g.map_smul, RingHom.id_apply, ← algebraMap_smul S (σ' s) (g (e.symm n))]
    exact congrArg (· • g (e.symm n)) RingHomInvPair.comp_apply_eq₂
  · exact congrArg g (e.symm_apply_apply m)
  · refine LinearMap.ext fun n ↦ ?_
    obtain ⟨m, rfl⟩ := e.surjective n
    exact (LinearMap.congr_fun hg' m).trans (congrArg g (e.symm_apply_apply m).symm)

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Exactness of induction into a corner

Let `e` be an idempotent of a ring `B` and `φ : A →+* eBe` a ring homomorphism into its corner.
Induction `N ↦ Be ⊗_A N` along `φ` (`IsIdempotentElem.Induction.functor`) is always right exact,
being a left adjoint; comparing with induction of `ULift`ed modules, this holds at every source
module universe. If the left ideal `Be` is projective as a right `A`-module through `φ`, it
is exact: it preserves exact sequences and injections, hence finite limits.

The induced maps are the maps `Be ⊗_A g` of balanced tensor products
(`IsIdempotentElem.Induction.coe_map`), so this is exactness of tensoring with a projective right
module (`TauCeti.BalancedTensorProduct.lTensor_exact_of_projective`).

## Main results

* `IsIdempotentElem.Induction.map_exact`: induction along `φ` preserves exact sequences when `Be`
  is a projective right `A`-module.
* `IsIdempotentElem.Induction.map_injective`: it preserves injections.
* The functor `IsIdempotentElem.Induction.functor he φ` preserves finite colimits at every source
  module universe, and finite limits when `Be` is a projective right `A`-module.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, for induction along non-unital embeddings and its exactness.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  Proposition (4.3), p. 123.
-/

public section

open CategoryTheory

namespace IsIdempotentElem.Induction

universe u₁ u₂ v

variable {A : Type u₁} {B : Type u₂} [Ring A] [Ring B] {e : B} {he : IsIdempotentElem e}
  {φ : A →+* he.Corner}
  {N N' N'' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
  [AddCommGroup N''] [Module A N'']

/-- Induction of `ULift N` agrees with induction of `N`: the natural isomorphism induced by
`ULift.moduleEquiv`. -/
private noncomputable def uliftFunctorCompFunctorIso :
    ModuleCat.uliftFunctor.{u₂, v} A ⋙ functor.{u₁, u₂, max u₂ v} he φ ≅
      functor.{u₁, u₂, v} he φ :=
  NatIso.ofComponents (fun N ↦ (mapEquiv he φ (ULift.moduleEquiv (R := A) (M := N))).toModuleIso)
    fun {X _} g ↦ ModuleCat.hom_ext <| by
      simp only [LinearEquiv.toModuleIso_hom, mapEquiv_toLinearMap]
      -- Rewriting with uliftFunctor_map leaves its ofHom source and target definitionally
      -- equal to, but syntactically different from, the uliftFunctor objects. Then hom_comp
      -- and functor_map_hom cannot match; change exposes the underlying linear maps together.
      change map he φ _ ∘ₗ map he φ (ULift.moduleEquiv.symm.toLinearMap ∘ₗ g.hom ∘ₗ
        (ULift.moduleEquiv (R := A) (M := X)).toLinearMap) = map he φ g.hom ∘ₗ map he φ _
      rw [← map_comp, ← map_comp, ← LinearMap.comp_assoc, LinearEquiv.comp_symm,
        LinearMap.id_comp]

/-- Induction is right exact at every source module universe: at universe `max u₂ v` it is a left
adjoint, and induction of `N` agrees with induction of `ULift N`. -/
instance : Limits.PreservesFiniteColimits (functor.{u₁, u₂, v} he φ) :=
  Limits.preservesFiniteColimits_of_natIso uliftFunctorCompFunctorIso

section Projective

variable [Module.Projective Aᵐᵒᵖ (he.InductionBimodule φ)]

/-- **Induction along a projective corner bimodule is exact.** If `Be` is a projective right
`A`-module through `φ`, then induction sends an exact sequence `N → N' → N''` to an exact
sequence. -/
theorem map_exact {g : N →ₗ[A] N'} {g' : N' →ₗ[A] N''} (h : Function.Exact g g') :
    Function.Exact (map he φ g) (map he φ g') := by
  rw [coe_map, coe_map]
  exact TauCeti.BalancedTensorProduct.lTensor_exact_of_projective h

/-- If `Be` is a projective right `A`-module through `φ`, then induction preserves injections. -/
theorem map_injective {g : N →ₗ[A] N'} (hg : Function.Injective g) :
    Function.Injective (map he φ g) := by
  rw [coe_map]
  exact TauCeti.BalancedTensorProduct.lTensor_injective_of_projective hg

/-- If `Be` is a projective right `A`-module through `φ`, then induction sends exact short
complexes to exact short complexes. -/
theorem functor_map_exact (S : ShortComplex (ModuleCat.{v} A)) (hS : S.Exact) :
    (S.map (functor he φ)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact map_exact hS

/-- If `Be` is a projective right `A`-module through `φ`, then induction is left exact. -/
instance : Limits.PreservesFiniteLimits (functor.{u₁, u₂, v} he φ) :=
  And.left (((Functor.exact_tfae (functor.{u₁, u₂, v} he φ)).out 2 4).mp functor_map_exact)

end Projective

end IsIdempotentElem.Induction

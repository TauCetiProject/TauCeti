/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Exact

/-!
# Exactness of induction into a corner

Let `e` be an idempotent of a ring `B` and `φ : A →+* eBe` a ring homomorphism into its corner.
Induction `N ↦ Be ⊗_A N` along `φ` (`IsIdempotentElem.Induction.functor`) is always right exact,
being a left adjoint. If the left ideal `Be` is projective as a right `A`-module through `φ`, it
is exact: it preserves exact sequences and injections, hence finite limits.

The induced maps are the maps `Be ⊗_A g` of balanced tensor products
(`IsIdempotentElem.Induction.coe_map`), so this is exactness of tensoring with a projective right
module (`TauCeti.BalancedTensorProduct.lTensor_exact_of_projective`).

## Main results

* `IsIdempotentElem.Induction.map_exact`: induction along `φ` preserves exact sequences when `Be`
  is a projective right `A`-module.
* `IsIdempotentElem.Induction.map_injective`: it preserves injections.
* The functor `IsIdempotentElem.Induction.functor he φ` then preserves finite limits.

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

/-- The map induced by `g` is the map `Be ⊗_A g` of balanced tensor products. -/
theorem coe_map (g : N →ₗ[A] N') :
    ⇑(map he φ g) = TauCeti.BalancedTensorProduct.lTensor ℤ (he.InductionBimodule φ) g := by
  funext x
  induction x using induction_on with
  | tmul b n => rw [map_tmul, tmul_def, tmul_def, TauCeti.BalancedTensorProduct.lTensor_tmul]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]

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

private theorem functor_preservesFiniteLimitsAndColimits :
    Limits.PreservesFiniteLimits (functor.{u₁, u₂, v} he φ) ∧
      Limits.PreservesFiniteColimits (functor.{u₁, u₂, v} he φ) :=
  ((Functor.exact_tfae (functor.{u₁, u₂, v} he φ)).out 2 4).mp functor_map_exact

/-- If `Be` is a projective right `A`-module through `φ`, then induction is left exact. -/
instance : Limits.PreservesFiniteLimits (functor.{u₁, u₂, v} he φ) :=
  functor_preservesFiniteLimitsAndColimits.1

end IsIdempotentElem.Induction

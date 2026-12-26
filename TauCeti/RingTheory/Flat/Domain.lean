/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Domain

/-!
# Tensor products of injective maps from flat modules over a domain

Let `R` be a domain and let `f : N → V` and `g : T → W` be injective `R`-linear maps from flat
modules. Mathlib's `TensorProduct.map_injective_of_flat_flat_of_isDomain` shows that
`N ⊗[R] T → V ⊗[R] W` is injective. This file gives the version with values in `V ⊗[K] W`, for a
ring `K` acting on `V` and `W`, when `V ⊗[K] W` and `V ⊗[R] W` agree, as they do for `K = Frac R`.

## Main results

* `TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain`: the map
  `N ⊗[R] T → V ⊗[K] W`, `x ⊗ t ↦ f x ⊗ g t`, is injective.
-/

public section

open scoped TensorProduct

/-- For injective linear maps `f : N → V` and `g : T → W` from flat modules over a domain `R` to
modules over `K`, the map `N ⊗[R] T → V ⊗[K] W`, `x ⊗ t ↦ f x ⊗ g t`, is injective as soon as
tensors in `V ⊗[R] W` are balanced over `K`, for instance when `K` is the fraction field of `R`
(`IsLocalization.tensorProduct_compatibleSMul`). -/
theorem TensorProduct.mapOfCompatibleSMul_comp_map_injective_of_isDomain
    {R K N T V W : Type*} [CommRing R] [IsDomain R] [CommSemiring K] [Algebra R K]
    [AddCommMonoid N] [Module R N] [AddCommMonoid T] [Module R T]
    [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommMonoid W] [Module R W] [Module K W] [IsScalarTower R K W]
    [TensorProduct.CompatibleSMul R K V W] [Module.Flat R N] [Module.Flat R T]
    {f : N →ₗ[R] V} {g : T →ₗ[R] W} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective
      (TensorProduct.mapOfCompatibleSMul K R R V W ∘ₗ TensorProduct.map f g) := by
  let := Module.addCommMonoidToAddCommGroup R (M := N)
  let := Module.addCommMonoidToAddCommGroup R (M := T)
  let := Module.addCommMonoidToAddCommGroup R (M := V)
  let := Module.addCommMonoidToAddCommGroup R (M := W)
  -- Followed by the quotient map `V ⊗[K] W → V ⊗[R] W`, it is the tensor product of `f` and `g`.
  have h : TensorProduct.mapOfCompatibleSMul R K R V W ∘ₗ
      TensorProduct.mapOfCompatibleSMul K R R V W ∘ₗ TensorProduct.map f g =
        TensorProduct.map f g :=
    TensorProduct.ext' fun x y => by simp
  refine .of_comp (f := TensorProduct.mapOfCompatibleSMul R K R V W) ?_
  rw [← LinearMap.coe_comp, h]
  exact TensorProduct.map_injective_of_flat_flat_of_isDomain f g hf hg

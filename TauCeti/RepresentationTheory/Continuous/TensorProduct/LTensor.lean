/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TensorProduct

/-!
# Tensoring intertwining maps with a representation

For an intertwining map `T : π →ⁱL ρ` between continuous representations of a monoid `G` on inner
product spaces `E` and `F`, and a continuous representation `σ` of `G` on an inner product space
`X`, the operator `1 ⊗ T : X ⊗ E →L[𝕜] X ⊗ F` (Mathlib's `ContinuousLinearMap.lTensor`) intertwines
the tensor product representations `σ ⊗ π` and `σ ⊗ ρ`, on which `g` acts by `σ g ⊗ π g` and
`σ g ⊗ ρ g`. This is `ContIntertwiningMap.lTensor σ T`, the operator `T` twisted by `σ`.

The representations `π` and `ρ` of interest in index theory, such as the translation actions on
spaces of `L²` sections, are only strongly continuous, and so is their tensor product with a
strongly continuous `σ` (`ContRepresentation.continuous_tprod_apply`).

## Main definitions

* `ContIntertwiningMap.lTensor σ T`: the intertwining map `1 ⊗ T : σ ⊗ π →ⁱL σ ⊗ ρ`.

## Main statements

* `ContRepresentation.continuous_tprod_apply`: the tensor product of strongly continuous
  representations is strongly continuous.
* `ContIntertwiningMap.toContinuousLinearMap_lTensor` and `ContIntertwiningMap.lTensor_tmul`: the
  operator underlying `ContIntertwiningMap.lTensor σ T` is `1 ⊗ T`.
-/

public section

open scoped TensorProduct

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- **The tensor product of strongly continuous representations is strongly continuous**: if
`g ↦ π g v` and `g ↦ ρ g w` are continuous for all `v` and `w`, so is `g ↦ (π ⊗ ρ) g x` for every
`x` in the algebraic tensor product. -/
theorem continuous_tprod_apply (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) (x : V ⊗[𝕜] W) :
    Continuous fun g ↦ π.tprod ρ g x := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    simp_rw [tprod_apply, TensorProduct.mapL_tmul]
    exact TensorProduct.continuous_tmul.comp ((hπ v).prodMk (hρ w))
  | add x y hx hy =>
    simp_rw [map_add]
    exact hx.add hy

end ContRepresentation

namespace ContIntertwiningMap

open ContRepresentation

variable {𝕜 G X E F : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {π : ContRepresentation 𝕜 G E} {ρ : ContRepresentation 𝕜 G F}

/-- **The twist of an intertwining map by a representation**: for `T : π →ⁱL ρ` and a
representation `σ` on `X`, the operator `1 ⊗ T : X ⊗ E →L[𝕜] X ⊗ F` intertwines `σ ⊗ π` with
`σ ⊗ ρ`. -/
noncomputable def lTensor (σ : ContRepresentation 𝕜 G X) (T : π →ⁱL ρ) :
    σ.tprod π →ⁱL σ.tprod ρ where
  __ := T.toContinuousLinearMap.lTensor X
  isIntertwining' g := ContinuousLinearMap.coe_injective <| TensorProduct.ext' fun x v ↦ by
    simp [ContRepresentation.tprod_apply, T.isIntertwining]

variable (σ : ContRepresentation 𝕜 G X) (T : π →ⁱL ρ)

/-- The operator underlying `ContIntertwiningMap.lTensor σ T` is `1 ⊗ T`. -/
@[simp]
theorem toContinuousLinearMap_lTensor :
    (T.lTensor σ).toContinuousLinearMap = T.toContinuousLinearMap.lTensor X :=
  (rfl)

/-- `ContIntertwiningMap.lTensor σ T` sends `x ⊗ v` to `x ⊗ T v`. -/
@[simp]
theorem lTensor_tmul (x : X) (v : E) : T.lTensor σ (x ⊗ₜ v) = x ⊗ₜ T v :=
  (rfl)

end ContIntertwiningMap

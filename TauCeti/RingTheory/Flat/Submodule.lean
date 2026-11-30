/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Intersections of submodules under flat base change

Mathlib's `Submodule.baseChange` extends an `R`-submodule `P` of `M` to the `A`-submodule
`A ⊗ P` of `A ⊗[R] M`. Over a flat coefficient algebra this extension commutes with finite
intersections: `A ⊗ (P₁ ⊓ P₂) = A ⊗ P₁ ⊓ A ⊗ P₂` (`Submodule.baseChange_inf_of_flat`), because
`P₁ ⊓ P₂` is the kernel of `M → M ⧸ P₁ × M ⧸ P₂` and flat base change preserves kernels.

The same holds for an abstract base change `ρ : M → N` along `R → S` in the sense of
`IsBaseChange`, where the extension of `P` is the `S`-span of `ρ(P)`
(`IsBaseChange.span_image_eq_map_baseChange`): for `S` flat over `R`,
`span S (ρ(P₁ ⊓ P₂)) = span S (ρ(P₁)) ⊓ span S (ρ(P₂))` (`IsBaseChange.span_image_inf_of_flat`).
This is the form used for restriction of sections of a quasi-coherent sheaf between affine opens,
which is a flat base change.

## Main results

* `Submodule.baseChange_inf_of_flat`: flat extension of scalars commutes with intersections.
* `IsBaseChange.span_image_eq_map_baseChange`: the span of the image of a submodule under a base
  change map is its extension of scalars.
* `IsBaseChange.span_image_inf_of_flat`: along a flat ring map, spans of images under a base change
  map commute with intersections.
-/

public section

open TensorProduct

namespace Submodule

variable {R : Type*} (A : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Ring A]
  [Algebra R A] [Module.Flat R A] (M₁ M₂ : Submodule R M)

/-- Over a flat coefficient algebra, extension of scalars commutes with intersections of
submodules: `A ⊗ (M₁ ⊓ M₂) = A ⊗ M₁ ⊓ A ⊗ M₂` inside `A ⊗[R] M`. -/
theorem baseChange_inf_of_flat :
    (M₁ ⊓ M₂).baseChange A = M₁.baseChange A ⊓ M₂.baseChange A := by
  rw [← ker_baseChange_mkQ_prod_mkQ, LinearMap.ker_baseChange_of_flat, LinearMap.ker_prod,
    ker_mkQ, ker_mkQ]

end Submodule

namespace IsBaseChange

section Semiring

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  {ρ : M →ₗ[R] N}

/-- For a base change `ρ : M → N` along `R → S`, the `S`-span of the image of an `R`-submodule `P`
of `M` is the image of its extension of scalars `S ⊗ P` under the identification
`S ⊗[R] M ≃ N`. -/
theorem span_image_eq_map_baseChange (hρ : IsBaseChange S ρ) (P : Submodule R M) :
    Submodule.span S (ρ '' P) = (P.baseChange S).map hρ.equiv.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  congr 1
  exact Set.image_congr fun m _ ↦ by simp [hρ.equiv_tmul]

end Semiring

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  {ρ : M →ₗ[R] N}

/-- Along a flat ring map `R → S`, spans of images under a base change map `ρ : M → N` commute with
intersections: `span S (ρ(P₁ ⊓ P₂)) = span S (ρ(P₁)) ⊓ span S (ρ(P₂))`. -/
theorem span_image_inf_of_flat (hρ : IsBaseChange S ρ) (P₁ P₂ : Submodule R M) :
    Submodule.span S (ρ '' ↑(P₁ ⊓ P₂)) =
      Submodule.span S (ρ '' P₁) ⊓ Submodule.span S (ρ '' P₂) := by
  rw [hρ.span_image_eq_map_baseChange, hρ.span_image_eq_map_baseChange,
    hρ.span_image_eq_map_baseChange, Submodule.baseChange_inf_of_flat]
  exact Submodule.map_inf _ hρ.equiv.injective

end IsBaseChange

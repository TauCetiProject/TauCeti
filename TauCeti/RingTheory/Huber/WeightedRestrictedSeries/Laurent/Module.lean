/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Cover

import TauCeti.LinearAlgebra.TensorProduct.RightExactness

/-!
# The simple Laurent Čech sequence with coefficients in a module

Let `A` be a nonarchimedean ring and `f ∈ A`. The file
`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Laurent.Cover` defines the `A`-algebras

```text
B₁ = A⟨X⟩/(f - X),   B₂ = A⟨X⟩/(1 - fX),   B₁₂ = A⟨X, Y⟩/(1 - XY, f - X)
```

as algebraic quotients by the relation ideals. They are the coordinate rings of the two pieces
`{|f| ≤ 1}` and `{|f| ≥ 1}` and of their overlap only when these ideals are closed. For an
`A`-module `M` this file studies the algebraic tensor sequence

```text
0 → M → (B₁ ⊗ M) × (B₂ ⊗ M) → B₁₂ ⊗ M → 0
```

with the pair of restrictions as first map and "second restriction minus first restriction" as
second map. If `A` is complete and Hausdorff, then it is exact at the last two places for every
`M`. Injectivity of the first map is not proved in this file.

The file `TauCeti.AlgebraicGeometry.Rigid.Affinoid.LaurentCover.Module` has the same sequence for a
normed ultrametric ring `A`, with the Gauss-normed Laurent fraction algebras as `B₁`, `B₂`, `B₁₂`.
Here the topology of `A` need not come from a norm. Both files use the general statements of
`TauCeti.LinearAlgebra.TensorProduct.RightExactness`.

## Main definitions

* `TauCeti.Huber.laurentCoverModuleAugmentation`: the pair of restriction maps.
* `TauCeti.Huber.laurentCoverModuleDiff`: the second restriction minus the first one.

## Main results

* `TauCeti.Huber.laurentCoverModuleAugmentation_natural` and
  `TauCeti.Huber.laurentCoverModuleDiff_natural`: both maps commute with every `A`-linear map
  `M → N`.
* `TauCeti.Huber.exact_laurentCoverModuleAugmentation_laurentCoverModuleDiff` and
  `TauCeti.Huber.laurentCoverModuleDiff_surjective`: exactness at the last two places, for every
  module over a complete Hausdorff nonarchimedean ring.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  arXiv:1602.06899, §2.4, Lemma 2.4.13, right column of the diagram (2.4.13.1).
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Lemma 8.33, for `M = A`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Huber

variable {A : Type*} [CommRing A]

section Maps

variable [TopologicalSpace A] [NonarchimedeanRing A]

/-- `laurentCoverDiff` is the first restriction minus the second one, so its negative has the
sign of `laurentCoverModuleDiff`. -/
private theorem neg_laurentCoverDiff_apply (f : A) (u : laurentCoverLe A f)
    (v : laurentCoverGe A f) :
    (-laurentCoverDiff A f) (u, v) =
      (laurentCoverGeToOverlap A f).toLinearMap v -
        (laurentCoverLeToOverlap A f).toLinearMap u := by
  simp

variable (M : Type*) [AddCommMonoid M] [Module A M]

/-- The pair of restriction maps `M → (B₁ ⊗ M) × (B₂ ⊗ M)`, `x ↦ (1 ⊗ x, 1 ⊗ x)`, for the quotient
presentations `B₁ = A⟨X⟩/(f - X)` and `B₂ = A⟨X⟩/(1 - fX)`. -/
noncomputable def laurentCoverModuleAugmentation (f : A) :
    M →ₗ[A] (laurentCoverLe A f ⊗[A] M) × (laurentCoverGe A f ⊗[A] M) :=
  (TensorProduct.mk A (laurentCoverLe A f) M 1).prod (TensorProduct.mk A (laurentCoverGe A f) M 1)

/-- The augmentation sends `x` to `1 ⊗ x` on both pieces. -/
@[simp]
theorem laurentCoverModuleAugmentation_apply (f : A) (x : M) :
    laurentCoverModuleAugmentation M f x = (1 ⊗ₜ x, 1 ⊗ₜ x) := (rfl)

/-- The Čech differential `(B₁ ⊗ M) × (B₂ ⊗ M) → B₁₂ ⊗ M` for the quotient presentations
`B₁ = A⟨X⟩/(f - X)`, `B₂ = A⟨X⟩/(1 - fX)` and `B₁₂ = A⟨X, Y⟩/(1 - XY, f - X)`: the restriction of
the second component minus the restriction of the first one. -/
noncomputable def laurentCoverModuleDiff (f : A) :
    (laurentCoverLe A f ⊗[A] M) × (laurentCoverGe A f ⊗[A] M) →ₗ[A]
      laurentCoverOverlap A f ⊗[A] M :=
  ((laurentCoverGeToOverlap A f).toLinearMap.rTensor M).comp (LinearMap.snd A _ _) -
    ((laurentCoverLeToOverlap A f).toLinearMap.rTensor M).comp (LinearMap.fst A _ _)

/-- The differential is the second restriction minus the first one. -/
@[simp]
theorem laurentCoverModuleDiff_apply (f : A)
    (z : (laurentCoverLe A f ⊗[A] M) × (laurentCoverGe A f ⊗[A] M)) :
    laurentCoverModuleDiff M f z =
      (laurentCoverGeToOverlap A f).toLinearMap.rTensor M z.2 -
        (laurentCoverLeToOverlap A f).toLinearMap.rTensor M z.1 := (rfl)

/-- The pair of restriction maps commutes with every `A`-linear map `ψ : M → N`. -/
theorem laurentCoverModuleAugmentation_natural {N : Type*} [AddCommMonoid N] [Module A N]
    (f : A) (ψ : M →ₗ[A] N) (x : M) :
    ((ψ.lTensor (laurentCoverLe A f)).prodMap (ψ.lTensor (laurentCoverGe A f)))
        (laurentCoverModuleAugmentation M f x) =
      laurentCoverModuleAugmentation N f (ψ x) := by
  simp

/-- The Čech differential commutes with every `A`-linear map `ψ : M → N`. -/
theorem laurentCoverModuleDiff_natural {N : Type*} [AddCommMonoid N] [Module A N]
    (f : A) (ψ : M →ₗ[A] N) (z : (laurentCoverLe A f ⊗[A] M) × (laurentCoverGe A f ⊗[A] M)) :
    ψ.lTensor (laurentCoverOverlap A f) (laurentCoverModuleDiff M f z) =
      laurentCoverModuleDiff N f
        (((ψ.lTensor (laurentCoverLe A f)).prodMap (ψ.lTensor (laurentCoverGe A f))) z) :=
  LinearMap.congr_fun (TensorProduct.lTensor_comp_sub_rTensor _ _ ψ) z

end Maps

section Exact

variable (M : Type*) [AddCommGroup M] [Module A M]

variable [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A]
  [T0Space A]

/-- The negative of `laurentCoverDiff` is surjective. -/
private theorem neg_laurentCoverDiff_surjective (f : A) :
    Function.Surjective (-laurentCoverDiff A f) :=
  neg_surjective.comp (laurentCoverDiff_surjective A f)

/-- **Exactness in the middle of the simple Laurent sequence with coefficients in a module.** Over a
complete Hausdorff nonarchimedean ring, a pair of elements of `B₁ ⊗ M` and `B₂ ⊗ M` has equal
restrictions to the overlap exactly when it comes from one element of `M`. -/
theorem exact_laurentCoverModuleAugmentation_laurentCoverModuleDiff (f : A) :
    Function.Exact (laurentCoverModuleAugmentation M f) (laurentCoverModuleDiff M f) :=
  TensorProduct.exact_prod_mk_one_sub_rTensor M (neg_laurentCoverDiff_apply f)
    (fun z ↦ by simpa using exact_algebraMap_laurentCoverDiff A f z)
    (neg_laurentCoverDiff_surjective f)

/-- **Surjectivity in the simple Laurent sequence with coefficients in a module.** Over a complete
Hausdorff nonarchimedean ring, every element of `B₁₂ ⊗ M` is a difference of restrictions. -/
theorem laurentCoverModuleDiff_surjective (f : A) :
    Function.Surjective (laurentCoverModuleDiff M f) :=
  TensorProduct.sub_rTensor_surjective M (neg_laurentCoverDiff_apply f)
    (neg_laurentCoverDiff_surjective f)

end Exact

end TauCeti.Huber

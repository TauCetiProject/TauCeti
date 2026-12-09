/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.Resolution
public import TauCeti.RepresentationTheory.Tensor.Pi.Resolution

/-!
# Tensor products of tensor-induced resolutions

Let `(U i)_{i ∈ I}` be a finite family of compact open subgroups of finite index in a topological
group `G`, and let `A i` be smooth discrete `U i`-representations in which every element is its
own additive inverse. Each tensor-induced total resolution `Ind⊗_{U i}^G P(A i)` is contracted
onto `Ind⊗_{U i}^G A i` (`TauCeti.smoothTensorInducedGradedResolutionContraction`), so their
tensor product over `I` is contracted onto `⨂_i Ind⊗_{U i}^G A i`
(`TauCeti.smoothTensorInducedPiResolutionContraction`): the augmentation and retraction act
factor by factor, and the homotopy is the ordered slot homotopy of
`TauCeti.smoothPiTensorProductContraction`.

The contraction is an abbreviation for an instance of `TauCeti.smoothPiTensorProductContraction`,
so that the results about that construction, such as the splitting of the class of a block tensor
as a cup product, apply to it directly.

This is the complex in which the double-coset formula for Evens' norm is computed: restricted to
a subgroup `V`, the tensor-induced resolution of `A` decomposes over the double cosets
`V \ G / U`, and each orbit factor is compared with the tensor-induced resolution of the
restriction of `A` to the corresponding Mackey subgroup.

## Main definitions

* `TauCeti.smoothTensorInducedPiResolutionContraction`: the contraction of the tensor product of
  the tensor-induced total resolutions.

## Main results

* `TauCeti.smoothTensorInducedPiResolutionContraction_ι_apply`: its augmentation applies the
  tensor-induced augmentation in every factor.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*, Trans. Amer.
  Math. Soc. **108** (1963), §6, Proposition 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Family

variable {I : Type x} [Fintype I]
  (U : I → Subgroup G) (hU : ∀ i, IsOpen (U i : Set G)) (s : ∀ i, (U i).LeftTransversal)
  [∀ i, (U i).FiniteIndex] [∀ i, CompactSpace (U i)] [∀ i, Fintype (G ⧸ U i)]
  (A : ∀ i, SmoothDiscreteTopRep.{u, v, max v w} R (U i))
  (hA : ∀ i (a : (A i).obj.V), a + a = 0)
  [∀ i, LinearOrder (G ⧸ U i)] [LinearOrder I]

/-- **The contraction of a tensor product of tensor-induced resolutions.** For coefficients killed
by `2`, the tensor product over `I` of the tensor-induced total resolutions of the `A i` is
contracted onto the tensor product of the tensor-induced coefficients. Each factor carries the
data of `TauCeti.smoothTensorInducedGradedResolutionContraction` for the chosen order on its
cosets, and the factors are combined by `TauCeti.smoothPiTensorProductContraction` for the chosen
order on `I`. -/
noncomputable abbrev smoothTensorInducedPiResolutionContraction :=
  smoothPiTensorProductContraction.{u, v, max u w, x}
    (fun i ↦ (ofSmoothDiscrete R G).obj
      ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))
    (fun i ↦ (ofSmoothDiscrete R G).map
      (smoothTensorInducedGradedResolutionDifferential (U i) (hU i) (s i) (A i)))
    (fun i ↦ smoothTensorInducedGradedResolution_add_self_eq_zero (U i) (hU i) (s i) (A i) (hA i))
    (fun i ↦ LinearMap.ext fun z ↦ congrArg (fun f ↦ f.hom z)
      (smoothTensorInducedGradedResolutionDifferential_sq (U i) (hU i) (s i) (A i) (hA i)))
    (fun i ↦ DiscreteRep.tensorInduced (U i) (hU i) (s i) ((ofSmoothDiscrete R (U i)).obj (A i)))
    (fun i ↦ smoothTensorInducedGradedResolutionPiece (U i) (hU i) (s i) (A i))
    (fun i ↦ smoothTensorInducedGradedResolutionPiece_ρ_mem (U i) (hU i) (s i) (A i))
    (fun i ↦ isHomogeneous_smoothTensorInducedGradedResolutionDifferential (U i) (hU i) (s i)
      (A i))
    (fun i ↦ (ofSmoothDiscrete R G).map
      (smoothTensorInducedGradedResolutionAugmentationApp (U i) (hU i) (s i) (A i)))
    (fun i ↦ smoothTensorInducedGradedResolutionAugmentationApp_mem (U i) (hU i) (s i) (A i))
    (fun i ↦ smoothTensorInducedGradedResolutionProjection (U i) (A i))
    (fun i ↦ smoothTensorInducedGradedResolutionHomotopy (U i) (A i))
    (fun i ↦ isHomogeneous_smoothTensorInducedGradedResolutionHomotopy (U i) (A i))
    (fun i ↦ smoothTensorInducedGradedResolutionProjection_augmentationApp (U i) (hU i) (s i)
      (A i))
    (fun i _ hp _ hv ↦ smoothTensorInducedGradedResolutionProjection_eq_zero_of_pos (U i) (hU i)
      (s i) (A i) hp hv)
    (fun i _ hp ↦ smoothTensorInducedGradedResolutionPiece_eq_bot_of_neg (U i) (hU i) (s i) (A i)
      hp)
    (fun i v ↦ by
      have h := slotSum_smoothTensorInducedGradedResolutionHomotopy_add (U i) (A i) (hA i) v
      rw [← smoothTensorInducedGradedResolutionDifferential_apply (U i) (hU i) (s i) (A i)
          (smoothTensorInducedGradedResolutionHomotopy (U i) (A i) v),
        ← smoothTensorInducedGradedResolutionDifferential_apply (U i) (hU i) (s i) (A i) v,
        ← smoothTensorInducedGradedResolutionAugmentationApp_hom_apply (U i) (hU i) (s i) (A i)]
        at h
      -- `ofSmoothDiscrete` keeps the underlying linear maps of the smooth morphisms.
      exact h)

/-- The augmentation of the contraction of the tensor product of tensor-induced resolutions
applies the tensor-induced augmentation in every factor. -/
theorem smoothTensorInducedPiResolutionContraction_ι_apply
    (z : ⨂[R] i, (DiscreteRep.tensorInduced (U i) (hU i) (s i)
      ((ofSmoothDiscrete R (U i)).obj (A i))).V) :
    ((smoothTensorInducedPiResolutionContraction U hU s A hA).ι.hom z).val =
      PiTensorProduct.map (fun i ↦ ((ofSmoothDiscrete R G).map
        (smoothTensorInducedGradedResolutionAugmentationApp (U i) (hU i) (s i) (A i))).toLinearMap)
        z :=
  smoothPiTensorProductContraction_ι_apply ..

end Family

end TauCeti

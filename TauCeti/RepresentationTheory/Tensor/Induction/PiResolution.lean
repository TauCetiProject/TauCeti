/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.Resolution
public import TauCeti.RepresentationTheory.Tensor.Pi.Prepend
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

Over `Fin (k + 1)`, the class of the tensor of the diagonal tensor `z ⊗ ⋯ ⊗ z` of a cocycle `z` of
the first factor with a cocycle `y` of the remaining factors is the cup product of the norm class
of `z` (`TauCeti.smoothTensorInducedDiagonalClass`) with the class of `y`
(`TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_consPairing`). Repeated,
this writes the class of a tensor of diagonal tensors as an iterated cup product of norms; the first
step of that iteration is
`TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const`.

## Main definitions

* `TauCeti.smoothTensorInducedPiResolutionContraction`: the contraction of the tensor product of
  the tensor-induced total resolutions.

## Main results

* `TauCeti.smoothTensorInducedPiResolutionContraction_ι_apply`: its augmentation applies the
  tensor-induced augmentation in every factor.
* `TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_consPairing`: the class
  of the diagonal tensor of the first factor, tensored with a cocycle of the remaining factors, is
  the cup product of its norm class with the class of that cocycle.
* `TauCeti.tprod_tprod_const_mem_totalDegreePiece`, `TauCeti.piTensorProduct_ρ_tprod_tprod_const`
  and `TauCeti.smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero`: a tensor of diagonal
  tensors of invariant homogeneous cocycles is an invariant homogeneous cocycle.
* `TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const`: the
  class of a tensor of diagonal tensors over `Fin (k + 1)` is the cup product of the norm class of
  its first factor with the class of the tensor of the remaining diagonal tensors.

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
      rw [ofSmoothDiscrete_map_toLinearMap, ofSmoothDiscrete_map_toLinearMap]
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

section Diagonal

variable {I : Type x} [Fintype I]
  (U : I → Subgroup G) (hU : ∀ i, IsOpen (U i : Set G)) (s : ∀ i, (U i).LeftTransversal)
  [∀ i, (U i).FiniteIndex] [∀ i, CompactSpace (U i)] [∀ i, Fintype (G ⧸ U i)]
  (A : ∀ i, SmoothDiscreteTopRep.{u, v, max v w} R (U i))
  {n : I → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}

/-- The tensor over `I` of the diagonal tensors `z i ⊗ ⋯ ⊗ z i` of homogeneous elements of degrees
`n i` has total degree `∑ i, [G : U i] n i`. -/
theorem tprod_tprod_const_mem_totalDegreePiece
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i)) :
    (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i :
      ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦ (ofSmoothDiscrete R G).obj
        ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))).obj.V) ∈
      PiTensorProduct.totalDegreePiece I
        (fun i ↦ smoothTensorInducedGradedResolutionPiece (U i) (hU i) (s i) (A i))
        ((∑ i, Fintype.card (G ⧸ U i) * n i : ℕ) : ℤ) := by
  rw [Nat.cast_sum]
  exact PiTensorProduct.tprod_mem_totalDegreePiece fun i ↦
    tprod_const_mem_smoothTensorInducedGradedResolutionPiece (U i) (hU i) (s i) (A i) (hz i)

omit [Fintype I] [∀ i, Fintype (G ⧸ U i)] in
/-- The tensor over `I` of the diagonal tensors of `U i`-invariant elements is `G`-invariant. -/
theorem piTensorProduct_ρ_tprod_tprod_const [Finite I]
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i) (g : G) :
    ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦ (ofSmoothDiscrete R G).obj
        ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))).obj.ρ g
      (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i :
        ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦
          (ofSmoothDiscrete R G).obj
            ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))).obj.V) =
      (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i :
        ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦
          (ofSmoothDiscrete R G).obj
            ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj
              (A i)))).obj.V) := by
  refine (toSmoothDiscrete_obj_obj_ρ_apply _ g _).trans ?_
  refine (DiscreteRep.piTensorProduct_ρ_apply_tprod _ g _).trans ?_
  exact congrArg _ (funext fun i ↦ (ofSmoothDiscrete_obj_ρ_apply R G _ g _).trans
    (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const (U i) (hU i) (s i) (A i)
      (hinv i) g))

/-- The tensor over `I` of the diagonal tensors of cocycles is killed by the slot differential. -/
theorem smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    (smoothPiTensorProductDifferential.{u, v, max u w, x} (fun i ↦ (ofSmoothDiscrete R G).obj
        ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))
      fun i ↦ (ofSmoothDiscrete R G).map
        (smoothTensorInducedGradedResolutionDifferential (U i) (hU i) (s i) (A i))).hom.hom
      (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i :
        ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦
          (ofSmoothDiscrete R G).obj
            ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj (A i)))).obj.V) =
      0 := by
  classical
  refine (smoothPiTensorProductDifferential_apply _ _ _).trans
    (PiTensorProduct.slotSum_tprod_eq_zero _ _ fun i ↦ ?_)
  exact (ofSmoothDiscrete_map_toLinearMap_apply R G _ _).trans
    (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero (U i) (hU i) (s i) (A i)
      (hdz i))

end Diagonal

section Prepend

variable {k : ℕ} (U : Fin (k + 1) → Subgroup G) (hU : ∀ i, IsOpen (U i : Set G))
  (s : ∀ i, (U i).LeftTransversal) [∀ i, (U i).FiniteIndex] [∀ i, CompactSpace (U i)]
  [∀ i, Fintype (G ⧸ U i)] (A : ∀ i, SmoothDiscreteTopRep.{u, v, max v w} R (U i))
  (hA : ∀ i (a : (A i).obj.V), a + a = 0) [∀ i, LinearOrder (G ⧸ U i)]

/-- The tensor-induced resolution of the `i`-th factor, as a discrete representation of `G`. It is
`(ofSmoothDiscrete R G).obj ((smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)).obj
(A i))`, written with the projections applied as functions so that the notation can be checked. -/
local notation "𝓡[" i "]" => Functor.obj (ofSmoothDiscrete R G)
  (Functor.obj (smoothTensorInducedGradedResolutionFunctor (U i) (hU i) (s i)) (A i))

/-- **The first factor of a tensor of norm cocycles.** In the tensor product over `Fin (k + 1)` of
tensor-induced resolutions, the class of the tensor of the diagonal tensor `z ⊗ ⋯ ⊗ z` of a
cocycle `z` of the first factor with a cocycle `y` of the remaining factors is the cup product of
the norm class `TauCeti.smoothTensorInducedDiagonalClass` of `z` with the class of `y`. -/
theorem gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_consPairing {n q : ℕ}
    {z : (A 0).obj.gradedResolutionModule} (hz : z ∈ (A 0).obj.gradedResolutionPiece n)
    (hinv : ∀ u, (A 0).obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : (A 0).obj.gradedResolutionDifferential z = 0)
    {y : ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ 𝓡[j.succ])).obj.V}
    (hy : y ∈ PiTensorProduct.totalDegreePiece (Fin k)
      (fun j ↦ smoothTensorInducedGradedResolutionPiece (U j.succ) (hU j.succ) (s j.succ)
        (A j.succ)) q)
    (hyinv : ∀ g, ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ 𝓡[j.succ])).obj.ρ g y = y)
    (hdy : (smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun j : Fin k ↦ 𝓡[j.succ])
      fun j : Fin k ↦ (ofSmoothDiscrete R G).map
        (smoothTensorInducedGradedResolutionDifferential (U j.succ) (hU j.succ) (s j.succ)
          (A j.succ))).hom.hom y = 0) :
    (smoothTensorInducedPiResolutionContraction U hU s A hA).gradedCohomologyClass
        ((smoothPiTensorProductConsPairing.{u, v, w} fun i ↦ 𝓡[i]).bil
          (PiTensorProduct.tprod R fun _ : G ⧸ U 0 ↦ z) y)
        (by
          exact smoothPiTensorProductConsPairing_bil_mem_totalDegreePiece _
            (tprod_const_mem_smoothTensorInducedGradedResolutionPiece _ _ _ _ hz) hy)
        (fun g ↦ ((smoothPiTensorProductConsPairing.{u, v, w} fun i ↦ 𝓡[i]).equivariant g _
          y).symm.trans <|
            congrArg₂ (fun a b ↦ (smoothPiTensorProductConsPairing.{u, v, w} fun i ↦ 𝓡[i]).bil a b)
              (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const (U 0) (hU 0) (s 0)
                (A 0) hinv g)
              (hyinv g))
        (by
          exact smoothPiTensorProductDifferential_consPairing_eq_zero _ _
            ((ofSmoothDiscrete_map_toLinearMap_apply R G _ _).trans
              (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero (U 0) (hU 0)
                (s 0) (A 0) hdz))
            hdy) =
      (smoothPiTensorProductConsPairing.{u, v, w}
        (fun i ↦ DiscreteRep.tensorInduced (U i) (hU i) (s i)
          ((ofSmoothDiscrete R (U i)).obj (A i)))).cup _ q
        (smoothTensorInducedDiagonalClass (U 0) (hU 0) (s 0) (A 0) (hA 0) z hz hinv hdz)
        ((smoothTensorInducedPiResolutionContraction (fun j : Fin k ↦ U j.succ)
          (fun j ↦ hU j.succ) (fun j ↦ s j.succ) (fun j ↦ A j.succ)
          (fun j ↦ hA j.succ)).gradedCohomologyClass y hy hyinv hdy) := by
  -- A compact open subgroup makes `G` locally compact.
  have : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (U 0)))
      ).locallyCompactSpace_of_mem_nhds_of_group ((hU 0).mem_nhds (U 0).one_mem)
  rw [smoothTensorInducedDiagonalClass_eq]
  -- The first factor is contracted by the contraction of the tensor-induced resolution, whose
  -- augmentation is the tensor-induced augmentation.
  refine gradedCohomologyClass_smoothPiTensorProductConsPairing.{u, v, w} (hc := ?_) ..
  exact fun v ↦ (smoothTensorInducedGradedResolutionContraction_ι_apply (U 0) (hU 0) (s 0) (A 0)
    (hA 0) v).trans
      (smoothTensorInducedGradedResolutionAugmentationApp_hom_apply (U 0) (hU 0) (s 0) (A 0) v).symm

/-- **Splitting off the first factor of a tensor of norm cocycles.** In the tensor product over
`Fin (k + 1)` of tensor-induced resolutions, the class of the tensor `⨂ i, (z i ⊗ ⋯ ⊗ z i)` of the
diagonal tensors of cocycles `z i` is the cup product, for the prepending pairing, of the norm
class `TauCeti.smoothTensorInducedDiagonalClass` of `z 0` with the class of the tensor of the
remaining diagonal tensors, transported to the total degree. -/
theorem gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const
    {n : Fin (k + 1) → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i))
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i)
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    (smoothTensorInducedPiResolutionContraction U hU s A hA).gradedCohomologyClass
        (PiTensorProduct.tprod R fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i :
          ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun i ↦ 𝓡[i])).obj.V)
        (tprod_tprod_const_mem_totalDegreePiece.{u, v, w, 0} U hU s A hz)
        (piTensorProduct_ρ_tprod_tprod_const.{u, v, w, 0} U hU s A hinv)
        (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero.{u, v, w, 0} U hU s A hdz) =
      (ContinuousCohomology.degreeCast _
        (Fin.sum_univ_succ fun i ↦ Fintype.card (G ⧸ U i) * n i).symm).hom
        ((smoothPiTensorProductConsPairing.{u, v, w}
          (fun i ↦ DiscreteRep.tensorInduced (U i) (hU i) (s i)
            ((ofSmoothDiscrete R (U i)).obj (A i)))).cup _ _
          (smoothTensorInducedDiagonalClass (U 0) (hU 0) (s 0) (A 0) (hA 0) (z 0) (hz 0) (hinv 0)
            (hdz 0))
          ((smoothTensorInducedPiResolutionContraction (fun j : Fin k ↦ U j.succ)
            (fun j ↦ hU j.succ) (fun j ↦ s j.succ) (fun j ↦ A j.succ)
            (fun j ↦ hA j.succ)).gradedCohomologyClass
            (PiTensorProduct.tprod R fun j : Fin k ↦ PiTensorProduct.tprod R
              fun _ : G ⧸ U j.succ ↦ z j.succ :
              ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun j : Fin k ↦
                𝓡[j.succ])).obj.V)
            (tprod_tprod_const_mem_totalDegreePiece.{u, v, w, 0} (fun j : Fin k ↦ U j.succ)
              (fun j ↦ hU j.succ)
              (fun j ↦ s j.succ) (fun j ↦ A j.succ) fun j ↦ hz j.succ)
            (piTensorProduct_ρ_tprod_tprod_const.{u, v, w, 0} (fun j : Fin k ↦ U j.succ)
              (fun j ↦ hU j.succ)
              (fun j ↦ s j.succ) (fun j ↦ A j.succ) fun j ↦ hinv j.succ)
            (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero.{u, v, w, 0}
              (fun j : Fin k ↦ U j.succ)
              (fun j ↦ hU j.succ) (fun j ↦ s j.succ) (fun j ↦ A j.succ) fun j ↦ hdz j.succ))) := by
  -- The tensor over `Fin (k + 1)` is the first diagonal tensor prepended to the remaining ones.
  have hy := (smoothPiTensorProductConsPairing_bil_apply (fun i ↦ 𝓡[i])
      (PiTensorProduct.tprod R fun _ : G ⧸ U 0 ↦ z 0)
      (PiTensorProduct.tprod R fun j : Fin k ↦ PiTensorProduct.tprod R
        fun _ : G ⧸ U j.succ ↦ z j.succ)).trans
    ((PiTensorProduct.finConsEquiv_tmul _ _ _ _).trans (congrArg _ (Fin.cons_self_tail
      (α := fun i ↦ (𝓡[i]).V) fun i ↦ PiTensorProduct.tprod R fun _ : G ⧸ U i ↦ z i)))
  have hmem := smoothPiTensorProductConsPairing_bil_mem_totalDegreePiece (fun i ↦ 𝓡[i])
    (ℳ := fun i ↦ smoothTensorInducedGradedResolutionPiece (U i) (hU i) (s i) (A i))
    (tprod_const_mem_smoothTensorInducedGradedResolutionPiece (U 0) (hU 0) (s 0) (A 0) (hz 0))
    (tprod_tprod_const_mem_totalDegreePiece.{u, v, w, 0} (fun j : Fin k ↦ U j.succ)
      (fun j ↦ hU j.succ)
      (fun j ↦ s j.succ) (fun j ↦ A j.succ) fun j ↦ hz j.succ)
  refine ((smoothTensorInducedPiResolutionContraction U hU s A hA).gradedCohomologyClass_degreeCast
    (Fin.sum_univ_succ fun i ↦ Fintype.card (G ⧸ U i) * n i).symm hy.symm hmem _
    (fun g ↦ (congrArg _ hy).trans
      ((piTensorProduct_ρ_tprod_tprod_const.{u, v, w, 0} U hU s A hinv g).trans
      hy.symm)) _
    ((congrArg _ hy).trans
      (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero.{u, v, w, 0} U hU s A
      hdz)) _).trans ?_
  exact congrArg _ (gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_consPairing U
    hU s A hA (hz 0) (hinv 0) (hdz 0) _ _ _)

end Prepend

end TauCeti

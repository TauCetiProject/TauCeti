/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.GradedAlgebra
public import TauCeti.RepresentationTheory.Tensor.Induction.PiResolution
public import TauCeti.RepresentationTheory.Tensor.Pi.TrivialF2

/-!
# Products of norm classes with trivial `𝔽₂` coefficients

Let `(W i)_{i : Fin k}` be compact open subgroups of finite index in a topological group `H`, and
let `A i` be smooth discrete `W i`-representations killed by `2`. A family of equivariant maps
`f i : Ind⊗_{W i}^H A i → 𝔽₂` multiplies to a map `⨂ i, Ind⊗_{W i}^H A i → 𝔽₂`,
`⊗ i, y i ↦ ∏ i, f i (y i)` (`TauCeti.smoothPiTensorProductTrivialF2Mul`). Pushed forward along
this product, the class of the tensor `⨂ i, (z i ⊗ ⋯ ⊗ z i)` of the diagonal tensors of cocycles
`z i` in the tensor product of the tensor-induced resolutions is the product, in the total
cohomology algebra `TauCeti.gradedCohomF2 H`, of the pushed-forward norm classes
`TauCeti.smoothTensorInducedDiagonalClass` of the `z i`
(`TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`).

The proof is an induction on `k`: the class of a tensor over `Fin (k + 1)` splits off its first
factor as a cup product
(`TauCeti.gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const`), and
the product map, constructed in `TauCeti.RepresentationTheory.Tensor.Pi.TrivialF2`, turns the
prepending pairing into the multiplication of `𝔽₂`
(`TauCeti.smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing`).

In the double-coset formula for Evens' norm, this turns the class of a tensor of diagonal tensors
over the Mackey subgroups, pushed forward along a product of `𝔽₂`-valued maps, into a product of
the pushed-forward diagonal (norm) classes of the factors. Identifying this product map with the
Mackey comparison followed by the `𝔽₂` identification, and the factors with Evens' norms, is not
done here.

## Main results

* `TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`: the pushed-forward
  class of a tensor of diagonal tensors is the product of the pushed-forward norm classes.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*, Trans. Amer.
  Math. Soc. **108** (1963), §6, Proposition 2.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- the tensor products of discrete representations are formed with.
attribute [local instance 1100] DiscreteRep.module

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The case of no factors: the class of the empty tensor is the unit. -/
private theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass_zero
    (W : Fin 0 → Subgroup H) (hW : ∀ i, IsOpen (W i : Set H))
    (t : ∀ i, (W i).LeftTransversal) [∀ i, (W i).FiniteIndex] [∀ i, CompactSpace (W i)]
    [∀ i, Fintype (H ⧸ W i)] (A : ∀ i, SmoothDiscreteTopRep.{0, u, u} ℤ (W i))
    (hA : ∀ i (a : (A i).obj.V), a + a = 0) [∀ i, LinearOrder (H ⧸ W i)]
    (f : ∀ i, (toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced (W i) (hW i) (t i)
      ((ofSmoothDiscrete ℤ (W i)).obj (A i))) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)
    {n : Fin 0 → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i))
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i)
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map
        (smoothPiTensorProductTrivialF2Mul f).hom
        ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass _
          (tprod_tprod_const_mem_totalDegreePiece W hW t A hz)
          (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv)
          (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz))) =
      ∏ i, DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map (f i).hom
        (smoothTensorInducedDiagonalClass (W i) (hW i) (t i) (A i) (hA i) (z i) (hz i) (hinv i)
          (hdz i))) := by
  rw [Fin.prod_univ_zero]
  -- Over no factors the class has degree `0`; it is the degree-zero class of the empty tensor,
  -- whose product is `1`.
  have hdeg : (0 : ℕ) = ∑ i : Fin 0, Fintype.card (H ⧸ W i) * n i := (Fin.sum_univ_zero _).symm
  have hy := tprod_tprod_const_mem_totalDegreePiece W hW t A hz
  rw [← hdeg] at hy
  refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map
      (smoothPiTensorProductTrivialF2Mul f).hom c))
    ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass_degreeCast
      hdeg rfl hy _ (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv) _
      (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz) _)).trans ?_
  rw [ContinuousCohomology.degreeCast_naturality_apply
      (fun n ↦ (continuousCohomologyFunctor _ _ n).map (smoothPiTensorProductTrivialF2Mul f).hom),
    cohomF2.of_degreeCast]
  refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) 0 ((continuousCohomologyFunctor _ _ 0).map
      (smoothPiTensorProductTrivialF2Mul f).hom c))
    (TopRep.ResolutionContraction.gradedCohomologyClass_eq_degreeZeroClass
      (smoothTensorInducedPiResolutionContraction W hW t A hA) _ hy _ _)).trans ?_
  rw [continuousCohomologyFunctor_map]
  refine (congrArg (DirectSum.of (cohomF2 H) 0) (ContinuousCohomology.map_degreeZeroClass
    (ContinuousMonoidHom.id H) _ _ _)).trans ?_
  rw [← DirectSum.of_zero_one, ← cohomF2.one_eq_one, cohomF2.one_def]
  refine congrArg _ ((ContinuousCohomology.degreeZeroClass_inj _ _).2
    ((trivialF2Equiv H).injective ?_))
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply f _).trans ?_
  rw [AddEquiv.apply_symm_apply]
  refine (congrArg _ (smoothPiTensorProductContraction_proj_apply ..)).trans ?_
  -- The retraction acts factorwise on the carrier of the tensor product, which `rw` does not
  -- identify with the carrier of the invariant cochain it is applied to.
  erw [TopRep.gradedCochainComplexInvariant_val, PiTensorProduct.map_tprod]
  exact (piTensorProductTrivialF2Mul_tprod f _).trans (Fin.prod_univ_zero _)

/-- **The pushed-forward class of a tensor of diagonal tensors is a product of norm classes.** Let
`z i` be cocycles of degrees `n i` of the total resolutions of coefficients `A i` killed by `2`,
fixed by `W i`, and let `f i` push the tensor-induced coefficients `Ind⊗_{W i}^H A i` forward to
`𝔽₂`. In the total cohomology algebra `TauCeti.gradedCohomF2 H`, the class of the tensor
`⨂ i, (z i ⊗ ⋯ ⊗ z i)` in the tensor product of the tensor-induced resolutions, pushed forward along
the product `TauCeti.smoothPiTensorProductTrivialF2Mul f`, is the product of the norm classes
`TauCeti.smoothTensorInducedDiagonalClass` of the `z i` pushed forward along the `f i`. -/
theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass {k : ℕ}
    (W : Fin k → Subgroup H) (hW : ∀ i, IsOpen (W i : Set H))
    (t : ∀ i, (W i).LeftTransversal) [∀ i, (W i).FiniteIndex] [∀ i, CompactSpace (W i)]
    [∀ i, Fintype (H ⧸ W i)] (A : ∀ i, SmoothDiscreteTopRep.{0, u, u} ℤ (W i))
    (hA : ∀ i (a : (A i).obj.V), a + a = 0) [∀ i, LinearOrder (H ⧸ W i)]
    (f : ∀ i, (toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced (W i) (hW i) (t i)
      ((ofSmoothDiscrete ℤ (W i)).obj (A i))) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)
    {n : Fin k → ℕ} {z : ∀ i, (A i).obj.gradedResolutionModule}
    (hz : ∀ i, z i ∈ (A i).obj.gradedResolutionPiece (n i))
    (hinv : ∀ i u, (A i).obj.gradedResolutionTopRep.ρ u (z i) = z i)
    (hdz : ∀ i, (A i).obj.gradedResolutionDifferential (z i) = 0) :
    DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map
        (smoothPiTensorProductTrivialF2Mul f).hom
        ((smoothTensorInducedPiResolutionContraction W hW t A hA).gradedCohomologyClass _
          (tprod_tprod_const_mem_totalDegreePiece W hW t A hz)
          (piTensorProduct_ρ_tprod_tprod_const W hW t A hinv)
          (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero W hW t A hdz))) =
      ∏ i, DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map (f i).hom
        (smoothTensorInducedDiagonalClass (W i) (hW i) (t i) (A i) (hA i) (z i) (hz i) (hinv i)
          (hdz i))) := by
  induction k with
  | zero =>
    exact of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass_zero W hW t A hA f
      hz hinv hdz
  | succ k ih =>
    -- Split off the first factor as a cup product, which the product map turns into the cup
    -- product of `𝔽₂`.
    refine (congrArg (fun c ↦ DirectSum.of (cohomF2 H) _ ((continuousCohomologyFunctor _ _ _).map
        (smoothPiTensorProductTrivialF2Mul f).hom c))
      (gradedCohomologyClass_smoothTensorInducedPiResolutionContraction_tprod_tprod_const W hW t
        A hA hz hinv hdz)).trans ?_
    rw [ContinuousCohomology.degreeCast_naturality_apply
        (fun n ↦ (continuousCohomologyFunctor _ _ n).map (smoothPiTensorProductTrivialF2Mul f).hom),
      cohomF2.of_degreeCast,
      TopPairing.cup_coeffMap _ (trivialF2TopPairing H) (f 0).hom
        (smoothPiTensorProductTrivialF2Mul fun j : Fin k ↦ f j.succ).hom
        (smoothPiTensorProductTrivialF2Mul f).hom
        (smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing f), ← cohomF2.of_mul_of,
      Fin.prod_univ_succ]
    exact congrArg _ (ih (fun j : Fin k ↦ W j.succ) (fun j ↦ hW j.succ) (fun j ↦ t j.succ)
      (fun j ↦ A j.succ) (fun j ↦ hA j.succ) (fun j ↦ f j.succ) (fun j ↦ hz j.succ)
      (fun j ↦ hinv j.succ) (fun j ↦ hdz j.succ))

end TauCeti

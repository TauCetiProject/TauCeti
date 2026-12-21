/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Discrete
public import TauCeti.RepresentationTheory.Tensor.Induction.Resolution
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast

/-!
# Naturality of the tensor norm of a cocycle in the group

Let `φ : H → G` be a continuous homomorphism, let `U ≤ G` and `V ≤ H` be compact open subgroups of
finite index such that `φ` restricts to `ψ : V → U`, and suppose that `φ` induces a bijection
`e : H ⧸ V ≃ G ⧸ U` of coset spaces. A compatible pair `(ψ, Φ)`, with `Φ` a `ψ`-equivariant map
from a discrete `U`-module `A` to a discrete `V`-module `B`, induces a morphism
`TauCeti.smoothTensorInducedPairHom` from the restriction along `φ` of the tensor induction of
`A` (along the image `s.map φ e he` of a transversal `s` of `V`) to the tensor induction of `B`:
relabel the tensor factors along `e` and apply `Φ` to each.

Applied to the total coinduced resolutions, with `Φ` the pullback of resolutions along a morphism
`F : Res_ψ X ⟶ Y` of coefficients of characteristic two, this comparison is a morphism of
complexes over the comparison of the tensor-induced coefficients, and it carries the diagonal
tensor `z ⊗ ⋯ ⊗ z` of a cocycle to the diagonal tensor of its pullback. Hence the norm of a cocycle
(`TauCeti.smoothTensorInducedDiagonalClass`) is natural in the group
(`TauCeti.map_smoothTensorInducedDiagonalClass`):
```
φ^* (N(z)) = N(ψ^* z)      in H^{l n}(H, Ind⊗_V^H Y),   l = [G : U] = [H : V].
```
Pushing forward along a multiplication of the tensor factors, this is the naturality of Evens'
norm in the group, both for the trivial coefficients `𝔽₂` and for a discrete commutative ring of
characteristic two.

## Main definitions

* `TauCeti.smoothTensorInducedPairHom`: tensor induction compared along a compatible pair.
* `TauCeti.ofSmoothDiscretePair`: a morphism `Res_ψ X ⟶ Y` of smooth discrete representations,
  read as a `ψ`-equivariant map of the underlying discrete modules.

## Main results

* `TauCeti.smoothTensorInducedPairHom_hom_apply`: the comparison relabels the factors along `e`
  and applies `Φ` to each.
* `TauCeti.res_tensorInduced_hom_ext`: morphisms out of a restricted tensor-induced representation
  are determined by their values on pure tensors.
* `TauCeti.map_smoothTensorInducedDiagonalClass`: the norm of a cocycle is natural in the group.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), Sections 2–5 and §6, Proposition 3.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace TauCeti

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {U : Subgroup G} {V : Subgroup H} (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set H))
  (φ : H →ₜ* G) {ψ : V →ₜ* U} (hψ : ∀ v, (ψ v : G) = φ v)
  {e : H ⧸ V ≃ G ⧸ U} (he : ∀ h : H, e h = (φ h : G ⧸ U)) (s : V.LeftTransversal)

section Comparison

variable [U.FiniteIndex] [V.FiniteIndex]
  {A : DiscreteRep.{u, v, w} R U} {B : DiscreteRep.{u, v, w} R V}
  (Φ : Representation.IntertwiningMap (A.ρ.comp (ψ : V →* U)) B.ρ)

/-- **Tensor induction compared along a compatible pair.** For a `ψ`-equivariant map `Φ` from a
discrete `U`-module `A` to a discrete `V`-module `B`, the morphism of topological
`H`-representations from the restriction along `φ` of the tensor induction of `A`, along the image
transversal `s.map φ e he`, to the tensor induction of `B` along `s`: relabel the tensor factors
along `e` (`TauCeti.DiscreteRep.tensorInducedMapIso`) and apply `Φ` to each of them. -/
noncomputable def smoothTensorInducedPairHom :
    TopRep.res (φ : H →* G) ((toSmoothDiscrete R G).obj
        (DiscreteRep.tensorInduced U hU (s.map (φ : H →* G) e he) A)).obj ⟶
      ((toSmoothDiscrete R H).obj (DiscreteRep.tensorInduced V hV s B)).obj :=
  ((toSmoothDiscrete R H).map
    ((DiscreteRep.tensorInducedMapIso hV hU φ.continuous hψ he s A).inv ≫
      (DiscreteRep.tensorInductionFunctor V hV s).map Φ)).hom

/-- The comparison along a compatible pair relabels the tensor factors along `e` and applies `Φ`
to each one. -/
theorem smoothTensorInducedPairHom_hom_apply (x : ⨂[R] _ : G ⧸ U, A.V) :
    (smoothTensorInducedPairHom hU hV φ hψ he s Φ).hom x =
      PiTensorProduct.map (fun _ ↦ Φ.toLinearMap)
        (PiTensorProduct.reindex R (fun _ ↦ A.V) e.symm x) := by
  have h : ((DiscreteRep.tensorInducedMapIso hV hU φ.continuous hψ he s A).inv ≫
      (DiscreteRep.tensorInductionFunctor V hV s).map Φ).toLinearMap =
        PiTensorProduct.map (fun _ ↦ Φ.toLinearMap) ∘ₗ
          (PiTensorProduct.reindex R (fun _ ↦ A.V) e.symm).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
    -- The carriers of the composite are the tensor powers only after unfolding
    -- `DiscreteRep.tensorInduced`, which `rw` and `simp` do not do, so the pure-tensor rules of
    -- the two factors, and of the right-hand side, are composed as terms.
    have hinv := DiscreteRep.tensorInducedMapIso_inv_apply_tprod hV hU φ.continuous hψ he s A m
    exact ((congrArg _ hinv).trans (Φ.tensorInduced_apply_tprod s _)).trans
      ((congrArg _ (PiTensorProduct.reindex_tprod e.symm m)).trans
        (PiTensorProduct.map_tprod _ _)).symm
  -- `toSmoothDiscrete` keeps the underlying map.
  change ((DiscreteRep.tensorInducedMapIso hV hU φ.continuous hψ he s A).inv ≫
    (DiscreteRep.tensorInductionFunctor V hV s).map Φ).toLinearMap x = _
  exact LinearMap.congr_fun h x

/-- On a pure tensor, the comparison along a compatible pair relabels the factors along `e` and
applies `Φ` to each one. -/
@[simp]
theorem smoothTensorInducedPairHom_hom_apply_tprod (m : G ⧸ U → A.V) :
    (smoothTensorInducedPairHom hU hV φ hψ he s Φ).hom (PiTensorProduct.tprod R m) =
      PiTensorProduct.tprod R fun j ↦ Φ (m (e j)) :=
  (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s Φ _).trans <|
    (congrArg _ (PiTensorProduct.reindex_tprod _ m)).trans (PiTensorProduct.map_tprod _ _)

omit [IsTopologicalGroup H] in
/-- Two morphisms out of the restriction along `φ` of a tensor-induced representation are equal
once they agree on pure tensors. -/
theorem res_tensorInduced_hom_ext {t : U.LeftTransversal} {Y : TopRep.{max u v w} R H}
    {f g : TopRep.res (φ : H →* G)
      ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU t A)).obj ⟶ Y}
    (h : ∀ m : G ⧸ U → A.V,
      f.hom (PiTensorProduct.tprod R m) = g.hom (PiTensorProduct.tprod R m)) :
    f = g := by
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x ↦ ?_))
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    -- The carrier of `r • x` is the tensor power only after unfolding
    -- `DiscreteRep.tensorInduced`, so `rw` cannot use `map_smul` and linearity is applied as terms.
    exact ((map_smul f.hom r _).trans (congrArg (r • ·) (h m))).trans (map_smul g.hom r _).symm
  | add x y hx hy =>
    -- Likewise for additivity.
    exact ((map_add f.hom x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add g.hom x y).symm

end Comparison

section Pair

variable {X : SmoothDiscreteTopRep.{u, v, w} R U} {Y : SmoothDiscreteTopRep.{u, v, w} R V}

/-- A morphism `F : Res_ψ X ⟶ Y` of smooth discrete representations along `ψ`, read as the
`ψ`-equivariant map of the underlying discrete modules, the form in which tensor induction
consumes it (`TauCeti.smoothTensorInducedPairHom`). Its underlying map is that of `F`
(`TauCeti.ofSmoothDiscretePair_apply`). -/
noncomputable def ofSmoothDiscretePair (F : TopRep.res (ψ : V →* U) X.obj ⟶ Y.obj) :
    Representation.IntertwiningMap
      (((ofSmoothDiscrete R U).obj X).ρ.comp (ψ : V →* U)) ((ofSmoothDiscrete R V).obj Y).ρ :=
  F.hom.toIntertwiningMap

omit [DiscreteTopology R] in
/-- `TauCeti.ofSmoothDiscretePair F` acts on underlying modules as `F`. -/
@[simp]
theorem ofSmoothDiscretePair_apply (F : TopRep.res (ψ : V →* U) X.obj ⟶ Y.obj) (x : X.obj.V) :
    ofSmoothDiscretePair F x = F.hom x :=
  (rfl)

end Pair

section Resolution

open scoped TopRep.GradedResolution

variable [CompactSpace U] [CompactSpace V]
  {X : SmoothDiscreteTopRep.{u, v, max v w} R U} {Y : SmoothDiscreteTopRep.{u, v, max v w} R V}
  (F : TopRep.res (ψ : V →* U) X.obj ⟶ Y.obj)

/-- Pulling back along `ψ` and `F`, as a `ψ`-equivariant map of the total resolutions. -/
private noncomputable def resolutionPair :
    Representation.IntertwiningMap
      (((ofSmoothDiscrete R U).obj (smoothGradedResolutionFunctor.obj X)).ρ.comp
        (ψ : V →* U))
      ((ofSmoothDiscrete R V).obj (smoothGradedResolutionFunctor.obj Y)).ρ where
  toLinearMap := TopRep.gradedResolutionMap ψ F
  isIntertwining' v := by
    ext x
    exact TopRep.gradedResolutionMap_equivariant ψ F v x

variable [U.FiniteIndex] [V.FiniteIndex]

/-- The comparison of the tensor-induced total resolutions carries the diagonal tensor of `z` to
the diagonal tensor of its pullback. -/
private theorem resolutionComparison_tprod (z : X.obj.gradedResolutionModule) :
    (smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F)).hom
        (PiTensorProduct.tprod R fun _ ↦ z) =
      PiTensorProduct.tprod R fun _ ↦ TopRep.gradedResolutionMap ψ F z :=
  smoothTensorInducedPairHom_hom_apply_tprod hU hV φ hψ he s _ _

variable [Fintype (G ⧸ U)] [Fintype (H ⧸ V)]

/-- The comparison of the tensor-induced total resolutions preserves the total degree. -/
private theorem isHomogeneous_resolutionComparison :
    LinearMap.IsHomogeneous
      (smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F)).hom.toLinearMap
      (smoothTensorInducedGradedResolutionPiece U hU (s.map (φ : H →* G) e he) X)
      (smoothTensorInducedGradedResolutionPiece V hV s Y) 0 := by
  have h1 := PiTensorProduct.isHomogeneous_reindex (R := R)
    (M := fun _ ↦ X.obj.gradedResolutionModule)
    (ℳ := fun _ ↦ X.obj.gradedResolutionPiece) e.symm
  have h2 := PiTensorProduct.isHomogeneous_map (ι := H ⧸ V)
    (ℳ := fun _ ↦ Y.obj.gradedResolutionPiece)
    (𝒩 := fun _ ↦ X.obj.gradedResolutionPiece)
    (g := fun _ ↦ (resolutionPair F).toLinearMap)
    (fun _ ↦ TopRep.isHomogeneous_gradedResolutionMap ψ F)
  rw [Finset.sum_const_zero] at h2
  have h := h2.comp h1
  rw [add_zero] at h
  exact LinearMap.isHomogeneous_def.2 fun p x hx ↦
    (congrArg (· ∈ _) (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s _ x)).mpr
      (h.map_mem hx)

/-- The comparison of the tensor-induced total resolutions commutes with the differentials: both
are slot sums of the total differential, which commutes with relabelling the factors and with
pulling back along `F`. -/
private theorem resolutionComparison_differential :
    (TopRep.resFunctor (φ : H →* G)).map
        (smoothTensorInducedGradedResolutionDifferential U hU (s.map (φ : H →* G) e he) X).hom ≫
      smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F) =
    smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F) ≫
      (smoothTensorInducedGradedResolutionDifferential V hV s Y).hom := by
  classical
  have hΨ : Y.obj.gradedResolutionDifferential ∘ₗ (resolutionPair F).toLinearMap =
      (resolutionPair F).toLinearMap ∘ₗ X.obj.gradedResolutionDifferential :=
    LinearMap.ext fun x ↦ (TopRep.gradedResolutionMap_differential ψ F x).symm
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro x
  have h := (LinearMap.congr_fun (PiTensorProduct.slotSum_comp_map (ι := H ⧸ V)
    (fun _ ↦ (resolutionPair F).toLinearMap) fun _ ↦ hΨ)
    (PiTensorProduct.reindex R (fun _ ↦ X.obj.gradedResolutionModule) e.symm x)).symm
  have h' := LinearMap.congr_fun (PiTensorProduct.slotSum_comp_reindex
    (fun _ : G ⧸ U ↦ X.obj.gradedResolutionDifferential) e.symm) x
  -- Composition in `TopRep` evaluates to composition of the underlying maps.
  change (smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F)).hom
      ((smoothTensorInducedGradedResolutionDifferential U hU (s.map (φ : H →* G) e he) X).hom.hom
        x) =
    (smoothTensorInducedGradedResolutionDifferential V hV s Y).hom.hom
        ((smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F)).hom x)
  rw [smoothTensorInducedGradedResolutionDifferential_apply]
  -- The carriers of the comparison are the tensor powers only after unfolding
  -- `DiscreteRep.tensorInduced`, so `rw` cannot rewrite with the evaluation rule here and the
  -- square is composed as terms: relabel and pull back, then commute each with the slot sum.
  exact (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s _ _).trans <|
    (congrArg (PiTensorProduct.map fun _ ↦ (resolutionPair F).toLinearMap) h'.symm).trans <|
      h.trans <| (congrArg _ (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s _ x).symm).trans
        (smoothTensorInducedGradedResolutionDifferential_apply V hV s Y _).symm

/-- The comparison of the tensor-induced total resolutions lies over the comparison of the
tensor-induced coefficients: it carries the augmentation of the contraction for `U` to that for
`V`. -/
private theorem resolutionComparison_ι [LinearOrder (G ⧸ U)] [LinearOrder (H ⧸ V)]
    (hX : ∀ a : X.obj.V, a + a = 0) (hY : ∀ b : Y.obj.V, b + b = 0)
    (x : ((toSmoothDiscrete R G).obj (DiscreteRep.tensorInduced U hU
      (s.map (φ : H →* G) e he) ((ofSmoothDiscrete R U).obj X))).obj.V) :
    (smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F)).hom
        ((smoothTensorInducedGradedResolutionContraction U hU (s.map (φ : H →* G) e he) X
          hX).ι.hom x).val =
      ((smoothTensorInducedGradedResolutionContraction V hV s Y hY).ι.hom
        ((smoothTensorInducedPairHom hU hV φ hψ he s (ofSmoothDiscretePair F)).hom x)).val := by
  have key : PiTensorProduct.map (fun _ ↦ (resolutionPair F).toLinearMap) ∘ₗ
      (PiTensorProduct.reindex R (fun _ ↦ X.obj.gradedResolutionModule) e.symm).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ ↦ X.obj.gradedResolutionAugmentation) =
      PiTensorProduct.map (fun _ ↦ Y.obj.gradedResolutionAugmentation) ∘ₗ
        PiTensorProduct.map (fun _ ↦ (ofSmoothDiscretePair F).toLinearMap) ∘ₗ
          (PiTensorProduct.reindex R (fun _ ↦ X.obj.V) e.symm).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro m
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply]
    -- Both sides are the pure tensor of the augmented, pulled-back factors, relabelled along `e`.
    refine ((congrArg _ ((congrArg _ (PiTensorProduct.map_tprod _ m)).trans
      (PiTensorProduct.reindex_tprod _ _))).trans (PiTensorProduct.map_tprod _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg _ ((congrArg _ (PiTensorProduct.reindex_tprod _ m)).trans
      (PiTensorProduct.map_tprod _ _))).trans (PiTensorProduct.map_tprod _ _)).symm
    exact congrArg _ (funext fun i ↦ TopRep.gradedResolutionMap_augmentation ψ F _)
  rw [smoothTensorInducedGradedResolutionContraction_ι_apply,
    smoothTensorInducedGradedResolutionContraction_ι_apply]
  exact (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s _ _).trans
    ((LinearMap.congr_fun key x).trans
      (congrArg _ (smoothTensorInducedPairHom_hom_apply hU hV φ hψ he s _ x).symm))

/-- **Naturality of the norm of a cocycle in the group.** Let `φ : H → G` restrict to
`ψ : V → U` on compact open subgroups of finite index and induce a bijection
`e : H ⧸ V ≃ G ⧸ U`, and let `F : Res_ψ X ⟶ Y` be a morphism of coefficients of characteristic
two. Pulling back the norm of a cocycle `z` along `φ` and the tensor induction of `F` gives the
norm of the pullback of `z` along `F`, after transporting the degree `[H : V] n` to `[G : U] n`.
The norm on `G` is computed along the image `s.map φ e he` of the transversal `s` of `V`. -/
theorem map_smoothTensorInducedDiagonalClass
    (hX : ∀ a : X.obj.V, a + a = 0) (hY : ∀ b : Y.obj.V, b + b = 0) {n : ℕ}
    {z : X.obj.gradedResolutionModule} (hz : z ∈ X.obj.gradedResolutionPiece n)
    (hinv : ∀ u, X.obj.gradedResolutionTopRep.ρ u z = z)
    (hdz : X.obj.gradedResolutionDifferential z = 0) :
    ContinuousCohomology.resMap φ
        (smoothTensorInducedPairHom hU hV φ hψ he s (ofSmoothDiscretePair F))
        (Fintype.card (G ⧸ U) * n)
        (smoothTensorInducedDiagonalClass.{u, v, w} U hU (s.map (φ : H →* G) e he) X hX z hz
          hinv hdz) =
      (TauCeti.ContinuousCohomology.degreeCast _ (by rw [Fintype.card_congr e])).hom
        (smoothTensorInducedDiagonalClass.{u, v, w} V hV s Y hY
          (TopRep.gradedResolutionMap ψ F z) (TopRep.gradedResolutionMap_mem_piece ψ F hz)
          (TopRep.gradedResolutionMap_invariant ψ F hinv)
          (TopRep.gradedResolutionMap_differential_eq_zero ψ F hdz)) := by
  let : LinearOrder (G ⧸ U) := LinearOrder.lift' _ (Fintype.equivFin (G ⧸ U)).injective
  let : LinearOrder (H ⧸ V) := LinearOrder.lift' _ (Fintype.equivFin (H ⧸ V)).injective
  have : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace U›).locallyCompactSpace_of_mem_nhds_of_group
      (hU.mem_nhds U.one_mem)
  have : LocallyCompactSpace H :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace V›).locallyCompactSpace_of_mem_nhds_of_group
      (hV.mem_nhds V.one_mem)
  rw [smoothTensorInducedDiagonalClass_eq U hU (s.map (φ : H →* G) e he) X hX]
  -- The comparison of the tensor-induced resolutions lies over the comparison of the
  -- coefficients and carries the diagonal tensor of `z` to that of its pullback.
  refine (TopRep.ResolutionContraction.map_gradedCohomologyClass φ _ _ _
      (smoothTensorInducedPairHom hU hV φ hψ he s (resolutionPair F))
      (isHomogeneous_resolutionComparison hU hV φ hψ he s F)
      (resolutionComparison_differential hU hV φ hψ he s F)
      (resolutionComparison_ι hU hV φ hψ he s F hX hY) _ _ _).trans ?_
  refine (TopRep.ResolutionContraction.gradedCohomologyClass_degreeCast _
    (n := Fintype.card (H ⧸ V) * n) (by rw [Fintype.card_congr e])
    (resolutionComparison_tprod hU hV φ hψ he s F z)
    (tprod_const_mem_smoothTensorInducedGradedResolutionPiece V hV s Y
      (TopRep.gradedResolutionMap_mem_piece ψ F hz)) _
    (smoothTensorInducedGradedResolutionFunctor_obj_ρ_tprod_const V hV s Y
      (TopRep.gradedResolutionMap_invariant ψ F hinv)) _
    (smoothTensorInducedGradedResolutionDifferential_tprod_const_eq_zero V hV s Y
      (TopRep.gradedResolutionMap_differential_eq_zero ψ F hdz)) _).trans ?_
  exact congrArg _ (smoothTensorInducedDiagonalClass_eq V hV s Y hY _ _ _ _).symm

end Resolution

end TauCeti

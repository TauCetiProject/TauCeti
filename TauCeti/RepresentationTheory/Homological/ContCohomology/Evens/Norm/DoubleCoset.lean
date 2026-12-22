/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.GradedAlgebra
public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.MackeySubgroup
public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.TrivialF2
public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Group
public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Resolution
public import TauCeti.RepresentationTheory.Tensor.Induction.TrivialF2.PiResolution

/-!
# The double-coset formula for the Evens norm

Let `U` be a compact open subgroup of finite index in a topological group `G`, with Evens norm
`N_U^G : Hⁿ(U, 𝔽₂) → H^{[G : U] n}(G, 𝔽₂)`, and let `V` be a subgroup of `G`. Choose a
representative `r D` of each double coset `D ∈ V \ G / U`, and let `W_D = V ∩ (r D) U (r D)⁻¹` be
the Mackey subgroups, with `ψ_D : W_D → U`, `y ↦ (r D)⁻¹ y (r D)`. The double-coset formula of
Evens (1963), §6, Proposition 2, states

```
res_V (N_U^G x) = ∏_D N_{W_D}^V (ψ_D^* x)      in ⊕ m, H^m(V, 𝔽₂),
```

a cup product in the graded mod-two cohomology algebra `TauCeti.gradedCohomF2`
(`OpenSubgroup.of_trivialF2ResMap_evensNorm`). The factor of `D` has degree `[V : W_D] n`, and
these degrees add up to `[G : U] n` because `V` acts on `G ⧸ U` with the orbits `D`. With a single
double coset and `V` a subgroup, this is the restriction case of
`OpenSubgroup.trivialF2Map_evensNorm_of_surjective`.

The norm of `x` is the class of the diagonal tensor `w ⊗ ⋯ ⊗ w` of a cocycle `w` representing
`x`, carried to `𝔽₂` by multiplying the tensor factors. Restricted to `V`, the Mackey comparison
regroups the factors by the orbits of `V`, which turns the class into the class of the tensor
product over `D` of the diagonal tensors of the pullbacks `ψ_D^* w`
(`TauCeti.coeffMap_res_smoothTensorInducedDiagonalClass`). Multiplying the factors of each orbit
and then multiplying over the orbits is multiplying all of them, so the coefficient maps agree. On
the tensor product of the orbitwise classes, multiplying within the orbits and then over them is
the cup product of the orbitwise norms
(`TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`).

## Main results

* `OpenSubgroup.of_trivialF2ResMap_evensNorm`: the double-coset formula for the Evens norm with
  trivial `𝔽₂` coefficients, in the graded cohomology algebra of the subgroup.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §6, Proposition 2.
-/

public section

namespace OpenSubgroup

open TauCeti CategoryTheory

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

section Factor

variable {H K : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The coefficient map of one factor: tensor induction of the identification of the pulled-back
trivial coefficients, followed by multiplication of the tensor factors. -/
private noncomputable abbrev resTrivialF2Hom (W : Subgroup H) (hW : IsOpen (W : Set H))
    [W.FiniteIndex] (t : W.LeftTransversal) (ψ : W →ₜ* K) :
    (smoothTensorInductionFunctor ℤ H W hW t).obj ((smoothResFunctor ℤ (ψ : W →* K)
      ψ.continuous).obj ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩) ⟶
      ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩ :=
  (smoothTensorInductionFunctor ℤ H W hW t).map
      (eqToHom (smoothResFunctor_trivialF2 K (ψ : W →* K) ψ.continuous)) ≫
    (smoothTensorInducedTrivialF2Iso H W hW t).hom

/-- The coefficient map of one factor multiplies the values of the tensor factors. -/
private theorem trivialF2Equiv_resTrivialF2Hom_tprod (W : Subgroup H) (hW : IsOpen (W : Set H))
    [W.FiniteIndex] [Fintype (H ⧸ W)] (t : W.LeftTransversal) (ψ : W →ₜ* K)
    (y : H ⧸ W → (trivialF2 K).V) :
    trivialF2Equiv H ((resTrivialF2Hom W hW t ψ).hom.hom (PiTensorProduct.tprod ℤ y)) =
      ∏ q, trivialF2Equiv K (y q) := by
  -- Retain the module instances of the coefficient morphisms.
  let := (trivialF2 K).hV2
  let := (trivialF2 W).hV2
  let φ z := trivialF2Equiv H ((smoothTensorInducedTrivialF2Iso H W hW t).hom.hom.hom z)
  refine (congrArg (trivialF2Equiv H) (TopRep.comp_apply _ _ _)).trans ?_
  refine (congrArg φ (smoothTensorInductionFunctor_map_hom_hom_apply _ _ _ _ _ _ _)).trans ?_
  refine (congrArg φ (PiTensorProduct.map_tprod _ y)).trans ?_
  refine (smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod H W hW t _).trans ?_
  -- The identification multiplies over its own enumeration of the cosets.
  convert Finset.prod_congr rfl fun q _ ↦
    eqToHom_smoothResFunctor_trivialF2_apply K (ψ : W →* K) ψ.continuous (y q)

variable [CompactSpace K]

section Pullback

variable {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  (ψ : L →ₜ* K) {n : ℕ} {w : (trivialF2 K).gradedResolutionModule}

/-- The pullback along `ψ` of an element of degree `n` of the total resolution has degree `n`. -/
private theorem smoothGradedResolutionResMap_mem
    (hw : w ∈ (trivialF2 K).gradedResolutionPiece n) :
    (smoothGradedResolutionResMap (ψ : L →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w ∈
      ((smoothResFunctor ℤ (ψ : L →* K) ψ.continuous).obj
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).obj.gradedResolutionPiece n := by
  rw [smoothGradedResolutionResMap_hom_hom_apply]
  exact TopRep.gradedResolutionMap_mem_piece _ _ hw

/-- The pullback along `ψ` of an invariant element of the total resolution is invariant. -/
private theorem smoothGradedResolutionResMap_invariant
    (hinv : ∀ g, (trivialF2 K).gradedResolutionTopRep.ρ g w = w) (v : L) :
    ((smoothResFunctor ℤ (ψ : L →* K) ψ.continuous).obj
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).obj.gradedResolutionTopRep.ρ v
        ((smoothGradedResolutionResMap (ψ : L →* K) ψ.continuous
          ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w) =
      (smoothGradedResolutionResMap (ψ : L →* K) ψ.continuous
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w := by
  rw [smoothGradedResolutionResMap_hom_hom_apply]
  exact TopRep.gradedResolutionMap_invariant _ _ hinv v

/-- The pullback along `ψ` of a cocycle of the total resolution is a cocycle. -/
private theorem smoothGradedResolutionResMap_differential_eq_zero
    (hdw : (trivialF2 K).gradedResolutionDifferential w = 0) :
    ((smoothResFunctor ℤ (ψ : L →* K) ψ.continuous).obj
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).obj.gradedResolutionDifferential
      ((smoothGradedResolutionResMap (ψ : L →* K) ψ.continuous
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w) = 0 := by
  rw [← smoothGradedResolutionResMap_differential, hdw]
  exact map_zero _

end Pullback

variable (W : OpenSubgroup H) [W.toSubgroup.FiniteIndex]
  [CompactSpace W.toSubgroup] [Fintype (H ⧸ W.toSubgroup)]

/-- The norm of a pulled-back class. If `x` is the class of the cocycle `w` of `K`, the norm from
`W` of `ψ^* x` is the class of the diagonal tensor of the pullback `ψ^* w`, carried to `𝔽₂` by
the coefficient map `resTrivialF2Hom`. -/
private theorem evensNorm_trivialF2Map_gradedCohomologyClass (ψ : W.toSubgroup →ₜ* K)
    (t : W.toSubgroup.LeftTransversal) {n : ℕ} {w : (trivialF2 K).gradedResolutionModule}
    (hw : w ∈ (trivialF2 K).gradedResolutionPiece n)
    (hinv : ∀ g, (trivialF2 K).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 K).gradedResolutionDifferential w = 0) :
    W.evensNorm (trivialF2Map ψ n ((TopRep.gradedResolutionContraction
        (isSmoothDiscrete_trivialF2 K)).gradedCohomologyClass w hw hinv
        ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw))) =
      (continuousCohomologyFunctor _ _ (Fintype.card (H ⧸ W.toSubgroup) * n)).map
        (resTrivialF2Hom W.toSubgroup W.isOpen' t ψ).hom
        (smoothTensorInducedDiagonalClass.{0, u, u} W.toSubgroup W.isOpen' t
          ((smoothResFunctor ℤ (ψ : W.toSubgroup →* K) ψ.continuous).obj
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩)
          (trivialF2_add_self K)
          ((smoothGradedResolutionResMap (ψ : W.toSubgroup →* K) ψ.continuous
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w)
          (smoothGradedResolutionResMap_mem ψ hw) (smoothGradedResolutionResMap_invariant ψ hinv)
          (smoothGradedResolutionResMap_differential_eq_zero ψ hdw)) := by
  -- Split the coefficient map. The composite lives in the full subcategory of smooth
  -- representations, whose morphisms are read in `TopRep` only up to unfolding, hence `erw`.
  erw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ConcreteCategory.comp_apply]
  -- Push the identification of the pulled-back coefficients into the cocycle.
  have h := Subgroup.coeffMap_smoothTensorInducedDiagonalClass.{0, u, u} W.toSubgroup W.isOpen' t
    (eqToHom (smoothResFunctor_trivialF2 K (ψ : W.toSubgroup →* K) ψ.continuous))
    (trivialF2_add_self K) (trivialF2_add_self W.toSubgroup) (n := n)
    (z := (smoothGradedResolutionResMap (ψ : W.toSubgroup →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w)
    (smoothGradedResolutionResMap_mem ψ hw) (smoothGradedResolutionResMap_invariant ψ hinv)
    (smoothGradedResolutionResMap_differential_eq_zero ψ hdw)
  refine Eq.trans ?_ (congrArg (ConcreteCategory.hom ((continuousCohomologyFunctor _ _ _).map
    (smoothTensorInducedTrivialF2Iso H W.toSubgroup W.isOpen' t).hom.hom)) h).symm
  -- On the left, pull the class back to `W` and take its norm.
  rw [trivialF2Map_def, TopRep.map_gradedResolutionContraction_gradedCohomologyClass ψ
    (isSmoothDiscrete_trivialF2 K) (isSmoothDiscrete_trivialF2 W.toSubgroup)]
  refine (evensNorm_gradedCohomologyClass W t _ _
    (TopRep.gradedResolutionMap_differential_eq_zero ψ _ hdw)).trans ?_
  -- Both cocycles pull `w` back along `ψ` and then identify the coefficients.
  refine congrArg _ ?_
  congr 1
  rw [smoothGradedResolutionResMap_hom_hom_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun (TopRep.gradedResolutionMap_comp _
    (ContinuousMonoidHom.id _) _ _) w)
  congr 1
  -- The identity of the restricted coefficients is the identity only after unfolding the
  -- restriction along `ContinuousMonoidHom.id`, hence `erw`.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (TopRep.gradedResolutionMap ψ)
    (eqToHom_map (ObjectProperty.ι (IsSmoothDiscrete ℤ (G := W.toSubgroup)))
    (smoothResFunctor_trivialF2 K (ψ : W.toSubgroup →* K) ψ.continuous)).symm

end Factor

section Mackey

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]
  (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U (r D) = D)
  (t : ∀ D, ((mackeySubgroup (r D) U V).subgroupOf V).LeftTransversal)
  (s : U.LeftTransversal) {I : Type} [Fintype I]
  (e : DoubleCoset.Quotient (V : Set G) (U : Set G) ≃ I)

/-- The coefficient map through the Mackey comparison: regroup the tensor factors by double
cosets, reindex the double cosets along `e`, and multiply the orbitwise coefficient values. -/
private noncomputable abbrev mackeyTrivialF2Hom :=
  (smoothTensorInducedMackeyIso U V hU r hr t s
      ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩).inv.hom ≫
    ((toSmoothDiscrete ℤ V).map (DiscreteRep.piTensorProductReindex
        (fun D ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
        ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj
          ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) e :
      DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
        ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V
            (r D))).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) ⟶
        DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
        ((ofSmoothDiscrete ℤ _).obj ((smoothResFunctor ℤ (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj
            ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))))).hom ≫
    (smoothPiTensorProductTrivialF2Mul fun i ↦ resTrivialF2Hom
      ((mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
      ⟨mackeyToH (r (e.symm i)) U V, U.continuous_mackeyToH V (r (e.symm i))⟩).hom

/-- **The coefficient square of the Mackey comparison.** Restricted to `V`, the identification of
the tensor induction from `U` with `𝔽₂` multiplies all the tensor factors. The same product is
obtained by the inverse Mackey comparison, which regroups the factors by double cosets, followed by
the reindexing along `e` and the product of the orbitwise coefficient maps. -/
private theorem resFunctor_map_smoothTensorInducedTrivialF2Iso_hom :
    (TopRep.resFunctor V.subtype).map (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom ≫
        eqToHom (res_trivialF2_hom V.subtype) =
      mackeyTrivialF2Hom G U V hU r hr t s e := by
  refine res_tensorInduced_hom_ext hU (ContinuousMonoidHom.subgroupSubtype V) fun m ↦ ?_
  apply (trivialF2Equiv V).injective
  -- The pure tensor `⊗ m` has the tensor-power type, which is the carrier of the tensor-induced
  -- object only after unfolding, so the goal is not type-correct at instance transparency and the
  -- composites are evaluated by their application rules.
  refine ((congrArg (trivialF2Equiv V) ((TopRep.comp_apply _ _ _).trans
    (TopRep.eqToHom_hom_apply _ _))).trans (trivialF2Equiv_cast G _ _)).trans ?_
  symm
  refine (congrArg (trivialF2Equiv V) ((TopRep.comp_apply _ _ _).trans
    (TopRep.comp_apply _ _ _))).trans ?_
  -- Regroup the factors by double cosets; `erw` for the same carrier mismatch.
  erw [Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod]
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply _ _).trans ?_
  -- The tensor-induced coefficients of the orbits, indexed by the double cosets.
  let A D := DiscreteRep.tensorInduced _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
    ((ofSmoothDiscrete ℤ _).obj ((smoothResFunctor ℤ (mackeyToH (r D) U V)
      (U.continuous_mackeyToH V (r D))).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))
  refine (congrArg (piTensorProductTrivialF2Mul _)
    (((toSmoothDiscrete_map_hom_hom_apply ℤ V (DiscreteRep.piTensorProductReindex A e) _).trans
      (LinearMap.congr_fun (DiscreteRep.piTensorProductReindex_toLinearMap A e) _)).trans
        (PiTensorProduct.reindex_tprod _ _))).trans ?_
  refine (piTensorProductTrivialF2Mul_tprod _ _).trans ?_
  have : ∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V) := fun D ↦
    ((mackeySubgroup (r D) U V).subgroupOf V).fintypeQuotientOfFiniteIndex
  refine (Finset.prod_congr rfl fun i _ ↦ trivialF2Equiv_resTrivialF2Hom_tprod _ _ _ _ _).trans ?_
  -- Write `⊗ m` as the Mackey comparison of its inverse image, then multiply orbitwise.
  have hm := (Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod U V hU r hr t s
    ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩ m).symm.trans
      (smoothTensorInducedMackeyIso_inv_apply U V hU r hr t s _ _)
  refine Eq.trans ?_ (congrArg (fun y ↦ trivialF2Equiv G
    ((smoothTensorInducedTrivialF2Iso G U hU s).hom.hom.hom y))
    ((Subgroup.tensorInducedMackey U V r hr t (DiscreteRep.trivialF2 U).ρ s).apply_symm_apply
      (PiTensorProduct.tprod ℤ m)))
  rw [← hm]
  refine Eq.trans ?_ (smoothTensorInducedTrivialF2Iso_mackey_tprod G U V hU r hr t s _).symm
  -- Reindex the double cosets along `e`; the coset spaces are enumerated by different but equal
  -- `Fintype` instances, which `convert` identifies.
  convert e.symm.prod_comp (fun D ↦ ∏ q : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V,
    trivialF2Equiv U ((trivialF2 U).ρ
      ((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left
        (mackeyQuotientEquiv U V r hr ⟨D, q⟩))⁻¹ (m (mackeyQuotientEquiv U V r hr ⟨D, q⟩)))) using 4

/-- **Restriction through the Mackey comparison.** Restricting to `V` a class pushed to `𝔽₂` by the
coefficient identification of the tensor induction from `U` is pushing its restriction forward
along `mackeyTrivialF2Hom`. -/
private theorem trivialF2ResMap_coeffMap_smoothTensorInducedTrivialF2Iso {N : ℕ}
    (c : continuousCohomology N ((toSmoothDiscrete ℤ G).obj (DiscreteRep.tensorInduced U hU s
      ((ofSmoothDiscrete ℤ U).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))).obj) :
    trivialF2ResMap G V N ((continuousCohomologyFunctor _ _ N).map
        (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom c) =
      (continuousCohomologyFunctor _ _ N).map (mackeyTrivialF2Hom G U V hU r hr t s e)
        (ContinuousCohomology.res V _ N c) := by
  -- The restricted coefficients are `TopRep.res` only after unfolding, hence `erw`.
  erw [← resFunctor_map_smoothTensorInducedTrivialF2Iso_hom G U V hU r hr t s e, Functor.map_comp,
    ConcreteCategory.comp_apply]
  -- Restriction commutes with the coefficient identification.
  have hcomm := ConcreteCategory.congr_hom (ContinuousCohomology.coeffMap_comp_res V
    (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom N) c
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcomm
  -- Restriction with trivial coefficients is generic restriction followed by the identification
  -- of the restricted coefficients.
  erw [← hcomm, trivialF2ResMap_def, eqToHom_map]
  rfl

include hr in
omit [TopologicalSpace G] [IsTopologicalGroup G] [U.FiniteIndex] in
/-- The orbits of `V` on `G ⧸ U` are the double cosets, so the indices of the Mackey subgroups add
up to `[G : U]`. -/
private theorem sum_card_quotient_mackeySubgroup [Fintype (G ⧸ U)]
    [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)] {k : ℕ}
    (e : DoubleCoset.Quotient (V : Set G) (U : Set G) ≃ Fin k) :
    ∑ i, Fintype.card (V ⧸ (mackeySubgroup (r (e.symm i)) U V).subgroupOf V) =
      Fintype.card (G ⧸ U) := by
  have : Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Fintype.ofEquiv _ e.symm
  rw [Fintype.card_congr (mackeyQuotientEquiv U V r hr).symm, Fintype.card_sigma]
  exact e.symm.sum_comp fun D ↦ Fintype.card (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V)

end Mackey

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : OpenSubgroup G) [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup]
  [Fintype (G ⧸ U.toSubgroup)] (V : Subgroup G)
  (r : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U.toSubgroup (r D) = D)
  [∀ D, CompactSpace ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)]
  [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)]

include hr in
/-- The orbitwise step of the double-coset formula. Push the class of the tensor product over the
double cosets of the diagonal tensors of the pullbacks of `w` to `𝔽₂` by multiplying the factors
within each orbit and then over the orbits: the result is the cup product of the orbitwise norms. -/
private theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_eq_prod_evensNorm {k : ℕ}
    (e : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) ≃ Fin k)
    (t : ∀ D, ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V).LeftTransversal)
    [∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)] {n : ℕ}
    {w : (trivialF2 U.toSubgroup).gradedResolutionModule}
    (hw : w ∈ (trivialF2 U.toSubgroup).gradedResolutionPiece n)
    (hwinv : ∀ g, (trivialF2 U.toSubgroup).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential w = 0) :
    DirectSum.of (cohomF2 V) _ ((continuousCohomologyFunctor _ _ _).map
      (smoothPiTensorProductTrivialF2Mul fun i ↦ resTrivialF2Hom
          ((mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V)
          (U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i)))
          (t (e.symm i)) ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩).hom
      ((smoothTensorInducedPiResolutionContraction
        (fun i ↦ (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V)
        (fun i ↦ U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i)))
        (fun i ↦ t (e.symm i))
        (fun i ↦ (smoothResFunctor ℤ (mackeyToH (r (e.symm i)) U.toSubgroup V)
          (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))).obj
            ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩)
        (fun _ ↦ trivialF2_add_self U.toSubgroup)).gradedCohomologyClass
        (PiTensorProduct.tprod ℤ fun i ↦ PiTensorProduct.tprod ℤ
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U.toSubgroup V)
              (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))
              ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩).hom.hom w)
        (tprod_smoothGradedResolutionResMap_mem_totalDegreePiece U.toSubgroup V U.isOpen' r hr t
          _ e hw)
        (piTensorProduct_ρ_tprod_tprod_const _ _ _ _ fun i ↦ smoothGradedResolutionResMap_invariant
          ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ hwinv)
        (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero _ _ _ _ fun i ↦
          smoothGradedResolutionResMap_differential_eq_zero
            ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
              U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ hdw))) =
      ∏ i, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ n
            ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
              ).gradedCohomologyClass w hw hwinv
                ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) := by
  -- The Mackey subgroups, the pullbacks along `ψ i` of the coefficients and of `w`.
  let W (i : Fin k) := (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V
  have hW (i : Fin k) := U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))
  let ψ (i : Fin k) : W i →ₜ* U.toSubgroup :=
    ⟨mackeyToH (r (e.symm i)) U.toSubgroup V, U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩
  let A (i : Fin k) := (smoothResFunctor ℤ (ψ i : W i →* U.toSubgroup) (ψ i).continuous).obj
    ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩
  let y (i : Fin k) : (A i).obj.gradedResolutionModule :=
    (smoothGradedResolutionResMap (ψ i : W i →* U.toSubgroup) (ψ i).continuous
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩).hom.hom w
  -- They are invariant cocycles of degree `n`, and the degrees add up to `[G : U] n`.
  have hy (i : Fin k) : y i ∈ (A i).obj.gradedResolutionPiece n :=
    smoothGradedResolutionResMap_mem (ψ i) hw
  have hyinv (i : Fin k) (v : W i) : (A i).obj.gradedResolutionTopRep.ρ v (y i) = y i :=
    smoothGradedResolutionResMap_invariant (ψ i) hwinv v
  have hdy (i : Fin k) : (A i).obj.gradedResolutionDifferential (y i) = 0 :=
    smoothGradedResolutionResMap_differential_eq_zero (ψ i) hdw
  have hdeg : ∑ i, Fintype.card (V ⧸ W i) * n = Fintype.card (G ⧸ U.toSubgroup) * n := by
    rw [← Finset.sum_mul, sum_card_quotient_mackeySubgroup G U.toSubgroup V r hr e]
  -- Read the class in the degree `∑_D [V : W_D] n` of its tensor factors; the degree transport is
  -- invisible in the direct sum. The coefficient map is stated for the smooth coefficients, whose
  -- underlying morphism is read in `TopRep` only after unfolding, hence `erw`.
  erw [(smoothTensorInducedPiResolutionContraction W hW (fun i ↦ t (e.symm i)) A
      (fun _ ↦ trivialF2_add_self U.toSubgroup)).coeffMap_gradedCohomologyClass_degreeCast
      (smoothPiTensorProductTrivialF2Mul fun i ↦
        resTrivialF2Hom (W i) (hW i) (t (e.symm i)) (ψ i)).hom
      hdeg rfl (tprod_tprod_const_mem_totalDegreePiece _ _ _ _ hy)
      (hinv := piTensorProduct_ρ_tprod_tprod_const _ _ _ _ hyinv)
      (hdz := smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero _ _ _ _ hdy),
    cohomF2.of_degreeCast]
  -- The class is the cup product of the orbitwise classes, each of which is a norm.
  refine (of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass W hW
    (fun i ↦ t (e.symm i)) A (fun _ ↦ trivialF2_add_self U.toSubgroup)
    (fun i ↦ resTrivialF2Hom (W i) (hW i) (t (e.symm i)) (ψ i)) (n := fun _ ↦ n) hy hyinv
    hdy).trans (Finset.prod_congr rfl fun i _ ↦ congrArg _
      (evensNorm_trivialF2Map_gradedCohomologyClass ⟨W i, hW i⟩ (ψ i) (t (e.symm i)) hw hwinv
        hdw).symm)

include hr in
/-- The double-coset formula for the class of a cocycle `w` of the total resolution, with the
double cosets enumerated by `e`. -/
private theorem of_trivialF2ResMap_evensNorm_gradedCohomologyClass {k : ℕ}
    (e : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) ≃ Fin k) {n : ℕ}
    {w : (trivialF2 U.toSubgroup).gradedResolutionModule}
    (hw : w ∈ (trivialF2 U.toSubgroup).gradedResolutionPiece n)
    (hwinv : ∀ g, (trivialF2 U.toSubgroup).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential w = 0) :
    DirectSum.of (cohomF2 V) _ (trivialF2ResMap G V _ (U.evensNorm
      ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
        ).gradedCohomologyClass w hw hwinv
          ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) =
      ∏ i, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ n
            ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
              ).gradedCohomologyClass w hw hwinv
                ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) := by
  classical
  -- Choose transversals and orders on the coset spaces.
  let s : U.toSubgroup.LeftTransversal := default
  let t : ∀ D, ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V).LeftTransversal :=
    fun _ ↦ default
  let : ∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V) :=
    fun _ ↦ LinearOrder.lift' _ (Fintype.equivFin _).injective
  -- Restrict the norm through the Mackey comparison: it becomes the class of the tensor product
  -- over the double cosets of the diagonal tensors of the pullbacks of `w`. The coefficient map
  -- is a composite of smooth morphisms read in `TopRep` only after unfolding, hence `erw`.
  rw [evensNorm_gradedCohomologyClass U s hw hwinv hdw,
    trivialF2ResMap_coeffMap_smoothTensorInducedTrivialF2Iso G U.toSubgroup V U.isOpen' r hr t s e]
  unfold mackeyTrivialF2Hom
  erw [← Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply,
    coeffMap_res_smoothTensorInducedDiagonalClass U.toSubgroup V U.isOpen' r hr t s
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ e
      (trivialF2_add_self U.toSubgroup) hdw hwinv hw]
  exact of_coeffMap_smoothPiTensorProductTrivialF2Mul_eq_prod_evensNorm U V r hr e t hw hwinv hdw

include hr in
/-- **The double-coset formula for the Evens norm.** Let `U` be a compact open subgroup of finite
index in `G`, `V` a subgroup of `G`, and `r D` a representative of each double coset
`D ∈ V \ G / U`. Then the restriction to `V` of the norm `N_U^G x` is the cup product over the
double cosets of the norms from the Mackey subgroups `W_D = V ∩ (r D) U (r D)⁻¹` of the pullbacks
of `x` along `ψ_D : W_D → U`, `y ↦ (r D)⁻¹ y (r D)`:
`res_V (N_U^G x) = ∏_D N_{W_D}^V (ψ_D^* x)` in the graded mod-two cohomology algebra of `V`. -/
theorem of_trivialF2ResMap_evensNorm
    [Fintype (DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G))] {n : ℕ}
    (x : continuousCohomology n (trivialF2 U.toSubgroup)) :
    DirectSum.of (cohomF2 V) _ (trivialF2ResMap G V _ (U.evensNorm x)) =
      ∏ D, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r D) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r D)⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r D) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r D)⟩ n x)) := by
  -- Represent `x` by a cocycle `w` of the total resolution.
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  have hw := (trivialF2 U.toSubgroup).cochainToGradedResolution_mem n z
  have hwinv := (trivialF2 U.toSubgroup).cochainToGradedResolution_invariant n z
  have hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential
      ((trivialF2 U.toSubgroup).cochainToGradedResolution n z) = 0 := by
    rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz, map_zero]
  have hx : (trivialF2 U.toSubgroup).cochainClass n z hz =
      (TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
        ).gradedCohomologyClass _ hw hwinv
          ((TopRep.gradedResolutionTopRepDifferential_apply _ _).trans hdw) := by
    rw [TopRep.gradedCohomologyClass_eq_degreeCast_cochainClass _ rfl z hz _ rfl,
      ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply]
  -- Enumerate the double cosets.
  rw [hx, of_trivialF2ResMap_evensNorm_gradedCohomologyClass U V r hr (Fintype.equivFin _) hw
    hwinv hdw]
  exact Fintype.prod_equiv (Fintype.equivFin _).symm _ _ fun _ ↦ rfl

end OpenSubgroup

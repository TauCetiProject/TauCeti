/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.CharTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast
public import TauCeti.RepresentationTheory.Tensor.Induction.Transitivity.Discrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.ChangeOfGroup
import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Resolution
import TauCeti.RepresentationTheory.Tensor.Induction.Transitivity.Resolution
import TauCeti.RepresentationTheory.Tensor.Induction.Transitivity.Ring
import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Naturality

/-!
# Transitivity of the Evens norm

Let `V ≤ U` be compact open subgroups of finite index in a topological group `G`, and let `A` be a
discrete commutative `G`-ring with `2 = 0`. The Evens norm is transitive: for `x ∈ Hⁿ(V, A)`,
```
N_V^G x = N_U^G (N_V^U x)      in H^{[G : V] n}(G, A),
```
where `V` is regarded as the open subgroup `V.subgroupOf U` of `U`, the class `x` is pulled back
there along `V.subgroupOf U ≃ V` by the identity of `A`, and the degree `[G : U] ([U : V] n)` is
transported to `[G : V] n` (`OpenSubgroup.evensNormCharTwo_trans`). The action of `G` on `A` is
arbitrary.

The norm of the class of a cocycle `z` is the class of its diagonal tensor in the tensor-induced
resolution, pushed forward along Evens's twisted multiplication of the tensor factors. At the
level of cocycles, transitivity is `TauCeti.coeffMap_smoothTensorInducedDiagonalClass_transitivity`:
along `Ind⊗_U^G Ind⊗_V^U A ≅ Ind⊗_V^G A`, the norm from `V` to `G` is the norm from `U` to `G` of a
cocycle `y` representing the norm from `V` to `U`, but with coefficients in the intermediate
tensor induction `Ind⊗_V^U A` rather than in `A`. The twisted multiplications are compatible with
transitivity (`TauCeti.smoothTensorInducedTransitivityIso_hom_smoothTensorInducedMulHom`):
multiplying the factors of `Ind⊗_V^G A` along the composite transversal is multiplying those of
each `Ind⊗_V^U A` along the inner transversal and then those of `Ind⊗_U^G A`. The norm of a cocycle
is natural in the coefficients (`Subgroup.coeffMap_smoothTensorInducedDiagonalClass`), so the
inner multiplication can be applied to `y` before taking the norm from `U` to `G`, and the class
of the result is the norm from `V` to `U`.

With trivial `𝔽₂` coefficients (`OpenSubgroup.evensNorm_trans`) this is the case of the ring
`(trivialF2 G).V`: the `𝔽₂` norm is the characteristic-two norm of that ring
(`OpenSubgroup.evensNormCharTwo_eq_evensNorm`). Over `U` the trivial coefficient ring is
`(trivialF2 U).V`, and the inner norm is moved to it by naturality of the characteristic-two norm in
the coefficient ring (`OpenSubgroup.map_evensNormCharTwo`).

## Main results

* `OpenSubgroup.evensNormCharTwo_trans`: transitivity of the Evens norm in characteristic two with
  coefficients in a discrete commutative ring, `N_V^G = N_U^G ∘ N_V^U`.
* `OpenSubgroup.evensNorm_trans`: transitivity of the Evens norm with trivial `𝔽₂` coefficients.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §6, Proposition 1.
-/

public section

namespace OpenSubgroup

open TauCeti CategoryTheory

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U V : OpenSubgroup G}

section CharTwo

variable (A : Type u) [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  [MulSemiringAction G A] [ContinuousSMul G A] (hA : ∀ a : A, a + a = 0)

section Normalization

variable (hVU : V.toSubgroup ≤ U.toSubgroup)
  (t : (V.toSubgroup.subgroupOf U.toSubgroup).LeftTransversal)
  [U.toSubgroup.FiniteIndex] [(V.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex]

/-- Evens's twisted multiplication `Ind⊗_V^U A → A` along `t`, on the intermediate tensor-induced
coefficients of the transitivity isomorphism. -/
private noncomputable def innerMulHom :
    smoothTensorInducedSubgroupOf hVU t V.isOpen' (SmoothDiscreteTopRep.of ℤ V.toSubgroup A) ⟶
      SmoothDiscreteTopRep.of ℤ U.toSubgroup A :=
  -- The restriction `smoothResSubgroupOf hVU (SmoothDiscreteTopRep.of ℤ V A)` is by definition
  -- `SmoothDiscreteTopRep.of ℤ (V.subgroupOf U) A`: restricting along `V.subgroupOf U ≃ V` keeps
  -- the carrier `A` and acts through `U`. So the twisted multiplication of the `U`-ring `A` has
  -- this type.
  smoothTensorInducedMulHom.{0, u, 0} (V.toSubgroup.subgroupOf U.toSubgroup)
    (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen') A t

/-- On cohomology, Evens's twisted multiplication along the composite transversal factors through
the transitivity isomorphism, the inner twisted multiplication induced to `G`, and the outer
twisted multiplication. -/
private theorem coeffMap_smoothTensorInducedMulHom_transitivity
    (s : U.toSubgroup.LeftTransversal) (N : ℕ) :
    letI : V.toSubgroup.FiniteIndex :=
      Subgroup.finiteIndex_of_finiteIndex_subgroupOf V.toSubgroup U.toSubgroup
    (continuousCohomologyFunctor _ _ N).map
        (smoothTensorInducedMulHom.{0, u, 0} V.toSubgroup V.isOpen' A
            (Subgroup.compositeLeftTransversal hVU s t)).hom =
      (continuousCohomologyFunctor _ _ N).map
          (smoothTensorInducedTransitivityIso hVU s t U.isOpen' V.isOpen'
              (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).inv.hom ≫
        (continuousCohomologyFunctor _ _ N).map
            ((smoothTensorInductionFunctor ℤ G U.toSubgroup U.isOpen' s).map
                (innerMulHom A hVU t)).hom ≫
        (continuousCohomologyFunctor _ _ N).map
            (smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' A s).hom := by
  let : V.toSubgroup.FiniteIndex :=
    Subgroup.finiteIndex_of_finiteIndex_subgroupOf V.toSubgroup U.toSubgroup
  have h := congrArg (fun φ ↦ φ.hom) ((Iso.eq_inv_comp _).2
    (smoothTensorInducedTransitivityIso_hom_smoothTensorInducedMulHom.{0, u, 0} (R := ℤ) hVU s t
      U.isOpen' V.isOpen' A))
  refine (congrArg ((continuousCohomologyFunctor _ _ N).map ·) h).trans ?_
  exact ((continuousCohomologyFunctor _ _ N).map_comp _ _).trans
    (congrArg _ ((continuousCohomologyFunctor _ _ N).map_comp _ _))

variable [CompactSpace V.toSubgroup] [CompactSpace (V.toSubgroup.subgroupOf U.toSubgroup)]

omit [U.toSubgroup.FiniteIndex] [(V.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex] in
/-- Restricting a cocycle `z` of the total resolution of `A` from `V` to `V.subgroupOf U`
represents the pullback of the class of `z` along `V.subgroupOf U ≃ V`. -/
private theorem gradedCohomologyClass_eq_map {n : ℕ}
    (z : (TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).X n)
    (hz :
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).d n (n + 1)).hom z = 0)
    {w : (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A).gradedResolutionModule}
    (hw : w ∈ (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A).gradedResolutionPiece n)
    (hwinv : ∀ v, (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup)
      A).gradedResolutionTopRep.ρ v w = w)
    (hdw : (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup)
      A).gradedResolutionTopRepDifferential.hom w = 0)
    (hwz : w = (smoothGradedResolutionResMap
      (Subgroup.subgroupOfEquivOfLe hVU : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
      (Subgroup.continuous_subgroupOfEquivOfLe hVU)
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).hom.hom
        ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z)) :
    (TopRep.gradedResolutionContraction (ofDiscreteModule_isSmoothDiscrete ℤ
        (V.toSubgroup.subgroupOf U.toSubgroup) A)).gradedCohomologyClass w hw hwinv hdw =
      _root_.ContinuousCohomology.resMap
        (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
        (ofDiscreteModulePair _ LinearMap.id fun _ _ ↦ rfl) n
        ((ofDiscreteModule ℤ V.toSubgroup A).cochainClass n z hz) := by
  subst hwz
  -- Read the class of `z` on the total resolution.
  have hzg := (ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_mem n z
  have hzinv := (ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_invariant n z
  have hdzg : (ofDiscreteModule ℤ V.toSubgroup A).gradedResolutionTopRepDifferential.hom
      ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z) = 0 :=
    (TopRep.gradedResolutionTopRepDifferential_apply _ _).trans
      ((TopRep.gradedResolutionDifferential_cochainToGradedResolution _ n z).trans
        ((congrArg _ hz).trans (map_zero _)))
  have hx : (ofDiscreteModule ℤ V.toSubgroup A).cochainClass n z hz =
      (TopRep.gradedResolutionContraction (ofDiscreteModule_isSmoothDiscrete ℤ V.toSubgroup A)
        ).gradedCohomologyClass _ hzg hzinv hdzg := by
    rw [TopRep.gradedCohomologyClass_eq_degreeCast_cochainClass _ rfl z hz _ rfl,
      ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply]
  -- The pair is the identity of `A`, the restriction along `V.subgroupOf U ≃ V`.
  let ψ : V.toSubgroup.subgroupOf U.toSubgroup →ₜ* V.toSubgroup :=
    ⟨Subgroup.subgroupOfEquivOfLe hVU, Subgroup.continuous_subgroupOfEquivOfLe hVU⟩
  -- Restricting `ofDiscreteModule ℤ V A` along `ψ` is by definition the discrete module `A` of
  -- `V.subgroupOf U` acting through `ψ`, so the identity is a morphism between them.
  let g : TopRep.res (ψ : _ →* V.toSubgroup) (ofDiscreteModule ℤ V.toSubgroup A) ⟶
      ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A := 𝟙 _
  rw [hx, ContinuousCohomology.map_congr_of_hom_apply
    (φ := (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom) (ψ := ψ)
    (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (ofDiscreteModulePair (M := A) (N := A) _ LinearMap.id fun _ _ ↦ rfl)
    g (fun a ↦ ofDiscreteModulePair_hom_apply (M := A) (N := A) _ LinearMap.id _ a) n,
    TopRep.map_gradedResolutionContraction_gradedCohomologyClass _ _
      (ofDiscreteModule_isSmoothDiscrete ℤ _ A)]
  congr 1
  exact smoothGradedResolutionResMap_hom_hom_apply
    (Subgroup.subgroupOfEquivOfLe hVU : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
    (Subgroup.continuous_subgroupOfEquivOfLe hVU) (SmoothDiscreteTopRep.of ℤ V.toSubgroup A) _

omit [U.toSubgroup.FiniteIndex] in
/-- The twisted product from `V.subgroupOf U` to `U` of the diagonal tensor of the restriction of a
cocycle `z` of `V` is the Evens norm of the pullback of the class of `z` along
`V.subgroupOf U ≃ V`. -/
private theorem coeffMap_smoothTensorInducedMulHom_smoothTensorInducedDiagonalClass
    [Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)]
    {n : ℕ} (z : (TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).X n)
    (hz :
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).d n (n + 1)).hom z = 0)
    {zr : (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A).gradedResolutionModule}
    (hzr : zr ∈
      (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A).gradedResolutionPiece n)
    (hzrinv : ∀ v, (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup)
      A).gradedResolutionTopRep.ρ v zr = zr)
    (hdzr : (ofDiscreteModule ℤ (V.toSubgroup.subgroupOf U.toSubgroup)
      A).gradedResolutionDifferential zr = 0)
    (hzrz : zr = (smoothGradedResolutionResMap
      (Subgroup.subgroupOfEquivOfLe hVU : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
      (Subgroup.continuous_subgroupOfEquivOfLe hVU)
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).hom.hom
        ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z)) :
    (continuousCohomologyFunctor _ _
        (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n)).map
            (smoothTensorInducedMulHom.{0, u, 0} (V.toSubgroup.subgroupOf U.toSubgroup)
                (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen') A t).hom
        (smoothTensorInducedDiagonalClass.{0, u, u} (V.toSubgroup.subgroupOf U.toSubgroup)
          (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen') t
          (SmoothDiscreteTopRep.of ℤ (V.toSubgroup.subgroupOf U.toSubgroup) A) hA zr hzr hzrinv
          hdzr) =
      (⟨V.toSubgroup.subgroupOf U.toSubgroup,
        U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩ :
          OpenSubgroup U.toSubgroup).evensNormCharTwo A hA
        (_root_.ContinuousCohomology.resMap
          (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
          (ofDiscreteModulePair (M := A) (N := A) _ LinearMap.id fun _ _ ↦ rfl) n
          ((ofDiscreteModule ℤ V.toSubgroup A).cochainClass n z hz)) :=
  (evensNormCharTwo_gradedCohomologyClass ⟨V.toSubgroup.subgroupOf U.toSubgroup,
    U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩ A hA t hzr hzrinv hdzr).symm.trans
    (congrArg _ (gradedCohomologyClass_eq_map A hVU z hz _ _ _ hzrz))

variable [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]
  [Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)]
  [LinearOrder (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)]

/-- The outer half of transitivity: let `y` be the image under the comparison of the diagonal
tensor of the restriction `zr` of a cocycle `z` of `V`, a cocycle of the total resolution of the
intermediate coefficients `Ind⊗_V^U A`. Multiplying its coefficients along `t` and then taking the
norm from `U` to `G` gives `N_U^G (N_V^U x)` for the pullback `x` of the class of `z`. -/
private theorem coeffMap_smoothTensorInducedDiagonalClass_smoothTensorInducedMulHom
    (s : U.toSubgroup.LeftTransversal) {n : ℕ}
    (z : (TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).X n)
    (hz :
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).d n (n + 1)).hom z = 0)
    {zr : (smoothResSubgroupOf hVU
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionModule}
    (hzr : zr ∈ (smoothResSubgroupOf hVU
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionPiece n)
    (hzrinv : ∀ v, (smoothResSubgroupOf hVU
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionTopRep.ρ v zr = zr)
    (hdzr : (smoothResSubgroupOf hVU
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionDifferential zr = 0)
    (hzrz : zr = (smoothGradedResolutionResMap
      (Subgroup.subgroupOfEquivOfLe hVU : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
      (Subgroup.continuous_subgroupOfEquivOfLe hVU)
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).hom.hom
        ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z))
    {y : (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionModule}
    (hy : y ∈ (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionPiece
        (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n : ℕ))
    (hyinv : ∀ g, (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionTopRep.ρ g y = y)
    (hdy : (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionDifferential y = 0)
    (hyz : y = (smoothTensorInducedGradedResolutionComparison
      (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
      t (smoothResSubgroupOf hVU (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)) hA).hom.hom
        (PiTensorProduct.tprod ℤ fun _ ↦ zr)) :
    (continuousCohomologyFunctor _ _
        (Fintype.card (G ⧸ U.toSubgroup) *
            (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n))).map
                (smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' A s).hom
        ((continuousCohomologyFunctor _ _
            (Fintype.card (G ⧸ U.toSubgroup) *
                (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n))).map
                    ((smoothTensorInductionFunctor ℤ G U.toSubgroup U.isOpen' s).map
                        (innerMulHom A hVU t)).hom
          (smoothTensorInducedDiagonalClass.{0, u, u} U.toSubgroup U.isOpen' s
            (smoothTensorInducedSubgroupOf hVU t V.isOpen'
              (SmoothDiscreteTopRep.of ℤ V.toSubgroup A))
            (smoothTensorInducedSubgroupOf_add_self hVU t V.isOpen' _ hA) y hy hyinv hdy)) =
      U.evensNormCharTwo A hA ((⟨V.toSubgroup.subgroupOf U.toSubgroup,
        U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩ :
          OpenSubgroup U.toSubgroup).evensNormCharTwo A hA
        (_root_.ContinuousCohomology.resMap
          (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
          (ofDiscreteModulePair (M := A) (N := A) _ LinearMap.id fun _ _ ↦ rfl) n
          ((ofDiscreteModule ℤ V.toSubgroup A).cochainClass n z hz))) := by
  have hdy' := (TopRep.gradedResolutionTopRepDifferential_apply _ _).trans hdy
  -- Multiply the intermediate coefficients inside the outer norm, which is then `N_U^G`.
  refine (congrArg _ (Subgroup.coeffMap_smoothTensorInducedDiagonalClass U.toSubgroup U.isOpen' s
    (innerMulHom A hVU t) _ hA hy hyinv hdy)).trans ?_
  refine (evensNormCharTwo_gradedCohomologyClass U A hA s _ _ _).symm.trans
    (congrArg (U.evensNormCharTwo A hA) ?_)
  -- The class of the multiplied cocycle is the norm from `V.subgroupOf U` of the restriction.
  refine (TopRep.map_gradedResolutionContraction_gradedCohomologyClass
    (X := (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj)
    (Y := ofDiscreteModule ℤ U.toSubgroup A) (ContinuousMonoidHom.id _)
    (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).property
    (ofDiscreteModule_isSmoothDiscrete ℤ U.toSubgroup A)
    (innerMulHom A hVU t).hom hy hyinv hdy').symm.trans ?_
  have hc := gradedCohomologyClass_smoothTensorInducedGradedResolutionComparison
    (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
    t (smoothResSubgroupOf hVU (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)) hA hzr hzrinv hdzr hy
      hyinv (TopRep.gradedResolutionTopRepDifferential_apply _ _ |>.trans hdy) hyz
  refine (congrArg _ hc).trans ?_
  -- The witnesses about `zr` are stated over `smoothResSubgroupOf`, whose underlying object is by
  -- definition `ofDiscreteModule ℤ (V.subgroupOf U) A`, as the next lemma expects.
  exact (ConcreteCategory.congr_hom (continuousCohomologyFunctor_map _ _) _).symm.trans
    (coeffMap_smoothTensorInducedMulHom_smoothTensorInducedDiagonalClass A hA hVU t z hz hzr
      hzrinv hdzr hzrz)

/-- The inner half of transitivity: by transitivity of the norm of a cocycle and compatibility of
Evens's twisted multiplication with transitivity, the norm from `V` to `G` of the class of `z` is
the norm from `U` to `G` of `y`, with its coefficients multiplied along `t` and then along `s`,
after transporting the degree. -/
private theorem evensNormCharTwo_cochainClass_eq_degreeCast [V.toSubgroup.FiniteIndex]
    [Fintype (G ⧸ V.toSubgroup)] (s : U.toSubgroup.LeftTransversal) {n : ℕ}
    (z : (TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).X n)
    (hz :
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ V.toSubgroup A)).d n (n + 1)).hom z = 0)
    {y : (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionModule}
    (hy : y ∈ (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionPiece
        (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n : ℕ))
    (hyinv : ∀ g, (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionTopRep.ρ g y = y)
    (hdy : (smoothTensorInducedSubgroupOf hVU t V.isOpen'
      (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).obj.gradedResolutionDifferential y = 0)
    (hyz : y = (smoothTensorInducedGradedResolutionComparison
      (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
      t (smoothResSubgroupOf hVU (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)) hA).hom.hom
        (PiTensorProduct.tprod ℤ fun _ ↦ (smoothGradedResolutionResMap
          (Subgroup.subgroupOfEquivOfLe hVU : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
          (Subgroup.continuous_subgroupOfEquivOfLe hVU)
          (SmoothDiscreteTopRep.of ℤ V.toSubgroup A)).hom.hom
            ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z))) :
    V.evensNormCharTwo A hA ((ofDiscreteModule ℤ V.toSubgroup A).cochainClass n z hz) =
      (ContinuousCohomology.degreeCast (ofDiscreteModule ℤ G A) (by
        rw [Fintype.card_congr (Subgroup.quotientEquivProdOfLE hVU), Fintype.card_prod,
          mul_assoc])).hom
      ((continuousCohomologyFunctor _ _
          (Fintype.card (G ⧸ U.toSubgroup) *
              (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n))).map
                  (smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' A s).hom
        ((continuousCohomologyFunctor _ _
            (Fintype.card (G ⧸ U.toSubgroup) *
                (Fintype.card (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) * n))).map
                    ((smoothTensorInductionFunctor ℤ G U.toSubgroup U.isOpen' s).map
                        (innerMulHom A hVU t)).hom
          (smoothTensorInducedDiagonalClass.{0, u, u} U.toSubgroup U.isOpen' s
            (smoothTensorInducedSubgroupOf hVU t V.isOpen'
              (SmoothDiscreteTopRep.of ℤ V.toSubgroup A))
            (smoothTensorInducedSubgroupOf_add_self hVU t V.isOpen' _ hA) y hy hyinv hdy))) := by
  have hdzg : (ofDiscreteModule ℤ V.toSubgroup A).gradedResolutionDifferential
      ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z) = 0 := by
    rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz, map_zero]
  rw [evensNormCharTwo_cochainClass V A hA (Subgroup.compositeLeftTransversal hVU s t),
    coeffMap_smoothTensorInducedMulHom_transitivity A hVU t s]
  refine (ConcreteCategory.comp_apply _ _ _).trans ((ConcreteCategory.comp_apply _ _ _).trans ?_)
  -- Transitivity of the norm of a cocycle, along `Ind⊗_U^G Ind⊗_V^U A ≅ Ind⊗_V^G A`.
  refine (congrArg _ (congrArg _ (coeffMap_smoothTensorInducedDiagonalClass_transitivity hVU s t
    U.isOpen' V.isOpen' (SmoothDiscreteTopRep.of ℤ V.toSubgroup A) hA
    ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_mem n z)
    ((ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_invariant n z) hdzg hy hyinv hdy
    hyz))).trans ?_
  -- Move the degree transport past the two coefficient maps.
  exact (congrArg _ (ContinuousCohomology.degreeCast_naturality_apply
    (fun n ↦ (continuousCohomologyFunctor _ _ n).map _) _ _)).trans
    (ContinuousCohomology.degreeCast_naturality_apply
        (fun n ↦ (continuousCohomologyFunctor _ _ n).map _) _ _)

end Normalization

variable (hVU : V ≤ U)
  [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]
  [V.toSubgroup.FiniteIndex] [CompactSpace V.toSubgroup] [Fintype (G ⧸ V.toSubgroup)]
  [CompactSpace (V.toSubgroup.subgroupOf U.toSubgroup)]
  [Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)]

/-- **Transitivity of the Evens norm in characteristic two.** Let `V ≤ U` be compact open
subgroups of finite index in `G`, regard `V` as the open subgroup `V.subgroupOf U` of `U`, and let
`A` be a discrete commutative `G`-ring in which `2 = 0`. For `x ∈ Hⁿ(V, A)`, the norm from `V` to
`G` of `x` is the norm from `U` to `G` of the norm from `V.subgroupOf U` to `U` of the pullback of
`x` along `V.subgroupOf U ≃ V`: `N_V^G x = N_U^G (N_V^U x)`, after transporting the degree
`[G : U] ([U : V] n)` to `[G : V] n`. -/
theorem evensNormCharTwo_trans {n : ℕ}
    (x : continuousCohomology n (ofDiscreteModule ℤ V.toSubgroup A)) :
    V.evensNormCharTwo A hA x =
      (ContinuousCohomology.degreeCast (ofDiscreteModule ℤ G A) (by
        rw [Fintype.card_congr (Subgroup.quotientEquivProdOfLE (OpenSubgroup.toSubgroup_le.2 hVU)),
          Fintype.card_prod, mul_assoc])).hom
        (U.evensNormCharTwo A hA ((⟨V.toSubgroup.subgroupOf U.toSubgroup,
          U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩ :
            OpenSubgroup U.toSubgroup).evensNormCharTwo A hA
          (_root_.ContinuousCohomology.resMap (Subgroup.subgroupOfContinuousMulEquivOfLe
            (OpenSubgroup.toSubgroup_le.2 hVU)).toContinuousMonoidHom
            (ofDiscreteModulePair (M := A) (N := A) _ LinearMap.id fun _ _ ↦ rfl) n x))) := by
  -- Restrict a cocycle `z` representing `x` to `V.subgroupOf U`; the norm `y` of the restriction
  -- on the total resolution of `Ind⊗_V^U A` computes both sides, by the lemmas above.
  have hVU' : V.toSubgroup ≤ U.toSubgroup := OpenSubgroup.toSubgroup_le.2 hVU
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  let s : U.toSubgroup.LeftTransversal := default
  let t : (V.toSubgroup.subgroupOf U.toSubgroup).LeftTransversal := default
  let : LinearOrder (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup) :=
    LinearOrder.lift' _ (Fintype.equivFin _).injective
  let B := SmoothDiscreteTopRep.of ℤ V.toSubgroup A
  let zg := (ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution n z
  have hzg : zg ∈ B.obj.gradedResolutionPiece n :=
    (ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_mem n z
  have hzinv : ∀ v, B.obj.gradedResolutionTopRep.ρ v zg = zg :=
    (ofDiscreteModule ℤ V.toSubgroup A).cochainToGradedResolution_invariant n z
  have hdzg : (ofDiscreteModule ℤ V.toSubgroup A).gradedResolutionDifferential zg = 0 := by
    rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz, map_zero]
  let ρ := smoothGradedResolutionResMap
    (Subgroup.subgroupOfEquivOfLe hVU' : V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup)
    (Subgroup.continuous_subgroupOfEquivOfLe hVU') B
  let B' := smoothResSubgroupOf hVU' B
  have hzr : ρ.hom.hom zg ∈ B'.obj.gradedResolutionPiece n :=
    (smoothGradedResolutionResMap_hom_hom_apply _
      (Subgroup.continuous_subgroupOfEquivOfLe hVU') B zg).symm ▸
      TopRep.gradedResolutionMap_mem_piece _ _ hzg
  have hzrinv : ∀ v, B'.obj.gradedResolutionTopRep.ρ v (ρ.hom.hom zg) = ρ.hom.hom zg :=
    fun v ↦ (congrArg _ (smoothGradedResolutionResMap_hom_hom_apply _
      (Subgroup.continuous_subgroupOfEquivOfLe hVU') B zg)).trans <|
      (TopRep.gradedResolutionTopRep_ρ_apply _ _ _).trans <|
        (TopRep.gradedResolutionMap_invariant _ _ (fun g ↦
          (TopRep.gradedResolutionTopRep_ρ_apply _ _ _).symm.trans (hzinv g)) v).trans
          (smoothGradedResolutionResMap_hom_hom_apply _
            (Subgroup.continuous_subgroupOfEquivOfLe hVU') B zg).symm
  have hdzr : B'.obj.gradedResolutionDifferential (ρ.hom.hom zg) = 0 :=
    (smoothGradedResolutionResMap_differential _
      (Subgroup.continuous_subgroupOfEquivOfLe hVU') B zg).symm.trans
      ((congrArg ρ.hom.hom hdzg).trans (map_zero _))
  have hy := smoothTensorInducedGradedResolutionComparison_tprod_const_mem_gradedResolutionPiece
    (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
    t B' hA hzr
  have hyinv := gradedResolutionTopRep_ρ_smoothTensorInducedGradedResolutionComparison_tprod_const
    (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
    t B' hA hzrinv
  have hdy :=
    gradedResolutionTopRepDifferential_smoothTensorInducedGradedResolutionComparison_eq_zero
    (V.toSubgroup.subgroupOf U.toSubgroup) (U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen')
    t B' hA hdzr
  rw [evensNormCharTwo_cochainClass_eq_degreeCast A hA hVU' t s z hz hy hyinv
    ((TopRep.gradedResolutionTopRepDifferential_apply _ _).symm.trans hdy) rfl]
  exact congrArg _ (coeffMap_smoothTensorInducedDiagonalClass_smoothTensorInducedMulHom A hA hVU' t
    s z hz hzr hzrinv hdzr rfl hy hyinv _ rfl)

end CharTwo

section TrivialF2

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-- The ring isomorphism between the carriers of the trivial `𝔽₂` objects of `H` and of `K`. -/
private noncomputable def trivialF2RingHom (H K : Type u) [Monoid H] [Monoid K] :
    (trivialF2 H).V →+* (trivialF2 K).V :=
  (trivialF2RingEquiv K).symm.toRingHom.comp (trivialF2RingEquiv H).toRingHom

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `trivialF2RingHom` preserves the underlying element of `𝔽₂`. -/
private theorem trivialF2Equiv_trivialF2RingHom (H K : Type u) [Monoid H] [Monoid K]
    (b : (trivialF2 H).V) : trivialF2Equiv K (trivialF2RingHom H K b) = trivialF2Equiv H b := by
  rw [← coe_trivialF2RingEquiv, ← coe_trivialF2RingEquiv]
  exact (trivialF2RingEquiv K).apply_symm_apply _

omit [IsTopologicalGroup G] in
/-- `trivialF2RingHom` is equivariant for the trivial actions of `U`. -/
private theorem trivialF2RingHom_smul (U : OpenSubgroup G) (u : U.toSubgroup)
    (a : (trivialF2 G).V) :
    trivialF2RingHom G U.toSubgroup (u • a) = u • trivialF2RingHom G U.toSubgroup a := by
  simp only [Subgroup.smul_def, TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]

/-- Over `U`, the identification of the coefficients `(trivialF2 G).V` with `trivialF2 U` is the
change of coefficient ring along `trivialF2RingHom`, followed by the identification of
`(trivialF2 U).V` with `trivialF2 U`. -/
private theorem eqToHom_ofDiscreteModule_subgroup_trivialF2 (U : OpenSubgroup G) (k : ℕ) :
    eqToHom (congrArg (continuousCohomology k)
      (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup)) =
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id U.toSubgroup)
        (ofDiscreteModulePair ((ContinuousMonoidHom.id U.toSubgroup :
          U.toSubgroup →ₜ* U.toSubgroup) : U.toSubgroup →* U.toSubgroup)
          (trivialF2RingHom G U.toSubgroup).toAddMonoidHom.toIntLinearMap
          (trivialF2RingHom_smul U)) k ≫
      eqToHom (congrArg (continuousCohomology k) (ofDiscreteModule_trivialF2 U.toSubgroup)) := by
  rw [← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup),
    ← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_trivialF2 U.toSubgroup),
    continuousCohomologyFunctor_map, continuousCohomologyFunctor_map]
  refine Eq.trans ?_ (_root_.ContinuousCohomology.resMap_comp
      (ContinuousMonoidHom.id U.toSubgroup) (ContinuousMonoidHom.id U.toSubgroup) _ _ k)
  refine ContinuousCohomology.map_congr_of_hom_apply (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _
    (fun a ↦ ?_) k
  -- Both coefficient maps preserve the underlying element of `𝔽₂`. The composite is applied
  -- to `a` only up to the definitional equality `TopRep.res (id) X = X`, so `rw` and `simp`
  -- cannot rewrite inside it; each step is matched by unification instead.
  apply (trivialF2Equiv U.toSubgroup).injective
  have hp := ofDiscreteModulePair_hom_apply ((ContinuousMonoidHom.id U.toSubgroup :
    U.toSubgroup →ₜ* U.toSubgroup) : U.toSubgroup →* U.toSubgroup)
    (trivialF2RingHom G U.toSubgroup).toAddMonoidHom.toIntLinearMap
    (fun u a ↦ trivialF2RingHom_smul U u a) a
  refine (trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup a).trans ?_
  refine Eq.trans ?_ (congrArg (trivialF2Equiv U.toSubgroup) (TopRep.comp_apply _ _ a)).symm
  refine Eq.trans ?_ (congrArg (trivialF2Equiv U.toSubgroup)
    (eqToHom_ofDiscreteModule_trivialF2_apply U.toSubgroup _)).symm
  exact (trivialF2Equiv_trivialF2RingHom G U.toSubgroup a).symm.trans
    (congrArg (trivialF2Equiv U.toSubgroup) hp).symm

/-- Pulling back along `V.subgroupOf U ≃ V` by the identity of `(trivialF2 G).V` and then changing
the coefficient ring to `(trivialF2 U).V` is the pullback with trivial `𝔽₂` coefficients, read
through the identifications of the coefficient objects with the trivial `𝔽₂` objects. -/
private theorem map_comp_map_comp_eqToHom (hVU : V.toSubgroup ≤ U.toSubgroup) (n : ℕ) :
    _root_.ContinuousCohomology.resMap
        (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
        (ofDiscreteModulePair (M := (trivialF2 G).V) (N := (trivialF2 G).V) _ LinearMap.id
          fun _ _ ↦ rfl) n ≫
      _root_.ContinuousCohomology.resMap
        (ContinuousMonoidHom.id (V.toSubgroup.subgroupOf U.toSubgroup))
        (ofDiscreteModulePair ((ContinuousMonoidHom.id (V.toSubgroup.subgroupOf U.toSubgroup) :
          V.toSubgroup.subgroupOf U.toSubgroup →ₜ* V.toSubgroup.subgroupOf U.toSubgroup) :
            V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup.subgroupOf U.toSubgroup)
          (trivialF2RingHom G U.toSubgroup).toAddMonoidHom.toIntLinearMap
          fun v a ↦ trivialF2RingHom_smul U v a) n ≫
      eqToHom (congrArg (continuousCohomology n)
        (ofDiscreteModule_subgroup_trivialF2 U.toSubgroup (V.toSubgroup.subgroupOf U.toSubgroup))) =
      eqToHom (congrArg (continuousCohomology n)
        (ofDiscreteModule_subgroup_trivialF2 G V.toSubgroup)) ≫
        trivialF2Map (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom n := by
  rw [← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_subgroup_trivialF2 G V.toSubgroup),
    ← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_subgroup_trivialF2 U.toSubgroup
      (V.toSubgroup.subgroupOf U.toSubgroup)), trivialF2Map_def,
    continuousCohomologyFunctor_map, continuousCohomologyFunctor_map]
  refine (congrArg (_ ≫ ·) (_root_.ContinuousCohomology.resMap_comp
    (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _) _ _ n).symm).trans
    ((_root_.ContinuousCohomology.resMap_comp _ _ _ _ n).symm.trans ?_)
  refine Eq.trans ?_
      (_root_.ContinuousCohomology.resMap_comp (ContinuousMonoidHom.id V.toSubgroup) _ _ _ n)
  refine ContinuousCohomology.map_congr_of_hom_apply (ContinuousMonoidHom.ext fun _ ↦ rfl) _ _
    (fun a ↦ ?_) n
  -- All coefficient maps preserve the underlying element of `𝔽₂`. As above, the steps are
  -- matched by unification, since the composite is only type-correct up to definitional unfolding.
  apply (trivialF2Equiv (V.toSubgroup.subgroupOf U.toSubgroup)).injective
  have hp (b : (trivialF2 G).V) := ofDiscreteModulePair_hom_apply
    ((ContinuousMonoidHom.id (V.toSubgroup.subgroupOf U.toSubgroup) :
      V.toSubgroup.subgroupOf U.toSubgroup →ₜ* V.toSubgroup.subgroupOf U.toSubgroup) :
        V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup.subgroupOf U.toSubgroup)
    (trivialF2RingHom G U.toSubgroup).toAddMonoidHom.toIntLinearMap
    (fun v a ↦ trivialF2RingHom_smul U v a) b
  have hid (b : (trivialF2 G).V) := ofDiscreteModulePair_hom_apply
    ((Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom :
      V.toSubgroup.subgroupOf U.toSubgroup →* V.toSubgroup) (LinearMap.id (R := ℤ))
    (fun _ _ ↦ rfl) b
  refine Eq.trans ?_ (congrArg (trivialF2Equiv _) (TopRep.comp_apply _ _ _)).symm
  refine Eq.trans ?_ (congrArg (trivialF2Equiv _) (TopRep.eqToHom_hom_apply _ _)).symm
  refine Eq.trans ?_ (trivialF2Equiv_cast _ _ _).symm
  refine Eq.trans ?_
    (trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 G V.toSubgroup a).symm
  refine (congrArg (trivialF2Equiv _) (TopRep.comp_apply _ _ _)).trans ?_
  refine (congrArg (trivialF2Equiv _) (TopRep.comp_apply _ _ _)).trans ?_
  refine (trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 U.toSubgroup
    (V.toSubgroup.subgroupOf U.toSubgroup) _).trans ?_
  exact (congrArg (trivialF2Equiv U.toSubgroup) (hp _)).trans
    ((trivialF2Equiv_trivialF2RingHom G U.toSubgroup _).trans
      (congrArg (trivialF2Equiv G) (hid a)))

variable (hVU : V ≤ U)
  [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)]
  [V.toSubgroup.FiniteIndex] [CompactSpace V.toSubgroup] [Fintype (G ⧸ V.toSubgroup)]
  [CompactSpace (V.toSubgroup.subgroupOf U.toSubgroup)]
  [Fintype (U.toSubgroup ⧸ V.toSubgroup.subgroupOf U.toSubgroup)]

/-- **Transitivity of the Evens norm.** Let `V ≤ U` be compact open subgroups of finite index in
`G`, and regard `V` as the open subgroup `V.subgroupOf U` of `U`. For `x ∈ Hⁿ(V, 𝔽₂)`, the norm
from `V` to `G` of `x` is the norm from `U` to `G` of the norm from `V.subgroupOf U` to `U` of the
pullback of `x` along `V.subgroupOf U ≃ V`: `N_V^G x = N_U^G (N_V^U x)`, after transporting the
degree `[G : U] ([U : V] n)` to `[G : V] n`. -/
theorem evensNorm_trans {n : ℕ} (x : continuousCohomology n (trivialF2 V.toSubgroup)) :
    V.evensNorm x =
      (ContinuousCohomology.degreeCast (trivialF2 G) (by
        rw [Fintype.card_congr (Subgroup.quotientEquivProdOfLE (OpenSubgroup.toSubgroup_le.2 hVU)),
          Fintype.card_prod, mul_assoc])).hom
        (U.evensNorm ((⟨V.toSubgroup.subgroupOf U.toSubgroup,
          U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩ :
            OpenSubgroup U.toSubgroup).evensNorm
          (trivialF2Map (Subgroup.subgroupOfContinuousMulEquivOfLe
            (OpenSubgroup.toSubgroup_le.2 hVU)).toContinuousMonoidHom n x))) := by
  let V' : OpenSubgroup U.toSubgroup :=
    ⟨V.toSubgroup.subgroupOf U.toSubgroup, U.toSubgroup.subgroupOf_isOpen V.toSubgroup V.isOpen'⟩
  -- Read `x` with coefficients in the ring `(trivialF2 G).V`. There the `𝔽₂` norms of `V` and `U`
  -- are characteristic-two norms, and the characteristic-two transitivity applies.
  obtain ⟨x, rfl⟩ : ∃ x', eqToHom (congrArg (continuousCohomology n)
      (ofDiscreteModule_subgroup_trivialF2 G V.toSubgroup)) x' = x :=
    ⟨eqToHom (congrArg (continuousCohomology n)
      (ofDiscreteModule_subgroup_trivialF2 G V.toSubgroup)).symm x, by
      rw [← ConcreteCategory.comp_apply, eqToHom_trans, eqToHom_refl, ConcreteCategory.id_apply]⟩
  rw [← evensNormCharTwo_eq_evensNorm, evensNormCharTwo_trans (trivialF2 G).V
    (trivialF2_add_self G) hVU,
    ← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_trivialF2 G),
    ContinuousCohomology.degreeCast_naturality_apply
        (fun n ↦ (continuousCohomologyFunctor _ _ n).map _),
    ContinuousCohomology.coeffMap_eqToHom, evensNormCharTwo_eq_evensNorm]
  congr 2
  -- The inner norm is over `U`, whose trivial coefficient ring is `(trivialF2 U).V`: change the
  -- coefficient ring along `trivialF2RingHom`, which commutes with the characteristic-two norm.
  have hN := map_evensNormCharTwo (U := V') (V := V') (ContinuousMonoidHom.id U.toSubgroup)
    (ContinuousMonoidHom.id V'.toSubgroup) (fun _ ↦ rfl) (e := Equiv.refl _) (fun _ ↦ rfl)
    (trivialF2 G).V (trivialF2_add_self G) (trivialF2 U.toSubgroup).V
    (trivialF2_add_self U.toSubgroup) (trivialF2RingHom_smul U) (n := n)
  rw [eqToHom_ofDiscreteModule_subgroup_trivialF2 U, ConcreteCategory.comp_apply, hN,
    ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply,
    evensNormCharTwo_eq_evensNorm]
  have h := ConcreteCategory.congr_hom
    (map_comp_map_comp_eqToHom (OpenSubgroup.toSubgroup_le.2 hVU) n) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact congrArg _ h

end TrivialF2

end OpenSubgroup

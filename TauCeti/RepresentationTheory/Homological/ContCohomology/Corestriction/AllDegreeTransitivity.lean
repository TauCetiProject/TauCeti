/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Transitivity of all-degree corestriction

For open subgroups `V ≤ U ≤ G` of finite index, corestriction on canonical continuous cohomology
is transitive in every degree:

```text
cor_V^G = cor_U^G ∘ cor_V^U.
```

The relative map `corestrictionLe` first transports cohomology from `V` to its copy
`V.subgroupOf U` inside `U`, then applies corestriction there. Transitivity gives all-degree
corestriction coherent transfer maps along subgroup towers: a transfer may be assembled through
intermediate open subgroups without depending on how the inclusion is factored.

## Main definitions

* `TauCeti.ContinuousCohomology.subgroupOfMap`: transport from a subgroup to its canonical copy
  inside an intermediate subgroup.
* `TauCeti.ContinuousCohomology.corestrictionLe`: all-degree corestriction along an inclusion.

## Main results

* `TauCeti.ContinuousCohomology.shapiroMap_trans`: transitivity of the Shapiro map.
* `TauCeti.ContinuousCohomology.corestriction_trans`: transitivity of corestriction in every
  degree.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

universe u

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section SubgroupOfMap

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

/-- Transport continuous cohomology from a subgroup `V` to its canonical copy
`V.subgroupOf U` inside a larger subgroup `U`. -/
noncomputable def subgroupOfMap (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ V M) ⟶
      continuousCohomology n (ofDiscreteModule ℤ (V.subgroupOf U) M) :=
  _root_.ContinuousCohomology.resMap
    (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
    (ofDiscreteModulePair
      (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →* V)
      (LinearMap.id : M →ₗ[ℤ] M) (Subgroup.subgroupOfContinuousMulEquivOfLe_smul hVU)) n

/-- The defining equation for transport to the canonical copy `V.subgroupOf U`. -/
theorem subgroupOfMap_def (n : ℕ) :
    subgroupOfMap U V hVU M n =
      _root_.ContinuousCohomology.resMap
        (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
        (ofDiscreteModulePair
          (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →* V)
          (LinearMap.id : M →ₗ[ℤ] M) (Subgroup.subgroupOfContinuousMulEquivOfLe_smul hVU)) n := by
  rfl

end SubgroupOfMap

section CorestrictionLe

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **All-degree corestriction along an inclusion** `V ≤ U`: transport the cohomology of `V` to
its canonical copy `V.subgroupOf U`, then apply corestriction inside `U`. The intermediate subgroup
`U` need only be closed in the compact group `G`; the lower subgroup is required to be open in
`U` and of finite index there. -/
noncomputable def corestrictionLe (hU : IsClosed (U : Set G))
    [(V.subgroupOf U).FiniteIndex]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ V M) ⟶
      continuousCohomology n (ofDiscreteModule ℤ U M) := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  exact subgroupOfMap U V hVU M n ≫
    corestriction (G := U) (V.subgroupOf U) M hV n

/-- The defining equation for relative corestriction: transport to `V.subgroupOf U`, then apply
corestriction inside `U`. -/
theorem corestrictionLe_def (hU : IsClosed (U : Set G))
    [(V.subgroupOf U).FiniteIndex]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (n : ℕ) :
    letI : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
    corestrictionLe U V hVU M hU hV n =
      subgroupOfMap U V hVU M n ≫
        corestriction (G := U) (V.subgroupOf U) M hV n := by
  rfl

end CorestrictionLe

section TraceSmul

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (M : Type u) [AddCommGroup M] [DistribMulAction G M]

private theorem traceIntLinearMap_smul [(V.subgroupOf U).FiniteIndex]
    (u : U) (φ : DiscreteCoind U (V.subgroupOf U) M) :
    (DiscreteCoind.trace U (V.subgroupOf U) M).toIntLinearMap (u • φ) =
      u • (DiscreteCoind.trace U (V.subgroupOf U) M).toIntLinearMap φ := by
  exact _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) M) u φ

end TraceSmul

section TransEquiv

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [DistribMulAction G M]

private theorem trace_transEquiv_symm
    [U.FiniteIndex] [(V.subgroupOf U).FiniteIndex]
    (f : DiscreteCoind G V M) :
    haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
    let e := DiscreteCoind.transEquiv (A := M) (U := U) (V := V.subgroupOf U) (W := V)
      (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
      isClosed_closure.isCompact
    DiscreteCoind.trace G V M f =
      DiscreteCoind.trace G U M
        (DiscreteCoind.map (DiscreteCoind.trace U (V.subgroupOf U) M).toIntLinearMap
          (traceIntLinearMap_smul U V M)
          (e.symm f)) := by
  let _ : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
  let e := Subgroup.quotientEquivProdOfLE' hVU Quotient.out Quotient.out_eq
  let c := DiscreteCoind.transEquiv (A := M) (U := U) (V := V.subgroupOf U) (W := V)
    (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
    isClosed_closure.isCompact
  dsimp only
  -- Reindex the direct trace by `(G ⧸ U) × (U ⧸ V)` and compare its summands with the
  -- corresponding outer and inner traces.
  rw [DiscreteCoind.trace_eq_sum_transversal
    (Subgroup.compositeTransversal G U V hVU Quotient.out Quotient.out_eq Quotient.out)
    (Subgroup.compositeTransversal_spec G U V hVU Quotient.out Quotient.out_eq
      Quotient.out Quotient.out_eq), DiscreteCoind.trace_apply, ← e.symm.sum_comp,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [DiscreteCoind.map_apply]
  -- `DiscreteCoind.map` leaves the outer action folded into its function coercion.
  change _ = a.out • DiscreteCoind.trace U (V.subgroupOf U) M (c.symm f a.out⁻¹)
  rw [DiscreteCoind.trace_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Subgroup.compositeTransversal_apply, e, e.apply_symm_apply, mul_smul,
    c, DiscreteCoind.transEquiv_symm_apply, Subgroup.smul_def]
  congr 2
  rw [mul_inv_rev]
  rfl

/-- The transitivity equivalence `Coind_V^G M ≃ Coind_U^G (Coind_{V ⊓ U}^U M)` of coinduced
modules, shared by the helpers of `shapiroMap_trans`. -/
private noncomputable def shapiroTransEquiv :=
  DiscreteCoind.transEquiv (A := M) (U := U) (V := V.subgroupOf U) (W := V)
    (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
    isClosed_closure.isCompact

/-- The compatible pair of the identity of `G` and the inverse of the transitivity
equivalence. -/
private noncomputable def shapiroTransPair :
    TopRep.res (ContinuousMonoidHom.id G : G →* G) (ofDiscreteModule ℤ G (DiscreteCoind G V M)) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) M)) :=
  ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
    (shapiroTransEquiv U V hVU M).symm.toAddMonoidHom.toIntLinearMap fun g φ =>
      DiscreteCoind.transEquiv_symm_smul (Subgroup.map_subgroupOf_eq_of_le hVU)
        (Subgroup.subgroupOf_smul_eq U V M) isClosed_closure.isCompact g φ

/-- The coefficient map of the coinduction-transitivity isomorphism, in the direction
`Coind_V^G M → Coind_U^G (Coind_{V ⊓ U}^U M)`, is induced by the compatible pair of the identity of
`G` and the inverse of the transitivity equivalence. -/
private theorem coeffMap_transIso_inv_eq_map (n : ℕ) :
    let c := DiscreteCoind.transIso (A := M) (U := U) (V := V.subgroupOf U) (W := V)
      (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
      isClosed_closure.isCompact
    _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id G) (shapiroTransPair U V hVU M) n =
      (continuousCohomologyFunctor _ _ n).map c.inv := by
  intro c
  rw [continuousCohomologyFunctor_map]
  apply map_congr rfl
  apply ofDiscreteModulePair_heq_of_hom_apply rfl
  intro φ
  exact (DiscreteCoind.transIso_inv_apply
    (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
    isClosed_closure.isCompact φ).trans rfl

end TransEquiv

section ShapiroPairsEq

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

/-- The comparison of the two composites of compatible pairs in the proof of `shapiroMap_trans`
reduces to their underlying homomorphisms, because both composites have the same group
homomorphism `V.subgroupOf U → G`. -/
private theorem shapiroMap_trans_pairs_eq
    (p : TopRep.res (ContinuousMonoidHom.id G : G →* G)
      (ofDiscreteModule ℤ G (DiscreteCoind G V M)) ⟶
        ofDiscreteModule ℤ G (DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) M)))
    (pU : TopRep.res (ContinuousMonoidHom.subgroupSubtype U : U →* G)
      (ofDiscreteModule ℤ G (DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) M))) ⟶
        ofDiscreteModule ℤ U (DiscreteCoind U (V.subgroupOf U) M))
    (pVU : TopRep.res
      (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U) : V.subgroupOf U →* U)
      (ofDiscreteModule ℤ U (DiscreteCoind U (V.subgroupOf U) M)) ⟶
        ofDiscreteModule ℤ (V.subgroupOf U) M)
    (pV : TopRep.res (ContinuousMonoidHom.subgroupSubtype V : V →* G)
      (ofDiscreteModule ℤ G (DiscreteCoind G V M)) ⟶ ofDiscreteModule ℤ V M)
    (pT : TopRep.res
      ((Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom :
        V.subgroupOf U →* V) (ofDiscreteModule ℤ V M) ⟶
      ofDiscreteModule ℤ (V.subgroupOf U) M)
    (hhom : ∀ f, pVU.hom (pU.hom (p.hom f)) = pT.hom (pV.hom f)) (n : ℕ) :
    _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id G) p n ≫
        _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U) pU n ≫
          _root_.ContinuousCohomology.resMap
            (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U)) pVU n =
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype V) pV n ≫
        _root_.ContinuousCohomology.resMap
          (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom pT n := by
  let τ : V.subgroupOf U →ₜ* V :=
    (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
  rw [← _root_.ContinuousCohomology.resMap_comp]
  conv_rhs => rw [← _root_.ContinuousCohomology.resMap_comp]
  rw [← _root_.ContinuousCohomology.resMap_comp]
  let φL := (ContinuousMonoidHom.id G).comp
    ((ContinuousMonoidHom.subgroupSubtype U).comp
      (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U)))
  let φR := (ContinuousMonoidHom.subgroupSubtype V).comp τ
  have hφ : φL = φR := by
    ext x
    rfl
  let qL :=
    (TopRep.resFunctor
      ((ContinuousMonoidHom.subgroupSubtype U).comp
        (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U)) :
          V.subgroupOf U →* G)).map p ≫
      (TopRep.resFunctor
        (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U) : V.subgroupOf U →* U)).map pU ≫
        pVU
  let qR := (TopRep.resFunctor (τ : V.subgroupOf U →* V)).map pV ≫ pT
  -- Fold the two expanded composites into the local compatible-pair abbreviations.
  change _root_.ContinuousCohomology.resMap φL qL n =
    _root_.ContinuousCohomology.resMap φR qR n
  -- Composition in `TopRep` evaluates by composing the underlying homomorphisms, so `hhom`
  -- compares `qL` and `qR` elementwise.
  exact map_congr_of_hom_apply hφ qL qR hhom n

end ShapiroPairsEq

section ShapiroTrans

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

/-- The compatible pair of the inclusion `U ≤ G` and evaluation at `1` on
`Coind_U^G (Coind_{V ⊓ U}^U M)`. -/
private noncomputable def shapiroTransPairU :
    TopRep.res (ContinuousMonoidHom.subgroupSubtype U : U →* G)
      (ofDiscreteModule ℤ G (DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) M))) ⟶
        ofDiscreteModule ℤ U (DiscreteCoind U (V.subgroupOf U) M) :=
  ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype U : U →* G)
    (DiscreteCoind.eval G U (DiscreteCoind U (V.subgroupOf U) M)).toIntLinearMap
      (fun u f => by exact TauCeti.ContCohomology.eval_subgroupSubtype_smul G U _ u f)

/-- The compatible pair of the inclusion `V ⊓ U ≤ U` and evaluation at `1` on
`Coind_{V ⊓ U}^U M`. -/
private noncomputable def shapiroTransPairVU :
    TopRep.res (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U) : V.subgroupOf U →* U)
      (ofDiscreteModule ℤ U (DiscreteCoind U (V.subgroupOf U) M)) ⟶
        ofDiscreteModule ℤ (V.subgroupOf U) M :=
  ofDiscreteModulePair
    (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U) : V.subgroupOf U →* U)
    (DiscreteCoind.eval U (V.subgroupOf U) M).toIntLinearMap
      (fun v f => by
        exact TauCeti.ContCohomology.eval_subgroupSubtype_smul U (V.subgroupOf U) M v f)

/-- The compatible pair of the inclusion `V ≤ G` and evaluation at `1` on `Coind_V^G M`. -/
private noncomputable def shapiroTransPairV :
    TopRep.res (ContinuousMonoidHom.subgroupSubtype V : V →* G)
      (ofDiscreteModule ℤ G (DiscreteCoind G V M)) ⟶ ofDiscreteModule ℤ V M :=
  ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype V : V →* G)
    (DiscreteCoind.eval G V M).toIntLinearMap
      (fun v f => by exact TauCeti.ContCohomology.eval_subgroupSubtype_smul G V M v f)

/-- The compatible pair of the identification `V ⊓ U ≃ V` and the identity of `M`. -/
private noncomputable def shapiroTransPairT :
    TopRep.res
      ((Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom :
        V.subgroupOf U →* V) (ofDiscreteModule ℤ V M) ⟶
      ofDiscreteModule ℤ (V.subgroupOf U) M :=
  ofDiscreteModulePair
    ((Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom :
      V.subgroupOf U →* V)
    (LinearMap.id : M →ₗ[ℤ] M) (Subgroup.subgroupOfContinuousMulEquivOfLe_smul hVU)

/-- The five compatible pairs of `shapiroMap_trans` agree on `f : Coind_V^G M`: both sides equal
`f 1`, obtained on the left by evaluating `(shapiroTransEquiv U V hVU M).symm f` at `1 : G` and
then at `1 : U`. -/
private theorem shapiroMap_trans_hom_apply (f : DiscreteCoind G V M) :
    (shapiroTransPairVU U V M).hom ((shapiroTransPairU U V M).hom
      ((shapiroTransPair U V hVU M).hom f)) =
      (shapiroTransPairT U V hVU M).hom ((shapiroTransPairV V M).hom f) := by
  have hp_apply : (shapiroTransPair U V hVU M).hom f = (shapiroTransEquiv U V hVU M).symm f :=
    ofDiscreteModulePair_hom_apply _ _ _ f
  have hpU_apply (x : DiscreteCoind G U (DiscreteCoind U (V.subgroupOf U) M)) :
      (shapiroTransPairU U V M).hom x = x 1 :=
    (ofDiscreteModulePair_hom_apply _ _ _ x).trans (DiscreteCoind.eval_apply x)
  have hpVU_apply (x : DiscreteCoind U (V.subgroupOf U) M) :
      (shapiroTransPairVU U V M).hom x = x 1 :=
    (ofDiscreteModulePair_hom_apply _ _ _ x).trans (DiscreteCoind.eval_apply x)
  have hpV_apply (x : DiscreteCoind G V M) : (shapiroTransPairV V M).hom x = x 1 :=
    (ofDiscreteModulePair_hom_apply _ _ _ x).trans (DiscreteCoind.eval_apply x)
  have hpT_apply (x : M) : (shapiroTransPairT U V hVU M).hom x = x :=
    (ofDiscreteModulePair_hom_apply _ _ _ x).trans (LinearMap.id_apply x)
  rw [hp_apply, hpU_apply, hpVU_apply]
  -- The remaining coinduction evaluations are hidden behind function-like coercions.
  change ((shapiroTransEquiv U V hVU M).symm f (1 : G)) (1 : U) =
    (shapiroTransPairT U V hVU M).hom ((shapiroTransPairV V M).hom f)
  rw [hpV_apply, hpT_apply, shapiroTransEquiv, DiscreteCoind.transEquiv_symm_apply]
  simp

/-- **Shapiro's map is transitive.** For subgroups `V ≤ U` of a compact group `G`, the Shapiro
map of `V` followed by the transport to the copy `V.subgroupOf U` of `V` inside `U` is the
identification `Coind_V^G M ≅ Coind_U^G (Coind_{V ⊓ U}^U M)` of coinduced modules followed by the
Shapiro maps of `U` in `G` and of `V.subgroupOf U` in `U`. -/
theorem shapiroMap_trans (n : ℕ) :
    let c := DiscreteCoind.transIso (A := M) (U := U) (V := V.subgroupOf U) (W := V)
      (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
      isClosed_closure.isCompact
    (continuousCohomologyFunctor _ _ n).map c.inv ≫ shapiroMap U
        (DiscreteCoind U (V.subgroupOf U) M) n ≫
        shapiroMap (V.subgroupOf U) M n =
      shapiroMap V M n ≫ subgroupOfMap U V hVU M n := by
  dsimp only
  rw [← coeffMap_transIso_inv_eq_map U V hVU M n]
  simp only [shapiroMap_def, subgroupOfMap]
  -- Both routes are maps of compatible pairs whose underlying coefficient map evaluates an
  -- element of `Coind_V^G M` at `1`; functoriality reduces the comparison to that observation.
  -- Expose the compatible-pair maps hidden by the Shapiro and coefficient-map wrappers.
  change _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.id G) (shapiroTransPair U V hVU M)
        n ≫
        _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype U)
          (shapiroTransPairU U V M) n ≫
          _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype (V.subgroupOf U))
            (shapiroTransPairVU U V M) n =
      _root_.ContinuousCohomology.resMap (ContinuousMonoidHom.subgroupSubtype V)
          (shapiroTransPairV V M) n ≫
        _root_.ContinuousCohomology.resMap
          (Subgroup.subgroupOfContinuousMulEquivOfLe hVU).toContinuousMonoidHom
          (shapiroTransPairT U V hVU M) n
  exact shapiroMap_trans_pairs_eq U V hVU M _ _ _ _ _ (shapiroMap_trans_hom_apply U V hVU M) n

private theorem transIso_inv_comp_trace
    [U.FiniteIndex] [(V.subgroupOf U).FiniteIndex] :
    haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
    let c := DiscreteCoind.transIso (A := M) (U := U) (V := V.subgroupOf U) (W := V)
      (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
      isClosed_closure.isCompact
    c.inv ≫
        ofDiscreteModuleMap
          (DiscreteCoind.map
            (DiscreteCoind.trace U (V.subgroupOf U) M).toAddMonoidHom.toIntLinearMap
            (traceIntLinearMap_smul U V M)).toAddMonoidHom.toIntLinearMap
          (fun g φ => DiscreteCoind.map_smul
            (DiscreteCoind.trace U (V.subgroupOf U) M).toAddMonoidHom.toIntLinearMap
            (traceIntLinearMap_smul U V M) g φ) ≫
      ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
        (fun g φ => _root_.map_smul (DiscreteCoind.trace G U M) g φ) =
      ofDiscreteModuleMap (DiscreteCoind.trace G V M).toAddMonoidHom.toIntLinearMap
        (fun g φ => _root_.map_smul (DiscreteCoind.trace G V M) g φ) := by
  dsimp only
  let _ : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
  let c := DiscreteCoind.transIso (A := M) (U := U) (V := V.subgroupOf U) (W := V)
    (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
    isClosed_closure.isCompact
  let tVU := ofDiscreteModuleMap
    (DiscreteCoind.map
      (DiscreteCoind.trace U (V.subgroupOf U) M).toAddMonoidHom.toIntLinearMap
      (traceIntLinearMap_smul U V M)).toAddMonoidHom.toIntLinearMap
    (fun g φ => DiscreteCoind.map_smul
      (DiscreteCoind.trace U (V.subgroupOf U) M).toAddMonoidHom.toIntLinearMap
      (traceIntLinearMap_smul U V M) g φ)
  let tU := ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
    (fun g φ => _root_.map_smul (DiscreteCoind.trace G U M) g φ)
  let tV := ofDiscreteModuleMap (DiscreteCoind.trace G V M).toAddMonoidHom.toIntLinearMap
    (fun g φ => _root_.map_smul (DiscreteCoind.trace G V M) g φ)
  -- Fold the displayed trace morphisms into the local names used in the extensionality proof.
  change c.inv ≫ tVU ≫ tU = tV
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (f : DiscreteCoind G V M) => ?_)
  have h₁ : (c.inv ≫ tVU ≫ tU).hom f = tU.hom (tVU.hom (c.inv.hom f)) :=
    (TopRep.comp_apply (c.inv ≫ tVU) tU f).trans
      (congrArg (fun x => tU.hom x) (TopRep.comp_apply c.inv tVU f))
  have h₂ : c.inv.hom f =
      (DiscreteCoind.transEquiv (A := M) (U := U) (V := V.subgroupOf U) (W := V)
        (Subgroup.map_subgroupOf_eq_of_le hVU) (Subgroup.subgroupOf_smul_eq U V M)
        isClosed_closure.isCompact).symm f :=
    DiscreteCoind.transIso_inv_apply _ _ _ f
  have h₃ : tU.hom (tVU.hom (c.inv.hom f)) = DiscreteCoind.trace G V M f :=
    (congrArg (fun x => tU.hom (tVU.hom x)) h₂).trans
      ((congrArg (fun x => tU.hom x) (ofDiscreteModuleMap_hom_apply _ _ _)).trans
        ((ofDiscreteModuleMap_hom_apply _ _ _).trans
          (trace_transEquiv_symm U V hVU M f).symm))
  have h₄ : tV.hom f = DiscreteCoind.trace G V M f :=
    ofDiscreteModuleMap_hom_apply _ _ f
  exact h₁.trans (h₃.trans h₄.symm)

end ShapiroTrans

section CorestrictionTrans

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U V : Subgroup G) (hVU : V ≤ U)
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Transitivity of corestriction in every degree.** For open finite-index subgroups
`V ≤ U ≤ G`, direct corestriction from `V` to `G` equals corestriction from `V` to `U` followed by
corestriction from `U` to `G`. -/
theorem corestriction_trans (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    [U.FiniteIndex] [(V.subgroupOf U).FiniteIndex] (n : ℕ) :
    haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
    corestriction V M hV n =
      corestrictionLe U V hVU M (U.isClosed_of_isOpen hU)
          (Subgroup.subgroupOf_isOpen U V hV) n ≫
        corestriction U M hU n := by
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  let _ : V.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf V U
  have := isIso_shapiroMap V (V.isClosed_of_isOpen hV) M n
  -- Cancel direct Shapiro. Iterated Shapiro turns the two corestrictions into the two trace maps;
  -- naturality moves the inner trace through Shapiro, and the trace tower identity finishes.
  rw [← cancel_epi (shapiroMap V M n), shapiroMap_comp_corestriction]
  rw [corestrictionLe]
  simp only [← Category.assoc]
  rw [← shapiroMap_trans U V hVU M n]
  simp only [Category.assoc, shapiroMap_comp_corestriction]
  have hnat := shapiroMap_naturality U (DiscreteCoind U (V.subgroupOf U) M)
    (DiscreteCoind.trace U (V.subgroupOf U) M).toAddMonoidHom
    (fun u φ => _root_.map_smul (DiscreteCoind.trace U (V.subgroupOf U) M) u φ) n
  -- Moved through the Shapiro map term by term: its target is `continuousCohomology` and the
  -- source of the next coefficient map is the object of `continuousCohomologyFunctor`, which stops
  -- `rw` from matching `Category.assoc`.
  refine Eq.symm ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hnat.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (shapiroMap_comp_corestriction U M hU n)))))).trans ?_)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    transIso_inv_comp_trace U V hVU M]

end CorestrictionTrans

end TauCeti.ContinuousCohomology

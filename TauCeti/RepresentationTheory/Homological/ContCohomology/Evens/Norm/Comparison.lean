/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.CharTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.IndexTwo
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TrivialF2
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.ChangeOfGroup
import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Resolution

/-!
# Comparison of the two characteristic-two Evens norms

The Evens norm for a discrete commutative ring of characteristic two agrees, at trivial
`𝔽₂` coefficients, with the norm normalized by the tensor-power coefficient isomorphism.
The comparison identifies their coefficient maps on pure tensors and uses naturality of the
same diagonal tensor class. Thus the general construction inherits the graph-cocycle
normalization of the `𝔽₂` norm.

## Main results

* `OpenSubgroup.evensNormCharTwo_eq_evensNorm`: agreement in every degree.
* `OpenSubgroup.evensNormIndexTwo_eq_evensNormCharTwo`: agreement with the graph-cocycle norm.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §§5–6.
-/

public section

open TauCeti CategoryTheory
open scoped TensorProduct TopRep.GradedResolution

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

local instance : ContinuousSMul G (trivialF2 G).V :=
  (isSmoothDiscrete_trivialF2 G).continuousSMul

namespace OpenSubgroup

variable (U : OpenSubgroup G) [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup]
  [Fintype (G ⧸ U.toSubgroup)]

/-- Identify the discrete coefficient model on the subgroup with its canonical trivial object. -/
private noncomputable def f2CoeffIso :
    (⟨ofDiscreteModule ℤ U.toSubgroup (trivialF2 G).V,
      ofDiscreteModule_isSmoothDiscrete ℤ U.toSubgroup (trivialF2 G).V⟩ :
      SmoothDiscreteTopRep ℤ U.toSubgroup) ≅
    ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ :=
  (ObjectProperty.ι _).preimageIso (eqToIso (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup))

omit [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)] in
/-- The subgroup coefficient isomorphism is the transported identity. -/
private theorem f2CoeffIso_hom : (f2CoeffIso U).hom.hom =
    eqToHom (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup) := by
  simp only [f2CoeffIso, Functor.preimageIso_hom]
  exact (ObjectProperty.ι (fun X : TopRep ℤ U.toSubgroup ↦ IsSmoothDiscrete ℤ X)).map_preimage _

omit [CompactSpace U.toSubgroup] [Fintype (G ⧸ U.toSubgroup)] in
/-- The two normalizations of tensor-induced `𝔽₂` coefficients agree. -/
private theorem mulHom_comp_f2CoeffIso (t : U.toSubgroup.LeftTransversal) :
    (smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' (trivialF2 G).V t).hom ≫
        eqToHom (ofDiscreteModule_trivialF2 G) =
      ((smoothTensorInductionFunctor ℤ G U.toSubgroup U.isOpen' t).map
        (f2CoeffIso U).hom).hom ≫
        (smoothTensorInducedTrivialF2Iso G U.toSubgroup U.isOpen' t).hom.hom := by
  classical
  let : Fintype (G ⧸ U.toSubgroup) := U.toSubgroup.fintypeQuotientOfFiniteIndex
  let l := ((smoothTensorInducedMulHom.{0, u, 0} U.toSubgroup U.isOpen' (trivialF2 G).V t).hom ≫
    eqToHom (ofDiscreteModule_trivialF2 G))
  let r := (((smoothTensorInductionFunctor ℤ G U.toSubgroup U.isOpen' t).map
    (f2CoeffIso U).hom).hom ≫
    (smoothTensorInducedTrivialF2Iso G U.toSubgroup U.isOpen' t).hom.hom)
  have hm := smoothTensorInducedMulHom_hom_hom_apply_tprod.{0, u, 0} (R := ℤ)
    U.toSubgroup U.isOpen' (trivialF2 G).V t
  have hf := smoothTensorInductionFunctor_map_hom_hom_apply ℤ G U.toSubgroup U.isOpen' t
    (f2CoeffIso U).hom
  have he := smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod G
    U.toSubgroup U.isOpen' t
  have hv (a : (trivialF2 G).V) :
      trivialF2Equiv U.toSubgroup ((f2CoeffIso U).hom.hom.hom a) = trivialF2Equiv G a := by
    rw [f2CoeffIso_hom]
    exact trivialF2Equiv_eqToHom_ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup a
  -- Retain the module instances of the captured coefficient morphisms.
  let := (trivialF2 G).hV2
  let : Module ℤ (DiscreteRep.trivialF2 U.toSubgroup).V :=
    (DiscreteRep.trivialF2 U.toSubgroup).module
  let L := l.hom.toContinuousLinearMap.toLinearMap
  let R := r.hom.toContinuousLinearMap.toLinearMap
  have h : L = R := by
    refine PiTensorProduct.ext ?_
    ext a
    apply (trivialF2Equiv G).injective
    -- These linear maps are the underlying maps of the captured categorical composites.
    change trivialF2Equiv G (l (PiTensorProduct.tprod ℤ a)) =
      trivialF2Equiv G (r (PiTensorProduct.tprod ℤ a))
    -- `rw` and `simp` cannot evaluate the composites: `PiTensorProduct.tprod ℤ a` has the
    -- tensor-power type, which is the carrier of the tensor-induced object only after unfolding,
    -- so the goal is not type-correct at instance transparency. Each side is evaluated by its
    -- application rules instead.
    have hl : trivialF2Equiv G (l (PiTensorProduct.tprod ℤ a)) = ∏ i, trivialF2Equiv G (a i) :=
      (congrArg (trivialF2Equiv G) ((TopRep.comp_apply _ _ _).trans
        ((eqToHom_ofDiscreteModule_trivialF2_apply G _).trans (hm a)))).trans
        (by
          rw [← coe_trivialF2RingEquiv, map_prod]
          exact Finset.prod_congr rfl fun i _ ↦ congrArg _ (trivialF2_ρ_apply_apply G _ (a i)))
    have hr : trivialF2Equiv G (r (PiTensorProduct.tprod ℤ a)) = ∏ i, trivialF2Equiv G (a i) := by
      let φ w := trivialF2Equiv G
        ((smoothTensorInducedTrivialF2Iso G U.toSubgroup U.isOpen' t).hom.hom.hom w)
      refine (congrArg (trivialF2Equiv G) (TopRep.comp_apply _ _ _)).trans ?_
      refine (congrArg φ (hf (PiTensorProduct.tprod ℤ a))).trans ?_
      refine (congrArg φ (PiTensorProduct.map_tprod _ a)).trans ?_
      exact (he _).trans (Finset.prod_congr rfl fun i _ ↦ hv (a i))
    exact hl.trans hr.symm
  exact (TopRep.hom_ext (DFunLike.ext _ _ fun z ↦ LinearMap.congr_fun h z) : l = r)

/-- The general characteristic-two Evens norm specializes to the canonical `𝔽₂` norm.
The two coefficient dictionaries are read by their canonical transported identities. -/
@[simp]
theorem evensNormCharTwo_eq_evensNorm {n : ℕ}
    (x : continuousCohomology n (ofDiscreteModule ℤ U.toSubgroup (trivialF2 G).V)) :
    eqToHom (congrArg (continuousCohomology (Fintype.card (G ⧸ U.toSubgroup) * n))
        (ofDiscreteModule_trivialF2 G))
        (U.evensNormCharTwo (trivialF2 G).V (trivialF2_add_self G) x) =
      U.evensNorm (eqToHom (congrArg (continuousCohomology n)
        (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup)) x) := by
  rw [← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_trivialF2 G),
    ← ContinuousCohomology.coeffMap_eqToHom (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup)]
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  let X := ofDiscreteModule ℤ U.toSubgroup (trivialF2 G).V
  let w := X.cochainToGradedResolution n z
  have hw := X.cochainToGradedResolution_mem n z
  have hinv := X.cochainToGradedResolution_invariant n z
  have hdw : X.gradedResolutionDifferential w = 0 := by
    rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz, map_zero]
  rw [evensNormCharTwo_cochainClass U _ _ default, ← ConcreteCategory.comp_apply,
    ← ContinuousCohomology.coeffMap_comp, mulHom_comp_f2CoeffIso]
  -- Tensor induction has two sealed dictionary presentations of the same coefficient object.
  erw [ContinuousCohomology.coeffMap_comp, ConcreteCategory.comp_apply]
  refine (congrArg _ (Subgroup.coeffMap_smoothTensorInducedDiagonalClass
    U.toSubgroup U.isOpen' default (f2CoeffIso U).hom (trivialF2_add_self G)
    (trivialF2_add_self U.toSubgroup) hw hinv hdw)).trans ?_
  refine (evensNorm_gradedCohomologyClass U default _ _ _).symm.trans
    (congrArg U.evensNorm ?_)
  rw [← f2CoeffIso_hom]
  rw [ContinuousCohomology.coeffMap_def]
  refine (TopRep.map_gradedResolutionContraction_gradedCohomologyClass
    (ContinuousMonoidHom.id U.toSubgroup)
    (ofDiscreteModule_isSmoothDiscrete ℤ U.toSubgroup (trivialF2 G).V)
    (isSmoothDiscrete_trivialF2 U.toSubgroup) (f2CoeffIso U).hom.hom hw hinv
    ((TopRep.gradedResolutionTopRepDifferential_apply X w).trans hdw)).symm.trans ?_
  congr 1
  exact (TopRep.gradedCohomologyClass_eq_degreeCast_cochainClass _ rfl z hz _ rfl _ _ _).trans
    (by simp)

/-- At index two, the characteristic-two norm on trivial `𝔽₂` coefficients is the norm
of the two-point graph cocycle, after the canonical coefficient and degree transports. -/
theorem evensNormIndexTwo_eq_evensNormCharTwo (hU : U.toSubgroup.index = 2)
    (x : continuousCohomology 1 (ofDiscreteModule ℤ U.toSubgroup (trivialF2 G).V)) :
    letI : LocallyCompactSpace G :=
      (isCompact_iff_compactSpace.2
        ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
        (U.isOpen'.mem_nhds U.one_mem)
    ContCohomology.evensNormIndexTwo U hU (eqToHom (congrArg (continuousCohomology 1)
        (ofDiscreteModule_subgroup_trivialF2 G U.toSubgroup)) x) =
      (ContinuousCohomology.degreeCast (trivialF2 G)
        (by rw [mul_one, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hU] :
          Fintype.card (G ⧸ U.toSubgroup) * 1 = 2)).hom
        (eqToHom (congrArg (continuousCohomology (Fintype.card (G ⧸ U.toSubgroup) * 1))
          (ofDiscreteModule_trivialF2 G))
          (U.evensNormCharTwo (trivialF2 G).V (trivialF2_add_self G) x)) := by
  let : LocallyCompactSpace G :=
    (isCompact_iff_compactSpace.2
      ‹CompactSpace U.toSubgroup›).locallyCompactSpace_of_mem_nhds_of_group
      (U.isOpen'.mem_nhds U.one_mem)
  rw [evensNormCharTwo_eq_evensNorm]
  exact evensNormIndexTwo_eq U hU _

end OpenSubgroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.LocallyCompact
public import TauCeti.Topology.CompactOpen

/-!
# The two Shapiro maps agree on compact groups

There are two models of the module coinduced from a subgroup `U` of a topological group `G`:

* the locally constant model `TauCeti.coindTopRep R G U A` of a smooth discrete `U`-representation
  `A`, built on `TauCeti.DiscreteCoind G U A`, with the discrete topology imposed, for a compact
  group `G`; its Shapiro map `TauCeti.ContinuousCohomology.shapiroMapTopRep` is restriction to `U`
  followed by evaluation at `1` (`TauCeti.coindCounit`), and it is an isomorphism for a closed
  subgroup of a profinite group (`TauCeti.ContinuousCohomology.shapiroIsoTopRep`);
* Mathlib's continuous coinduction `TopRep.coind φ X` along a continuous homomorphism `φ`, on the
  space of continuous maps `f : G → X` with `f (φ u * g) = u • f g` and the compact-open topology;
  its Shapiro map is restriction followed by `TopRep.coindEvalOne`, and it is an isomorphism for a
  subgroup of a locally compact group whose quotient map admits a continuous section
  (`TauCeti.ContinuousCohomology.coindShapiroIso`).

This file shows that the two agree. For a compact group `G` and a smooth discrete `A`, a map
`G → A` is continuous exactly when it is locally constant, and the compact-open topology on
`C(G, A)` is discrete (`ContinuousMap.discreteTopology`). So the identity on underlying functions is
an isomorphism `TauCeti.coindTopRepIsoCoind` of topological `G`-representations between the two
models, and it carries evaluation at `1` to evaluation at `1`
(`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`). Consequently, in every degree, the locally
constant Shapiro map is the coefficient isomorphism followed by the continuous-coinduction Shapiro
map (`TauCeti.ContinuousCohomology.coeffMap_coindTopRepIsoCoind_hom_comp`). For a closed subgroup
of a profinite group, where both maps are isomorphisms, the forward map of `coindShapiroIso` is
therefore the inverse coefficient isomorphism followed by the forward map of `shapiroIsoTopRep`
(`TauCeti.ContinuousCohomology.map_coindEvalOne_eq_coeffMap_inv_comp`).

## Main definitions

* `TauCeti.discreteCoindEquivCoindV`: the linear equivalence between the locally constant
  coinduced module and Mathlib's `ContRepresentation.coindV`, the identity on functions.
* `TauCeti.coindTopRepEquivCoind`: the same map as an equivalence of continuous representations.
* `TauCeti.coindTopRepIsoCoind`: the isomorphism `(coindTopRep R G U A).obj ≅ TopRep.coind ι A.obj`
  in `TopRep R G`, for the inclusion `ι : U → G`.

## Main results

* `TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`: the isomorphism intertwines the two
  evaluations at `1`.
* `TauCeti.ContinuousCohomology.coeffMap_coindTopRepIsoCoind_hom_comp`: the locally constant Shapiro
  map `shapiroMapTopRep` is the coefficient isomorphism followed by the continuous-coinduction
  Shapiro map `ContinuousCohomology.map ι (TopRep.coindEvalOne ι A.obj)`;
  `TauCeti.ContinuousCohomology.map_coindEvalOne_eq_coeffMap_inv_comp` is the same statement solved
  for the continuous-coinduction Shapiro map.

## References

* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), 279–304,
  Lemma 2.1 and the continuous coinduction convention on p. 281.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] (U : Subgroup G)

/-! ### The two coinduced modules -/

section Carrier

variable (A : SmoothDiscreteTopRep.{u, v, w} R U)

/-- For a smooth discrete `U`-representation `A`, the locally constant coinduced module is linearly
equivalent to Mathlib's continuous coinduction
`ContRepresentation.coindV` along the inclusion `U → G`. Both directions keep the underlying
function on `G`: a locally constant function is continuous, and a continuous function into the
discrete space `A` is locally constant. -/
def discreteCoindEquivCoindV :
    DiscreteCoind G U A.obj.V ≃ₗ[R]
      A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U) where
  toFun f := ⟨⟨f, f.isLocallyConstant.continuous⟩, fun u g ↦
    (DiscreteCoind.apply_mul f u g).trans (TopRep.distribMulAction_smul A.obj u (f g))⟩
  invFun f := DiscreteCoind.mk G U A.obj.V f.val
    ((IsLocallyConstant.iff_continuous _).2 f.val.continuous) fun u g ↦
      (f.property u g).trans (TopRep.distribMulAction_smul A.obj u (f.val g)).symm
  left_inv _ := DiscreteCoind.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_apply_val_apply (f : DiscreteCoind G U A.obj.V) (g : G) :
    (discreteCoindEquivCoindV U A f).val g = f g := (rfl)

/-- The inverse comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_symm_apply_apply
    (f : A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (discreteCoindEquivCoindV U A).symm f g = f.val g := (rfl)

variable [IsTopologicalGroup G]

/-- The comparison intertwines the right-translation actions of `G`. -/
@[simp]
theorem discreteCoindEquivCoindV_smul (g : G) (f : DiscreteCoind G U A.obj.V) :
    discreteCoindEquivCoindV U A (g • f) =
      A.obj.ρ.coind (ContinuousMonoidHom.subgroupSubtype U) g (discreteCoindEquivCoindV U A f) :=
  Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl

end Carrier

/-! ### The isomorphism of topological representations -/

variable [IsTopologicalGroup G]

local instance instContinuousSMulSmoothDiscrete (A : SmoothDiscreteTopRep.{u, v, w} R U) :
    ContinuousSMul U A.obj.V := A.property.continuousSMul

section Iso

variable [CompactSpace G] (A : SmoothDiscreteTopRep.{u, v, w} R U)

/-- The comparison `discreteCoindEquivCoindV` as an equivalence of continuous representations.
Both carriers are discrete: the locally constant model by construction, and continuous coinduction
as a subspace of `C(G, A)`, which is discrete for compact `G` (`ContinuousMap.discreteTopology`). -/
noncomputable def coindTopRepEquivCoind :
    (coindTopRep R G U A).obj.ρ.Equiv
      (A.obj.ρ.coind (ContinuousMonoidHom.subgroupSubtype U)) where
  toLinearEquiv := discreteCoindEquivCoindV U A
  cont := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology
  isIntertwining' g := ContinuousLinearMap.ext fun f ↦ discreteCoindEquivCoindV_smul U A g f

/-- **The locally constant and the continuous coinduced representations agree** for a compact group
`G` and a smooth discrete `U`-representation `A`: the identity on underlying functions is an
isomorphism `(coindTopRep R G U A).obj ≅ TopRep.coind ι A.obj` in `TopRep R G`, for the inclusion
`ι : U → G`. -/
noncomputable def coindTopRepIsoCoind :
    (coindTopRep R G U A).obj ≅ TopRep.coind (ContinuousMonoidHom.subgroupSubtype U) A.obj where
  hom := TopRep.ofHom (coindTopRepEquivCoind U A).toContIntertwiningMap
  inv := TopRep.ofHom (coindTopRepEquivCoind U A).symm.toContIntertwiningMap
  hom_inv_id := TopRep.hom_ext <| DFunLike.ext _ _ (coindTopRepEquivCoind U A).symm_apply_apply
  inv_hom_id := TopRep.hom_ext <| DFunLike.ext _ _ (coindTopRepEquivCoind U A).apply_symm_apply

/-- The forward map of `coindTopRepIsoCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepIsoCoind_hom_apply_val_apply (f : DiscreteCoind G U A.obj.V) (g : G) :
    ((coindTopRepIsoCoind U A).hom.hom f).val g = f g := (rfl)

/-- The inverse map of `coindTopRepIsoCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepIsoCoind_inv_apply_apply
    (f : A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (show DiscreteCoind G U A.obj.V from (coindTopRepIsoCoind U A).inv.hom f) g = f.val g :=
  (rfl)

end Iso

/-! ### Compatibility with evaluation at `1` -/

section Counit

variable [CompactSpace G] (A : SmoothDiscreteTopRep.{u, v, v} R U)

/-- The isomorphism `coindTopRepIsoCoind` carries the locally constant counit `coindCounit` to
Mathlib's evaluation at `1` on continuous coinduction, `TopRep.coindEvalOne`. -/
@[reassoc]
theorem coindTopRepIsoCoind_hom_comp_coindEvalOne :
    (TopRep.resFunctor ((ContinuousMonoidHom.subgroupSubtype U : U →ₜ* G) : U →* G)).map
        (coindTopRepIsoCoind U A).hom ≫
        TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj =
      TopRep.ofHom (coindCounit R G U A) := by
  ext f
  let f' : DiscreteCoind G U A.obj.V := f
  -- Restriction keeps the underlying map; naming the carrier lets both evaluations at `1` apply.
  change TopRep.coindEvalOne _ A.obj ((coindTopRepIsoCoind U A).hom.hom f') = coindCounit R G U A f'
  rw [TopRep.coindEvalOne_apply, coindTopRepIsoCoind_hom_apply_val_apply, coindCounit_apply]

end Counit

end TauCeti

/-! ### Comparison of the Shapiro maps -/

namespace TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G) (A : SmoothDiscreteTopRep.{u, v, v} R U)

/-- **The two Shapiro maps agree in every degree**: the locally constant Shapiro map
`shapiroMapTopRep` is the coefficient isomorphism `coindTopRepIsoCoind` followed by the Shapiro map
of continuous coinduction, `ContinuousCohomology.map ι (TopRep.coindEvalOne ι A.obj)` for the
inclusion `ι : U → G`. -/
@[reassoc]
theorem coeffMap_coindTopRepIsoCoind_hom_comp (n : ℕ) :
    coeffMap (coindTopRepIsoCoind U A).hom n ≫
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      shapiroMapTopRep U A n := by
  have h := map_comp_coeffMap (ContinuousMonoidHom.subgroupSubtype U)
    (TopRep.ofHom (coindCounit R G U A))
    (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj)
    (coindTopRepIsoCoind U A).hom (𝟙 A.obj)
    ((coindTopRepIsoCoind_hom_comp_coindEvalOne U A).trans (Category.comp_id _).symm) n
  rw [coeffMap_id, Category.comp_id] at h
  rw [← h, shapiroMapTopRep_def]

/-- The Shapiro map of continuous coinduction is the inverse coefficient isomorphism
`coindTopRepIsoCoind` followed by the locally constant Shapiro map `shapiroMapTopRep`. -/
theorem map_coindEvalOne_eq_coeffMap_inv_comp (n : ℕ) :
    _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype U)
        (TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj) n =
      coeffMap (coindTopRepIsoCoind U A).inv n ≫ shapiroMapTopRep U A n := by
  rw [← coeffMap_coindTopRepIsoCoind_hom_comp, ← coeffMap_comp_assoc, Iso.inv_hom_id, coeffMap_id,
    Category.id_comp]

end TauCeti.ContinuousCohomology

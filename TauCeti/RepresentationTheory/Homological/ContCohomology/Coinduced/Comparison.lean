/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Coinduced
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
public import TauCeti.Topology.CompactOpen

/-!
# Locally constant and continuous coinduction agree on compact groups

There are two models of the module coinduced from a subgroup `U` of a topological group `G`:

* the locally constant model `TauCeti.DiscreteCoind G U A` of a discrete `U`-module `A`, with the
  discrete topology imposed, bundled for a compact group `G` and a smooth discrete `A` as
  `TauCeti.coindTopRep R G U A`, whose counit is evaluation at `1` (`TauCeti.coindCounit`);
* Mathlib's continuous coinduction `ContRepresentation.coindV φ` along a continuous homomorphism
  `φ`, on the space of continuous maps `f : G → A` with `f (φ u * g) = u • f g` and the
  compact-open topology, bundled as `TopRep.coind φ A`, whose counit is `TopRep.coindEvalOne`.

This file shows that they agree. A map `G → A` into a discrete space is continuous exactly when it
is locally constant, so the identity on underlying functions is a linear equivalence
`TauCeti.discreteCoindEquivCoindV` for every discrete `A`. For a compact group `G` the compact-open
topology on `C(G, A)` is discrete (`ContinuousMap.discreteTopology`), so for a smooth discrete `A`
the same map is an isomorphism `TauCeti.coindTopRepIsoCoind` of topological `G`-representations,
and it carries evaluation at `1` to evaluation at `1`
(`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`). The consequence for the two Shapiro maps is
in `TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Comparison`.

The construction follows the formal pattern of `TauCeti.topologicalCoindIsoAlgebraic` and its
counit compatibility `TauCeti.topologicalCoindIsoAlgebraic_hom_comp_counit` in
`TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor`, which compare the
locally constant model with Mathlib's algebraic coinduction `Representation.coind`.

## Main definitions

* `TauCeti.discreteCoindEquivCoindV`: the linear equivalence between the locally constant
  coinduced module and Mathlib's `ContRepresentation.coindV`, the identity on functions.
* `TauCeti.coindTopRepEquivCoind`: the same map as an equivalence of continuous representations.
* `TauCeti.coindTopRepIsoCoind`: the isomorphism `(coindTopRep R G U A).obj ≅ TopRep.coind ι A.obj`
  in `TopRep R G`, for the inclusion `ι : U → G`.

## Main results

* `TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`: the isomorphism intertwines the two
  evaluations at `1`.

## References

* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), 279–304,
  the continuous coinduction convention on p. 281.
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

variable (A : TopRep.{w} R U) [DiscreteTopology A.V]

/-- For a discrete `U`-representation `A`, the locally constant coinduced module is linearly
equivalent to Mathlib's continuous coinduction
`ContRepresentation.coindV` along the inclusion `U → G`. Both directions keep the underlying
function on `G`: a locally constant function is continuous, and a continuous function into the
discrete space `A` is locally constant. -/
def discreteCoindEquivCoindV :
    DiscreteCoind G U A.V ≃ₗ[R] A.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U) where
  toFun f := ⟨⟨f, f.isLocallyConstant.continuous⟩, fun u g ↦
    (DiscreteCoind.apply_mul f u g).trans (TopRep.distribMulAction_smul A u (f g))⟩
  invFun f := DiscreteCoind.mk G U A.V f.val
    ((IsLocallyConstant.iff_continuous _).2 f.val.continuous) fun u g ↦
      (f.property u g).trans (TopRep.distribMulAction_smul A u (f.val g)).symm
  left_inv _ := DiscreteCoind.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_apply_val_apply (f : DiscreteCoind G U A.V) (g : G) :
    (discreteCoindEquivCoindV U A f).val g = f g := (rfl)

/-- The inverse comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_symm_apply_apply
    (f : A.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (discreteCoindEquivCoindV U A).symm f g = f.val g := (rfl)

variable [IsTopologicalGroup G]

/-- The comparison intertwines the right-translation actions of `G`. -/
@[simp]
theorem discreteCoindEquivCoindV_smul (g : G) (f : DiscreteCoind G U A.V) :
    discreteCoindEquivCoindV U A (g • f) =
      A.ρ.coind (ContinuousMonoidHom.subgroupSubtype U) g (discreteCoindEquivCoindV U A f) :=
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
  toLinearEquiv := discreteCoindEquivCoindV U A.obj
  cont := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology
  isIntertwining' g := ContinuousLinearMap.ext fun f ↦ discreteCoindEquivCoindV_smul U A.obj g f

/-- The equivalence `coindTopRepEquivCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepEquivCoind_apply_val_apply (f : DiscreteCoind G U A.obj.V) (g : G) :
    (coindTopRepEquivCoind U A f).val g = f g := (rfl)

-- The carrier `(coindTopRep R G U A).obj.V` is `DiscreteCoind` only up to unfolding the
-- `toSmoothDiscrete` dictionary, and no lemma can rewrite a type; the `show` names that carrier
-- so that evaluation at `g` elaborates, as in `topologicalCoindIsoAlgebraic_inv_hom_hom_apply_coe`.
/-- The inverse of `coindTopRepEquivCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepEquivCoind_symm_apply_apply
    (f : A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (show DiscreteCoind G U A.obj.V from (coindTopRepEquivCoind U A).symm f) g = f.val g :=
  (rfl)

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

-- The `show` names the `DiscreteCoind` carrier of `(coindTopRep R G U A).obj.V`, for the reason
-- given at `coindTopRepEquivCoind_symm_apply_apply`.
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

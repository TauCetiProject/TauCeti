/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.Algebra.GroupAction.Equiv
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# Algebraic representations with the discrete topology

`discreteTopRepFunctor` equips an algebraic representation with the discrete topology, without
changing its module, action, or morphisms, so it is fully faithful. Over a discrete group its
values are smooth. Restricting these objects along continuous maps to discrete quotients supplies
smooth coefficient objects for continuous cohomology.

The construction retains Mathlib's `Rep` and `TopRep` carriers; it only supplies the topology
and continuity proofs.
`TopRep.isIso_of_bijective` shows that a bijective morphism of topological representations with
discrete target is an isomorphism. Ring coefficients are required by Mathlib's `TopRep`.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R] [DiscreteTopology R]
  (G : Type v) [Monoid G]

/-- An algebraic representation with the discrete topology on its underlying module: the discrete
module `TauCeti.ofDiscreteModule` for the action of `G` on `A.V` through `A.ρ`.
The body is exposed so the pointwise action equation can use elements of `A.V` directly. -/
@[expose] def discreteTopRep (A : Rep.{w} R G) : TopRep.{w} R G :=
  letI : TopologicalSpace A.V := ⊥
  letI : DiscreteTopology A.V := ⟨rfl⟩
  letI : ContinuousSMul R A.V := ⟨continuous_of_discreteTopology⟩
  letI : DistribMulAction G A.V := DistribMulAction.compHom A.V A.ρ
  letI : SMulCommClass G R A.V := ⟨fun g r a ↦ (A.ρ g).map_smul r a⟩
  ofDiscreteModule R G A.V

/-- Equipping a representation with the discrete topology preserves its underlying module. -/
@[simp]
theorem discreteTopRep_V (A : Rep.{w} R G) : (discreteTopRep R G A).V = A.V :=
  (rfl)

/-- The action of `discreteTopRep` is the original algebraic action. -/
@[simp]
theorem discreteTopRep_ρ_apply (A : Rep.{w} R G) (g : G) (a : A.V) :
    (discreteTopRep R G A).ρ g a = A.ρ g a :=
  -- The action of `G` on `A.V` in the body of `discreteTopRep` is `DistribMulAction.compHom`, for
  -- which `g • a` is `A.ρ g a` by definition (`Module.End.smul_def`), and in `ofDiscreteModule`
  -- the operator of `g` is `a ↦ g • a` by definition (`ofDiscreteModule_ρ_apply_apply`).
  (rfl)

/-- Discrete topology is part of the output of `discreteTopRep`. -/
instance (A : Rep.{w} R G) : DiscreteTopology (discreteTopRep R G A).V :=
  ⟨rfl⟩

/-- Equip every algebraic representation and intertwining map with the discrete topology.
The body is exposed so the pointwise morphism equation can use the original algebraic carriers. -/
@[expose] def discreteTopRepFunctor : Rep.{w} R G ⥤ TopRep.{w} R G where
  obj := discreteTopRep R G
  map {A B} f :=
    { hom' :=
        { toContinuousLinearMap := ⟨f.hom.toLinearMap, continuous_of_discreteTopology⟩
          isIntertwining' g := by
            ext a
            exact Rep.hom_comm_apply f g a } }
  map_id A := by ext a; rfl
  map_comp f g := by ext a; rfl

/-- Equipping intertwining maps with continuity proofs preserves addition. -/
instance : (discreteTopRepFunctor R G).Additive where
  map_add := by intros; ext a; rfl

/-- The functor sends an object to its discrete topological representation. -/
@[simp]
theorem discreteTopRepFunctor_obj (A : Rep.{w} R G) :
    (discreteTopRepFunctor R G).obj A = discreteTopRep R G A :=
  (rfl)

/-- The functor leaves the underlying intertwining map unchanged. -/
@[simp]
theorem discreteTopRepFunctor_map_apply {A B : Rep.{w} R G} (f : A ⟶ B) (a : A.V) :
    ((discreteTopRepFunctor R G).map f).hom a = f.hom a :=
  (rfl)

/-- Equipping representations with the discrete topology is faithful: it leaves the underlying
linear maps unchanged. -/
instance : (discreteTopRepFunctor R G).Faithful where
  map_injective {_ _} f g h := by
    ext a
    exact congr(($h).hom a)

/-- Equipping representations with the discrete topology is full: every intertwining map between
discrete modules is continuous. -/
instance : (discreteTopRepFunctor R G).Full where
  map_surjective {A B} f :=
    ⟨ConcreteCategory.ofHom (C := Rep R G) (f.hom.toContinuousLinearMap.toLinearMap
      |>.intertwiningMap_of_isIntertwiningMap A.ρ B.ρ (TopRep.hom_comm_apply f)), by ext a; rfl⟩

/-- A representation of a discrete monoid on a discrete module is smooth. -/
theorem isSmoothDiscrete_discreteTopRep [TopologicalSpace G] [DiscreteTopology G]
    (A : Rep.{w} R G) : IsSmoothDiscrete R (discreteTopRep R G A) :=
  ⟨inferInstance, fun _ ↦ isOpen_discrete _⟩

section Quotient

variable (H : Type v) [Group H]

/-- A discrete topological representation on which a normal subgroup acts trivially is the
inflation of an algebraic representation of the quotient, with its discrete topology. -/
theorem exists_discreteTopRep_res_iso (X : TopRep.{w} R H) [DiscreteTopology X.V]
    (V : Subgroup H) [V.Normal] (hV : ∀ g ∈ V, ∀ x : X.V, X.ρ g x = x) :
    ∃ A : Rep.{w} R (H ⧸ V),
      Nonempty (TopRep.res (QuotientGroup.mk' V) (discreteTopRep R (H ⧸ V) A) ≅ X) := by
  let A : Rep R (H ⧸ V) := Rep.of <| QuotientGroup.lift V X.ρ.toRepresentation fun g hg ↦ by
    ext x
    exact hV g hg x
  -- The descended representation has the same module as `X`. The quotient-lift equation
  -- makes the identity maps intertwining; their continuity uses the two discrete topologies.
  refine ⟨A, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact { hom' :=
      { toContinuousLinearMap := ⟨LinearMap.id, continuous_of_discreteTopology⟩
        isIntertwining' g := by ext x; rfl } }
  · exact { hom' :=
      { toContinuousLinearMap := ⟨LinearMap.id, continuous_of_discreteTopology⟩
        isIntertwining' g := by ext x; rfl } }
  · ext x
    rfl
  · ext x
    rfl

end Quotient

section Iso

omit [DiscreteTopology R] in
variable {R G} in
/-- A bijective morphism `X ⟶ Y` of topological representations with `Y`
discrete is an isomorphism. -/
theorem _root_.TopRep.isIso_of_bijective {X Y : TopRep.{w} R G} [DiscreteTopology Y.V] (f : X ⟶ Y)
    (hf : Function.Bijective f.hom) : IsIso f := by
  let e := LinearEquiv.ofBijective f.hom.toContinuousLinearMap.toLinearMap hf
  refine ⟨TopRep.ofHom
    { toContinuousLinearMap := ⟨e.symm.toLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun g ↦ ?_ }, ?_, ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := hf.2 y
    have h := DFunLike.congr_fun (f.hom.isIntertwining' g) x
    exact (congrArg e.symm h.symm).trans ((e.symm_apply_apply _).trans
      (congrArg (X.ρ g) (e.symm_apply_apply x).symm))
  · ext x
    exact e.symm_apply_apply x
  · ext y
    exact e.apply_symm_apply y

end Iso

end TauCeti

namespace TopRep

open CategoryTheory

/-- An additive map between topological representations that commutes with the scalars and with the
group is a morphism if the source is discrete. -/
def homOfAddMonoidHom {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]
    {Y W : TopRep k G} [DiscreteTopology Y.V] (q : Y.V →+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) : Y ⟶ W :=
  TopRep.ofHom ⟨⟨{ toFun := q, map_add' := q.map_add, map_smul' := hq },
    continuous_of_discreteTopology⟩, fun h ↦ ContinuousLinearMap.ext (hρ h)⟩

/-- `homOfAddMonoidHom q hq hρ` acts as `q`. -/
@[simp]
theorem homOfAddMonoidHom_apply {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]
    {Y W : TopRep k G} [DiscreteTopology Y.V] (q : Y.V →+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) (m : Y.V) :
    (homOfAddMonoidHom q hq hρ).hom m = q m :=
  (rfl)

/-- An additive isomorphism between discrete topological representations that commutes with the
scalars and with the group is an isomorphism of representations. -/
def isoOfAddEquiv {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]
    {Y W : TopRep k G} [DiscreteTopology Y.V] [DiscreteTopology W.V] (q : Y.V ≃+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) : Y ≅ W where
  hom := homOfAddMonoidHom q.toAddMonoidHom hq hρ
  inv := homOfAddMonoidHom q.symm.toAddMonoidHom
    (q.symm_map_smul_of_map_smul hq)
    fun h m ↦ q.injective <| by
      rw [AddEquiv.coe_toAddMonoidHom, hρ, q.apply_symm_apply, q.apply_symm_apply]
  hom_inv_id := by ext m; exact q.symm_apply_apply m
  inv_hom_id := by ext m; exact q.apply_symm_apply m

/-- `isoOfAddEquiv q hq hρ` acts as `q`. -/
@[simp]
theorem isoOfAddEquiv_hom_apply {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]
    {Y W : TopRep k G} [DiscreteTopology Y.V] [DiscreteTopology W.V] (q : Y.V ≃+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) (m : Y.V) :
    (isoOfAddEquiv q hq hρ).hom.hom m = q m :=
  (rfl)

/-- The inverse of `isoOfAddEquiv q hq hρ` acts as the inverse of `q`. -/
@[simp]
theorem isoOfAddEquiv_inv_apply {k G : Type*} [Ring k] [TopologicalSpace k] [Monoid G]
    {Y W : TopRep k G} [DiscreteTopology Y.V] [DiscreteTopology W.V] (q : Y.V ≃+ W.V)
    (hq : ∀ (c : k) (m : Y.V), q (c • m) = c • q m)
    (hρ : ∀ (h : G) (m : Y.V), q (Y.ρ h m) = W.ρ h (q m)) (m : W.V) :
    (isoOfAddEquiv q hq hρ).inv.hom m = q.symm m :=
  (rfl)

end TopRep

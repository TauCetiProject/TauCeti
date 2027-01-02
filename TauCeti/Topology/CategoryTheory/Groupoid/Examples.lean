/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Groupoid.Basic
public import TauCeti.CategoryTheory.Codiscrete
public import TauCeti.Combinatorics.Quiver.Prefunctor
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Metrizable.Basic

import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Unit, pair and one-object topological groupoids

The native categories `Discrete X`, `Codiscrete X` and `SingleObj G` become topological
groupoids with arrow spaces homeomorphic to `X`, `X × X` and `G`, respectively. In particular,
a discrete *category* on a space does not replace the topology of that space by the discrete
topology.

Pair-groupoid arrow coordinates are (target, source). Its composable pairs are homeomorphic
to triples (final, middle, initial), and composition discards the middle coordinate. For a
group over a point, categorical composition of the arrow labelled `h` followed by the arrow
labelled `g` has label `g * h`. These descriptions make both the topology and the order of
multiplication explicit for subsequent smooth constructions.

The unit groupoid `Discrete X` is always étale, and proper when `X` is Hausdorff. The one-object
groupoid `SingleObj G` is étale when `G` is discrete, and proper when `G` is compact (for
instance, finite and discrete).

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.1.
-/

public section

open CategoryTheory Topology

namespace TauCeti

namespace UnitGroupoid

variable (X : Type*) [TopologicalSpace X]

/-- The objects of the unit groupoid retain the topology of `X`. -/
instance instTopologicalSpaceObjects : TopologicalSpace (Discrete X) :=
  .induced Discrete.as inferInstance

/-- Forgetting the categorical wrapper is a homeomorphism on objects. -/
def objectHomeomorph : Discrete X ≃ₜ X :=
  discreteEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- Total arrows of the unit groupoid carry the topology of their sources. -/
instance instTopologicalSpaceArrows : TopologicalSpace (Quiver.Total (Discrete X)) :=
  .induced (fun a ↦ a.left.as) inferInstance

/-- Every arrow of the unit groupoid is the unit at its source. -/
def arrowHomeomorph : Quiver.Total (Discrete X) ≃ₜ X where
  toFun a := a.left.as
  invFun x := ⟨⟨x⟩, ⟨x⟩, 𝟙 _⟩
  left_inv := by
    rintro ⟨⟨x⟩, ⟨y⟩, f⟩
    obtain rfl := Discrete.eq_of_hom f
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem objectHomeomorph_apply (x : Discrete X) : objectHomeomorph X x = x.as := (rfl)

@[simp]
theorem objectHomeomorph_symm_apply (x : X) :
    (objectHomeomorph X).symm x = Discrete.mk x := (rfl)

@[simp]
theorem arrowHomeomorph_apply (a : Quiver.Total (Discrete X)) :
    arrowHomeomorph X a = a.left.as := (rfl)

@[simp]
theorem arrowHomeomorph_symm_apply (x : X) :
    (arrowHomeomorph X).symm x = ⟨⟨x⟩, ⟨x⟩, 𝟙 _⟩ := (rfl)

/-- The unit groupoid on any topological space is a topological groupoid. -/
instance isTopologicalGroupoid : IsTopologicalGroupoid (Discrete X) where
  continuous_source := (objectHomeomorph X).symm.continuous.comp
    (arrowHomeomorph X).continuous
  continuous_target := by
    convert (objectHomeomorph X).symm.continuous.comp (arrowHomeomorph X).continuous using 1
    funext a
    exact (Discrete.ext (Discrete.eq_of_hom a.hom)).symm
  continuous_unit := (arrowHomeomorph X).symm.continuous.comp (objectHomeomorph X).continuous
  continuous_inverse := by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    convert (arrowHomeomorph X).continuous using 1
    funext a
    exact (Discrete.eq_of_hom a.hom).symm
  continuous_comp := by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    simpa only [Function.comp_def, arrowHomeomorph_apply, Quiver.Total.comp_left] using
      (arrowHomeomorph X).continuous.comp (continuous_fst.comp continuous_subtypeVal)

/-- Composable pairs in the unit groupoid are pairs of the same unit, with the topology
of the object space, not a discrete topology. -/
def composablePairsHomeomorph :
    {p : Quiver.Total (Discrete X) × Quiver.Total (Discrete X) //
      p.1.right = p.2.left} ≃ₜ X where
  toFun p := p.val.1.left.as
  invFun x := ⟨((arrowHomeomorph X).symm x, (arrowHomeomorph X).symm x), rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨x⟩, ⟨y⟩, f⟩, ⟨⟨y'⟩, ⟨z⟩, g⟩⟩, h⟩
    obtain rfl := Discrete.eq_of_hom f
    cases h
    obtain rfl := Discrete.eq_of_hom g
    rfl
  right_inv _ := rfl
  continuous_toFun := (arrowHomeomorph X).continuous.comp
    (continuous_fst.comp continuous_subtypeVal)
  continuous_invFun := ((arrowHomeomorph X).symm.continuous.prodMk
    (arrowHomeomorph X).symm.continuous).subtype_mk _

@[simp]
theorem composablePairsHomeomorph_apply
    (p : {p : Quiver.Total (Discrete X) × Quiver.Total (Discrete X) //
      p.1.right = p.2.left}) :
    composablePairsHomeomorph X p = p.val.1.left.as := (rfl)

@[simp]
theorem composablePairsHomeomorph_symm_apply (x : X) :
    (composablePairsHomeomorph X).symm x =
      ⟨((arrowHomeomorph X).symm x, (arrowHomeomorph X).symm x), by simp⟩ := (rfl)

instance instT2SpaceObjects [T2Space X] : T2Space (Discrete X) :=
  (objectHomeomorph X).symm.t2Space

instance instT2SpaceArrows [T2Space X] : T2Space (Quiver.Total (Discrete X)) :=
  (arrowHomeomorph X).symm.t2Space

instance instSecondCountableTopologyObjects [SecondCountableTopology X] :
    SecondCountableTopology (Discrete X) :=
  (objectHomeomorph X).isInducing.secondCountableTopology

instance instSecondCountableTopologyArrows [SecondCountableTopology X] :
    SecondCountableTopology (Quiver.Total (Discrete X)) :=
  (arrowHomeomorph X).isInducing.secondCountableTopology

omit [TopologicalSpace X] in
/-- Every arrow of the unit groupoid is an identity, so target and source coincide. -/
@[simp]
theorem right_eq_left (a : Quiver.Total (Discrete X)) : a.right = a.left :=
  Discrete.ext (Discrete.eq_of_hom a.hom).symm

omit [TopologicalSpace X] in
/-- The target map of the unit groupoid equals its source map. -/
theorem target_eq_source :
    (Quiver.Total.right : Quiver.Total (Discrete X) → Discrete X) = Quiver.Total.left :=
  funext (right_eq_left X)

/-- The source map of the unit groupoid is a local homeomorphism. -/
theorem isLocalHomeomorph_source :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total (Discrete X) → Discrete X) := by
  convert ((arrowHomeomorph X).trans (objectHomeomorph X).symm).isLocalHomeomorph using 1
  funext a
  simp

/-- The target map of the unit groupoid is a local homeomorphism. -/
theorem isLocalHomeomorph_target :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total (Discrete X) → Discrete X) :=
  target_eq_source X ▸ isLocalHomeomorph_source X

/-- On a Hausdorff space, the source-target map of the unit groupoid is proper. -/
theorem isProperMap_source_target [T2Space X] :
    IsProperMap fun a : Quiver.Total (Discrete X) ↦ (a.left, a.right) := by
  have hli : Function.LeftInverse
      (fun p : Discrete X × Discrete X ↦ (arrowHomeomorph X).symm (objectHomeomorph X p.1))
      (fun a : Quiver.Total (Discrete X) ↦ (a.left, a.right)) := fun a ↦ by
    simp only [objectHomeomorph_apply, ← arrowHomeomorph_apply, Homeomorph.symm_apply_apply]
  refine (hli.isClosedEmbedding ?_ ?_).isProperMap
  · exact (arrowHomeomorph X).symm.continuous.comp
      ((objectHomeomorph X).continuous.comp continuous_fst)
  · exact IsTopologicalGroupoid.continuous_source.prodMk IsTopologicalGroupoid.continuous_target

end UnitGroupoid

namespace PairGroupoid

variable (X : Type*) [TopologicalSpace X]

/-- The objects of the pair groupoid retain the topology of `X`. -/
instance instTopologicalSpaceObjects : TopologicalSpace (Codiscrete X) :=
  .induced Codiscrete.as inferInstance

/-- Forgetting the categorical wrapper is a homeomorphism on objects. -/
def objectHomeomorph : Codiscrete X ≃ₜ X :=
  codiscreteEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- Pair-groupoid arrows carry the product topology in (target, source) coordinates. -/
instance instTopologicalSpaceArrows : TopologicalSpace (Quiver.Total (Codiscrete X)) :=
  .induced (fun a ↦ (a.right.as, a.left.as)) inferInstance

/-- The unique arrow from `x` to `y` has coordinates `(y, x)`. -/
def arrowHomeomorph : Quiver.Total (Codiscrete X) ≃ₜ X × X where
  toFun a := (a.right.as, a.left.as)
  invFun p := ⟨⟨p.2⟩, ⟨p.1⟩, default⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem objectHomeomorph_apply (x : Codiscrete X) : objectHomeomorph X x = x.as := (rfl)

@[simp]
theorem objectHomeomorph_symm_apply (x : X) :
    (objectHomeomorph X).symm x = Codiscrete.mk x := (rfl)

@[simp]
theorem arrowHomeomorph_apply (a : Quiver.Total (Codiscrete X)) :
    arrowHomeomorph X a = (a.right.as, a.left.as) := (rfl)

@[simp]
theorem arrowHomeomorph_symm_apply (p : X × X) :
    (arrowHomeomorph X).symm p = ⟨⟨p.2⟩, ⟨p.1⟩, default⟩ := (rfl)

/-- Continuity of a prefunctor's arrow map into a pair groupoid is continuity of
its target and source coordinates. -/
theorem continuous_mapTotal_iff {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    (F : C ⥤q Codiscrete X) :
    Continuous F.mapTotal ↔ Continuous (fun a : Quiver.Total C ↦
      ((F.obj a.right).as, (F.obj a.left).as)) := by
  simpa only [Function.comp_def, arrowHomeomorph_apply, Prefunctor.mapTotal_left,
    Prefunctor.mapTotal_right] using
    (arrowHomeomorph X).isInducing.continuous_iff (f := F.mapTotal)

/-- The functor of pair groupoids induced by a continuous map is continuous on total arrows. -/
theorem continuous_mapTotal_functorOfFun {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) :
    Continuous (Codiscrete.functorOfFun f).toPrefunctor.mapTotal := by
  apply (continuous_mapTotal_iff Y _).mpr
  simpa only [Function.comp_def, arrowHomeomorph_apply, Functor.toPrefunctor_obj,
    Codiscrete.functorOfFun_obj] using
    (hf.comp (continuous_fst.comp (arrowHomeomorph X).continuous)).prodMk
      (hf.comp (continuous_snd.comp (arrowHomeomorph X).continuous))

/-- The pair groupoid on any topological space is a topological groupoid. -/
instance isTopologicalGroupoid : IsTopologicalGroupoid (Codiscrete X) where
  continuous_source := (objectHomeomorph X).symm.continuous.comp
    (continuous_snd.comp (arrowHomeomorph X).continuous)
  continuous_target := (objectHomeomorph X).symm.continuous.comp
    (continuous_fst.comp (arrowHomeomorph X).continuous)
  continuous_unit := by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    exact (objectHomeomorph X).continuous.prodMk (objectHomeomorph X).continuous
  continuous_inverse := by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    exact (continuous_snd.comp (arrowHomeomorph X).continuous).prodMk
      (continuous_fst.comp (arrowHomeomorph X).continuous)
  continuous_comp := by
    apply (arrowHomeomorph X).isInducing.continuous_iff.mpr
    have h : Continuous (fun p :
        {p : Quiver.Total (Codiscrete X) × Quiver.Total (Codiscrete X) //
          p.1.right = p.2.left} ↦
        ((arrowHomeomorph X p.val.2).1, (arrowHomeomorph X p.val.1).2)) := by fun_prop
    simpa only [Function.comp_def, arrowHomeomorph_apply,
      Quiver.Total.comp_left, Quiver.Total.comp_right] using h

instance instT2SpaceObjects [T2Space X] : T2Space (Codiscrete X) :=
  (objectHomeomorph X).symm.t2Space

instance instT2SpaceArrows [T2Space X] : T2Space (Quiver.Total (Codiscrete X)) :=
  (arrowHomeomorph X).symm.t2Space

instance instCompactSpaceArrows [CompactSpace X] : CompactSpace (Quiver.Total (Codiscrete X)) :=
  (arrowHomeomorph X).symm.compactSpace

instance instSecondCountableTopologyObjects [SecondCountableTopology X] :
    SecondCountableTopology (Codiscrete X) :=
  (objectHomeomorph X).isInducing.secondCountableTopology

instance instSecondCountableTopologyArrows [SecondCountableTopology X] :
    SecondCountableTopology (Quiver.Total (Codiscrete X)) :=
  (arrowHomeomorph X).isInducing.secondCountableTopology

/-- Composable arrows, in categorical order, have coordinates `(z, y, x)` when they run
from `x` to `y` and then from `y` to `z`. The topology is the inherited subspace topology. -/
def composablePairsHomeomorph :
    {p : Quiver.Total (Codiscrete X) × Quiver.Total (Codiscrete X) //
      p.1.right = p.2.left} ≃ₜ X × X × X where
  toFun p := ((arrowHomeomorph X p.val.2).1,
    (arrowHomeomorph X p.val.1).1, (arrowHomeomorph X p.val.1).2)
  invFun p := ⟨((arrowHomeomorph X).symm (p.2.1, p.2.2),
    (arrowHomeomorph X).symm (p.1, p.2.1)), rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩
    cases h
    rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem composablePairsHomeomorph_apply
    (p : {p : Quiver.Total (Codiscrete X) × Quiver.Total (Codiscrete X) //
      p.1.right = p.2.left}) :
    composablePairsHomeomorph X p =
      (p.val.2.right.as, p.val.1.right.as, p.val.1.left.as) := (rfl)

@[simp]
theorem composablePairsHomeomorph_symm_apply (p : X × X × X) :
    (composablePairsHomeomorph X).symm p =
      ⟨(⟨⟨p.2.2⟩, ⟨p.2.1⟩, default⟩, ⟨⟨p.2.1⟩, ⟨p.1⟩, default⟩), rfl⟩ := (rfl)

/-- A source fibre of the pair groupoid is homeomorphic to the object space, by taking the
target of an arrow. -/
def sourceFiberHomeomorph (x : Codiscrete X) :
    {a : Quiver.Total (Codiscrete X) // a.left = x} ≃ₜ X where
  toFun a := a.val.right.as
  invFun y := ⟨⟨x, ⟨y⟩, default⟩, rfl⟩
  left_inv a := by
    rcases a with ⟨⟨y, z, f⟩, h⟩
    dsimp only at h
    subst y
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    simpa only [Function.comp_def, arrowHomeomorph_apply] using
      continuous_fst.comp ((arrowHomeomorph X).continuous.comp continuous_subtypeVal)
  continuous_invFun := by
    rcases x with ⟨x⟩
    have h : Continuous (fun y : X ↦
        (⟨⟨x⟩, ⟨y⟩, default⟩ : Quiver.Total (Codiscrete X))) := by
      simpa only [Function.comp_def, arrowHomeomorph_symm_apply, id_eq] using
        (arrowHomeomorph X).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x)))
    exact h.subtype_mk _

@[simp]
theorem sourceFiberHomeomorph_apply (x : Codiscrete X)
    (a : {a : Quiver.Total (Codiscrete X) // a.left = x}) :
    sourceFiberHomeomorph X x a = a.val.right.as :=
  (rfl)

@[simp]
theorem coe_sourceFiberHomeomorph_symm_apply (x : Codiscrete X) (y : X) :
    ((sourceFiberHomeomorph X x).symm y).val = ⟨x, ⟨y⟩, default⟩ :=
  (rfl)

end PairGroupoid

namespace OneObjectGroupoid

variable (G : Type*) [TopologicalSpace G]

/-- The one-object category has the unique topology on its singleton object space. -/
instance instTopologicalSpaceObjects : TopologicalSpace (SingleObj G) :=
  inferInstanceAs (TopologicalSpace Unit)

/-- The arrow topology of a one-object category is the topology of its labels. -/
instance instTopologicalSpaceArrows : TopologicalSpace (Quiver.Total (SingleObj G)) :=
  .induced (fun a ↦ a.hom) inferInstance

/-- Total arrows of the one-object quiver recover the original label space. -/
def arrowHomeomorph : Quiver.Total (SingleObj G) ≃ₜ G where
  toFun a := a.hom
  invFun g := ⟨SingleObj.star G, SingleObj.star G, g⟩
  left_inv := by rintro ⟨x, y, g⟩; cases x; cases y; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem arrowHomeomorph_apply (a : Quiver.Total (SingleObj G)) :
    arrowHomeomorph G a = a.hom := (rfl)

@[simp]
theorem arrowHomeomorph_symm_apply (g : G) :
    (arrowHomeomorph G).symm g = ⟨SingleObj.star G, SingleObj.star G, g⟩ := (rfl)

/-- Continuity of a prefunctor's arrow map into a one-object quiver is continuity of
its arrow labels. -/
theorem continuous_mapTotal_iff {C : Type*} [Quiver C] [TopologicalSpace (Quiver.Total C)]
    (F : C ⥤q SingleObj G) :
    Continuous F.mapTotal ↔ Continuous (fun a : Quiver.Total C ↦ (F.map a.hom : G)) := by
  simpa only [Function.comp_def, arrowHomeomorph_apply, Prefunctor.mapTotal_hom] using
    (arrowHomeomorph G).isInducing.continuous_iff (f := F.mapTotal)

/-- All pairs of labels are composable over the single object. The order here is
categorical: the first label is traversed first. -/
def composablePairsHomeomorph :
    {p : Quiver.Total (SingleObj G) × Quiver.Total (SingleObj G) //
      p.1.right = p.2.left} ≃ₜ G × G where
  toFun p := (arrowHomeomorph G p.val.1, arrowHomeomorph G p.val.2)
  invFun p := ⟨((arrowHomeomorph G).symm p.1, (arrowHomeomorph G).symm p.2), rfl⟩
  left_inv := by
    rintro ⟨⟨⟨x, y, h⟩, ⟨y', z, g⟩⟩, _⟩
    cases x; cases y; cases y'; cases z
    rfl
  right_inv _ := rfl
  continuous_toFun := ((arrowHomeomorph G).continuous.comp
    (continuous_fst.comp continuous_subtypeVal)).prodMk
    ((arrowHomeomorph G).continuous.comp (continuous_snd.comp continuous_subtypeVal))
  continuous_invFun := (((arrowHomeomorph G).symm.continuous.comp continuous_fst).prodMk
    ((arrowHomeomorph G).symm.continuous.comp continuous_snd)).subtype_mk _

@[simp]
theorem composablePairsHomeomorph_apply
    (p : {p : Quiver.Total (SingleObj G) × Quiver.Total (SingleObj G) //
      p.1.right = p.2.left}) :
    composablePairsHomeomorph G p = (p.val.1.hom, p.val.2.hom) := (rfl)

@[simp]
theorem composablePairsHomeomorph_symm_apply (p : G × G) :
    (composablePairsHomeomorph G).symm p =
      ⟨((arrowHomeomorph G).symm p.1, (arrowHomeomorph G).symm p.2), rfl⟩ := (rfl)

/-- Categorical composition reverses the order of the two labels. Thus the geometric
product `gh`, first `h` and then `g`, is the original monoid product `g * h`. -/
@[simp high]
theorem arrowHomeomorph_comp [Monoid G]
    (a b : Quiver.Total (SingleObj G)) (h : a.right = b.left) :
    arrowHomeomorph G (a.comp b h) = arrowHomeomorph G b * arrowHomeomorph G a := by
  cases h
  simp [Quiver.Total.comp_def, arrowHomeomorph_apply, SingleObj.comp_as_mul,
    SingleObj.id_as_one]

/-- Inversion of an arrow inverts its group label. -/
@[simp high]
theorem arrowHomeomorph_inverse [Group G] (a : Quiver.Total (SingleObj G)) :
    arrowHomeomorph G ⟨a.right, a.left, inv a.hom⟩ = (arrowHomeomorph G a)⁻¹ := by
  simp [SingleObj.inv_as_inv]

instance instDiscreteTopologyArrows [DiscreteTopology G] :
    DiscreteTopology (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.discreteTopology

instance instT2SpaceArrows [T2Space G] : T2Space (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).symm.t2Space

instance instSecondCountableTopologyArrows [SecondCountableTopology G] :
    SecondCountableTopology (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isInducing.secondCountableTopology

instance instCompactSpaceArrows [CompactSpace G] : CompactSpace (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).symm.compactSpace

instance instT0SpaceArrows [T0Space G] : T0Space (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.t0Space

instance instT1SpaceArrows [T1Space G] : T1Space (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.t1Space

instance instRegularSpaceArrows [RegularSpace G] : RegularSpace (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.regularSpace

instance instFirstCountableTopologyArrows [FirstCountableTopology G] :
    FirstCountableTopology (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.firstCountableTopology

instance instMetrizableSpaceArrows [TopologicalSpace.MetrizableSpace G] :
    TopologicalSpace.MetrizableSpace (Quiver.Total (SingleObj G)) :=
  (arrowHomeomorph G).isEmbedding.metrizableSpace

/-- For a discrete label space, the source map of `SingleObj G` is a local homeomorphism. -/
theorem isLocalHomeomorph_source [DiscreteTopology G] :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total (SingleObj G) → SingleObj G) :=
  isLocalHomeomorph_of_discreteTopology

/-- For a discrete label space, the target map of `SingleObj G` is a local homeomorphism. -/
theorem isLocalHomeomorph_target [DiscreteTopology G] :
    IsLocalHomeomorph (Quiver.Total.right : Quiver.Total (SingleObj G) → SingleObj G) :=
  isLocalHomeomorph_of_discreteTopology

/-- For a compact label space, the source-target map of `SingleObj G` is proper. -/
theorem isProperMap_source_target [CompactSpace G] :
    IsProperMap fun a : Quiver.Total (SingleObj G) ↦ (a.left, a.right) :=
  (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _).isProperMap

/-- The identity arrows of `SingleObj G` form a closed subset of `Quiver.Total (SingleObj G)`
if and only if `{1}` is closed in `G`. -/
@[simp]
theorem isClosed_range_unit_iff [Monoid G] :
    IsClosed (Set.range fun x : SingleObj G ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (SingleObj G))) ↔
      IsClosed ({(1 : G)} : Set G) := by
  have himg : arrowHomeomorph G ''
      (Set.range fun x : SingleObj G ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total (SingleObj G))) =
      ({(1 : G)} : Set G) := by
    rw [← Set.range_comp]
    exact Set.range_eq_singleton fun x ↦ by
      simp only [Function.comp_apply, arrowHomeomorph_apply, SingleObj.id_as_one]
  rw [← (arrowHomeomorph G).isClosed_image, himg]

end OneObjectGroupoid

namespace OneObjectGroupoid

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A topological group is a topological groupoid over one point, with its original arrow
topology and its original geometric multiplication. -/
instance isTopologicalGroupoid : IsTopologicalGroupoid (SingleObj G) where
  continuous_source := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  continuous_target := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  continuous_unit := continuous_of_const fun x y ↦ by
    cases Subsingleton.elim x y
    rfl
  continuous_inverse := by
    apply (arrowHomeomorph G).isInducing.continuous_iff.mpr
    simpa only [Function.comp_def, arrowHomeomorph_inverse, Pi.inv_def] using
      (arrowHomeomorph G).continuous.inv
  continuous_comp := by
    apply (arrowHomeomorph G).isInducing.continuous_iff.mpr
    convert
      ((arrowHomeomorph G).continuous.comp (continuous_snd.comp continuous_subtypeVal)).mul
        ((arrowHomeomorph G).continuous.comp (continuous_fst.comp continuous_subtypeVal)) using 1
    funext p
    exact arrowHomeomorph_comp G p.val.1 p.val.2 p.property

end OneObjectGroupoid
end TauCeti

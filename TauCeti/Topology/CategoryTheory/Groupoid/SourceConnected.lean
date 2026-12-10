/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import TauCeti.Topology.CategoryTheory.Subgroupoid
public import TauCeti.Topology.CategoryTheory.Groupoid.Examples

/-!
# The source-connected component of a topological groupoid

The component of the unit in each source fibre determines a wide subgroupoid,
`TauCeti.sourceConnectedComponent`. Right translation identifies the component of a unit with
the component of the translating arrow. This proves closure under composition and inversion
without separation or local connectedness assumptions.

The source slices of this subgroupoid are connected in the inherited topology. Moreover, it is
the largest subgroupoid with connected source slices. Continuous functors preserve it.
These constructions use connected components of the source fibres, rather than components of
the total arrow space.
-/

public section

open CategoryTheory Topology Set

namespace TauCeti

section Components

variable (C : Type*) [Category C] [TopologicalSpace (Quiver.Total C)]

/-- The connected component of the unit in the source fibre over `x`, viewed as a subset of
the total arrow space. -/
noncomputable def sourceComponent (x : C) : Set (Quiver.Total C) :=
  connectedComponentIn {a | a.left = x} ⟨x, x, 𝟙 x⟩

/-- Membership in the source component is membership in the component of the unit in the
source-fibre subtype. -/
theorem mem_sourceComponent_iff (x : C) (a : {a : Quiver.Total C // a.left = x}) :
    a.val ∈ sourceComponent C x ↔
      a ∈ connectedComponent (⟨⟨x, x, 𝟙 x⟩, rfl⟩ : {a : Quiver.Total C // a.left = x}) := by
  rw [sourceComponent, connectedComponentIn_eq_image (rfl :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total C) ∈ {a | a.left = x})]
  exact Subtype.val_injective.mem_set_image

/-- Every arrow in the source component over `x` has source `x`. -/
theorem sourceComponent_subset (x : C) : sourceComponent C x ⊆ {a | a.left = x} :=
  connectedComponentIn_subset _ _

/-- The unit belongs to its source component. -/
@[simp]
theorem unit_mem_sourceComponent (x : C) :
    (⟨x, x, 𝟙 x⟩ : Quiver.Total C) ∈ sourceComponent C x :=
  mem_connectedComponentIn rfl

/-- A source component is connected in the total arrow space. -/
theorem isConnected_sourceComponent (x : C) : IsConnected (sourceComponent C x) :=
  isConnected_connectedComponentIn_iff.mpr rfl

/-- A groupoid is source-connected if every source fibre is connected in its subspace topology.
This predicate uses no topology on individual hom types. -/
def IsSourceConnected : Prop :=
  ∀ x : C, IsConnected {a : Quiver.Total C | a.left = x}

/-- Source-connectedness says that each source component is its entire source fibre. -/
theorem isSourceConnected_iff_sourceComponent_eq :
    IsSourceConnected C ↔ ∀ x : C, sourceComponent C x = {a | a.left = x} := by
  constructor
  · intro h x
    exact subset_antisymm (sourceComponent_subset C x)
      ((h x).isPreconnected.subset_connectedComponentIn rfl Subset.rfl)
  · intro h x
    rw [← h x]
    exact isConnected_sourceComponent C x

end Components

namespace IsTopologicalGroupoid

variable (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]

/-- Precomposition by a fixed arrow is continuous on the source fibre over its target. -/
theorem continuous_comp_const_left (g : Quiver.Total C) :
    Continuous (fun a : {a : Quiver.Total C // a.left = g.right} ↦
      g.comp a.val a.property.symm) :=
  continuous_comp.comp
    ((continuous_const.prodMk continuous_subtypeVal).subtype_mk fun a ↦ a.property.symm)

/-- Right translation by `g` in geometric multiplication order, namely precomposition by `g`
in categorical order, is a homeomorphism from the source fibre over its target to the source
fibre over its source. -/
noncomputable def rightMulHomeomorph (g : Quiver.Total C) :
    {a : Quiver.Total C // a.left = g.right} ≃ₜ {a : Quiver.Total C // a.left = g.left} where
  toFun a := ⟨g.comp a.val a.property.symm, Quiver.Total.comp_left ..⟩
  invFun b := ⟨(⟨g.right, g.left, inv g.hom⟩ : Quiver.Total C).comp b.val b.property.symm,
    Quiver.Total.comp_left ..⟩
  left_inv a := Subtype.ext (Quiver.Total.inv_comp_comp g a.val a.property.symm _)
  right_inv b := Subtype.ext (Quiver.Total.comp_inv_comp g b.val b.property.symm _)
  continuous_toFun := (continuous_comp_const_left C g).subtype_mk _
  continuous_invFun :=
    (continuous_comp_const_left C ⟨g.right, g.left, inv g.hom⟩).subtype_mk _

@[simp]
theorem coe_rightMulHomeomorph_apply (g : Quiver.Total C)
    (a : {a : Quiver.Total C // a.left = g.right}) :
    (rightMulHomeomorph C g a).val = g.comp a.val a.property.symm :=
  (rfl)

@[simp]
theorem coe_rightMulHomeomorph_symm_apply (g : Quiver.Total C)
    (a : {a : Quiver.Total C // a.left = g.left}) :
    ((rightMulHomeomorph C g).symm a).val =
      (⟨g.right, g.left, inv g.hom⟩ : Quiver.Total C).comp a.val a.property.symm :=
  (rfl)

@[simp]
theorem rightMulHomeomorph_apply_unit (g : Quiver.Total C) :
    rightMulHomeomorph C g ⟨⟨g.right, g.right, 𝟙 g.right⟩, rfl⟩ = ⟨g, rfl⟩ :=
  Subtype.ext g.comp_unit

/-- Right translation sends the unit component into the component of the translating arrow
in its source fibre. -/
theorem rightMul_mem_connectedComponent (g : Quiver.Total C)
    {a : {a : Quiver.Total C // a.left = g.right}}
    (ha : a.val ∈ sourceComponent C g.right) :
    rightMulHomeomorph C g a ∈
      connectedComponent (⟨g, rfl⟩ : {a : Quiver.Total C // a.left = g.left}) := by
  have h := (rightMulHomeomorph C g).continuous.mapsTo_connectedComponent
    (⟨⟨g.right, g.right, 𝟙 g.right⟩, rfl⟩ : {a : Quiver.Total C // a.left = g.right})
    ((mem_sourceComponent_iff C g.right a).mp ha)
  simpa only [rightMulHomeomorph_apply_unit] using h

/-- Composing arrows in the unit components of their source fibres stays in the unit
component. -/
theorem comp_mem_sourceComponent {a b : Quiver.Total C} (h : a.right = b.left)
    (ha : a ∈ sourceComponent C a.left) (hb : b ∈ sourceComponent C b.left) :
    a.comp b h ∈ sourceComponent C a.left := by
  have hb' : b ∈ sourceComponent C a.right := h.symm ▸ hb
  have hc := rightMul_mem_connectedComponent C a (a := ⟨b, h.symm⟩) hb'
  rw [← connectedComponent_eq ((mem_sourceComponent_iff C a.left ⟨a, rfl⟩).mp ha)] at hc
  exact (mem_sourceComponent_iff C a.left _).mpr hc

/-- Inverting an arrow in its source unit component gives an arrow in the source unit
component at the other endpoint. -/
theorem inv_mem_sourceComponent {a : Quiver.Total C} (ha : a ∈ sourceComponent C a.left) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C) ∈ sourceComponent C a.right := by
  let b : Quiver.Total C := ⟨a.right, a.left, inv a.hom⟩
  have hc := rightMul_mem_connectedComponent C b (a := ⟨a, rfl⟩) ha
  have he : rightMulHomeomorph C b ⟨a, rfl⟩ = ⟨⟨a.right, a.right, 𝟙 a.right⟩, rfl⟩ :=
    Subtype.ext (Quiver.Total.inv_comp_self a)
  rw [he] at hc
  exact (mem_sourceComponent_iff C a.right ⟨b, rfl⟩).mpr
    ((connectedComponent_eq hc) ▸ mem_connectedComponent)

/-- An arrow belongs to its source unit component exactly when its inverse does. -/
@[simp]
theorem inv_mem_sourceComponent_iff (a : Quiver.Total C) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C) ∈ sourceComponent C a.right ↔
      a ∈ sourceComponent C a.left := by
  constructor
  · intro h
    simpa only [IsIso.inv_inv] using
      inv_mem_sourceComponent C (a := ⟨a.right, a.left, inv a.hom⟩) h
  · exact inv_mem_sourceComponent C

end IsTopologicalGroupoid

section Subgroupoid

variable (C : Type*) [Groupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]

/-- The wide subgroupoid consisting of the unit component in every source fibre. -/
noncomputable def sourceConnectedComponent : Subgroupoid C where
  arrows x y := {f | (⟨x, y, f⟩ : Quiver.Total C) ∈ sourceComponent C x}
  inv hf := by
    simpa only [Set.mem_ofPred_eq, Groupoid.inv_eq_inv] using
      IsTopologicalGroupoid.inv_mem_sourceComponent C (a := ⟨_, _, _⟩) hf
  mul hf _ hg := by
    simpa only [Set.mem_ofPred_eq, Quiver.Total.mk_comp_mk] using
      IsTopologicalGroupoid.comp_mem_sourceComponent C (a := ⟨_, _, _⟩) (b := ⟨_, _, _⟩)
        rfl hf hg

/-- The arrows of the source-connected component are exactly those in the source unit
components of the original groupoid. -/
@[simp]
theorem mem_sourceConnectedComponent_arrows {x y : C} (f : x ⟶ y) :
    f ∈ (sourceConnectedComponent C).arrows x y ↔
      (⟨x, y, f⟩ : Quiver.Total C) ∈ sourceComponent C x :=
  Iff.rfl

/-- The source-connected component contains every object. -/
theorem sourceConnectedComponent_isWide : (sourceConnectedComponent C).IsWide :=
  ⟨unit_mem_sourceComponent C⟩

/-- The source slice of the component subgroupoid is precisely the corresponding connected
component, as a subset of the original total arrow space. -/
theorem sourceConnectedComponent_source_slice (x : C) :
    {a : Quiver.Total C | a.left = x ∧
      a.hom ∈ (sourceConnectedComponent C).arrows a.left a.right} = sourceComponent C x := by
  ext a
  constructor
  · rintro ⟨rfl, ha⟩
    exact ha
  · intro ha
    have hs := sourceComponent_subset C x ha
    subst x
    exact ⟨rfl, ha⟩

/-- The component subgroupoid is source-connected for its inherited topologies. -/
theorem isSourceConnected_sourceConnectedComponent :
    IsSourceConnected (sourceConnectedComponent C).objs := by
  intro x
  refine ⟨⟨⟨x, x, 𝟙 x⟩, rfl⟩, ?_⟩
  apply (sourceConnectedComponent C).isEmbedding_mapTotal_hom.isInducing.isPreconnected_image.mp
  rw [Subgroupoid.image_sourceFiber, sourceConnectedComponent_source_slice]
  exact (isConnected_sourceComponent C x.val).isPreconnected

variable {C} in
/-- Every subgroupoid whose source slices are connected is contained in the
source-connected component. -/
theorem _root_.CategoryTheory.Subgroupoid.le_sourceConnectedComponent
    (S : Subgroupoid C)
    (hc : IsSourceConnected S.objs) : S ≤ sourceConnectedComponent C := by
  rw [Subgroupoid.le_iff]
  intro x y f hf
  have h := (hc ⟨x, S.mem_objs_of_src hf⟩).isPreconnected.image
    S.hom.toPrefunctor.mapTotal S.isEmbedding_mapTotal_hom.continuous.continuousOn
  rw [Subgroupoid.image_sourceFiber] at h
  exact h.subset_connectedComponentIn ⟨rfl, S.id_mem_of_src hf⟩
    (fun _ ha ↦ ha.1) ⟨rfl, hf⟩

/-- A groupoid is source-connected exactly when its source-connected component is the whole
groupoid. -/
theorem isSourceConnected_iff_sourceConnectedComponent_eq_top :
    IsSourceConnected C ↔ sourceConnectedComponent C = ⊤ := by
  rw [isSourceConnected_iff_sourceComponent_eq]
  constructor
  · intro h
    apply top_unique
    rw [Subgroupoid.le_iff]
    intro x y f _
    simp [h x]
  · intro h x
    apply subset_antisymm (sourceComponent_subset C x)
    rintro ⟨y, z, f⟩ rfl
    have hf : f ∈ (sourceConnectedComponent C).arrows y z := by
      rw [h]
      exact Subgroupoid.mem_top f
    exact hf

end Subgroupoid

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section Category

variable {C D : Type*} [Category C] [Category D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]

/-- A functor continuous on total arrows preserves the unit components of source fibres. -/
theorem mapsTo_sourceComponent (F : C ⥤ D) (hF : Continuous F.toPrefunctor.mapTotal) (x : C) :
    MapsTo F.toPrefunctor.mapTotal (sourceComponent C x) (sourceComponent D (F.obj x)) := by
  have h := (isConnected_sourceComponent C x).isPreconnected.image _ hF.continuousOn
  have hu : (⟨F.obj x, F.obj x, 𝟙 (F.obj x)⟩ : Quiver.Total D) ∈
      F.toPrefunctor.mapTotal '' sourceComponent C x := by
    exact ⟨⟨x, x, 𝟙 x⟩, unit_mem_sourceComponent C x, by simp⟩
  have hs : F.toPrefunctor.mapTotal '' sourceComponent C x ⊆
      {a : Quiver.Total D | a.left = F.obj x} := by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg F.obj (sourceComponent_subset C x ha)
  exact mapsTo_iff_image_subset.mpr (h.subset_connectedComponentIn hu hs)

end Category

variable {C D : Type*} [Groupoid C] [Groupoid D]
  [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
  [IsTopologicalGroupoid C] [IsTopologicalGroupoid D]

/-- The source-connected component is preserved by continuous functors, expressed as
containment in the inverse image subgroupoid. -/
theorem sourceConnectedComponent_le_comap (F : C ⥤ D)
    (hF : Continuous F.toPrefunctor.mapTotal) :
    sourceConnectedComponent C ≤ (sourceConnectedComponent D).comap F := by
  rw [Subgroupoid.le_iff]
  intro x y f hf
  exact F.mapsTo_sourceComponent hF x hf

end CategoryTheory.Functor

namespace TauCeti.PairGroupoid

variable (X : Type*) [TopologicalSpace X]

/-- In the pair groupoid, an arrow lies in the source unit component exactly when its two
endpoints lie in the same connected component of the object space. Thus the source-connected
component can discard arrows even when there is an arrow between every pair of objects. -/
theorem mem_sourceComponent_iff (x y : Codiscrete X) (f : x ⟶ y) :
    (⟨x, y, f⟩ : Quiver.Total (Codiscrete X)) ∈ sourceComponent (Codiscrete X) x ↔
      y.as ∈ connectedComponent x.as := by
  rw [TauCeti.mem_sourceComponent_iff (Codiscrete X) x ⟨⟨x, y, f⟩, rfl⟩]
  constructor
  · intro h
    simpa only [sourceFiberHomeomorph_apply] using
      (sourceFiberHomeomorph X x).continuous.mapsTo_connectedComponent _ h
  · intro h
    have he (z : Codiscrete X) (g : x ⟶ z) :
        (sourceFiberHomeomorph X x).symm z.as = ⟨⟨x, z, g⟩, rfl⟩ := by
      apply Subtype.ext
      rcases z with ⟨z⟩
      rw [coe_sourceFiberHomeomorph_symm_apply]
      exact congrArg (fun k : x ⟶ Codiscrete.mk z ↦
        (⟨x, ⟨z⟩, k⟩ : Quiver.Total (Codiscrete X))) (Subsingleton.elim _ _)
    simpa only [he y f, he x (𝟙 x)] using
      (sourceFiberHomeomorph X x).symm.continuous.mapsTo_connectedComponent x.as h

end TauCeti.PairGroupoid

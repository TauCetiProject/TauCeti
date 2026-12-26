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

The arrows lying in the source component of their source form a neighbourhood of every unit
when each unit has a neighbourhood meeting every source fibre in a preconnected set
(`TauCeti.IsTopologicalGroupoid.setOf_mem_sourceComponent_mem_nhds_unit`). If they form a
neighbourhood of every unit and the source map is open, they form an open subset of the total
arrow space (`TauCeti.IsTopologicalGroupoid.isOpen_setOf_mem_sourceComponent`). Then the
source-connected component is an open subgroupoid. These hypotheses hold for Lie groupoids.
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
  simpa only [coe_rightMulHomeomorph_apply] using
    (mem_sourceComponent_iff C a.left _).mpr hc

/-- Inverting an arrow in its source unit component gives an arrow in the source unit
component at the other endpoint. -/
theorem inv_mem_sourceComponent {a : Quiver.Total C} (ha : a ∈ sourceComponent C a.left) :
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C) ∈ sourceComponent C a.right := by
  let b : Quiver.Total C := ⟨a.right, a.left, inv a.hom⟩
  have hc := rightMul_mem_connectedComponent C b (a := ⟨a, rfl⟩) ha
  have he : rightMulHomeomorph C b ⟨a, rfl⟩ = ⟨⟨a.right, a.right, 𝟙 a.right⟩, rfl⟩ :=
    Subtype.ext (by
      simpa only [coe_rightMulHomeomorph_apply] using Quiver.Total.inv_comp_self a)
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

/-- If the unit at every object has a neighbourhood meeting each source fibre in a preconnected
set, then the arrows lying in the source component of their source form a neighbourhood of every
unit. -/
theorem setOf_mem_sourceComponent_mem_nhds_unit
    (hW : ∀ x : C, ∃ W ∈ 𝓝 (⟨x, x, 𝟙 x⟩ : Quiver.Total C),
      ∀ y : C, IsPreconnected (W ∩ {a | a.left = y}))
    (x : C) : {a : Quiver.Total C | a ∈ sourceComponent C a.left} ∈ 𝓝 ⟨x, x, 𝟙 x⟩ := by
  obtain ⟨W, hW, hWc⟩ := hW x
  have hu : ∀ᶠ a in 𝓝 (⟨x, x, 𝟙 x⟩ : Quiver.Total C),
      (⟨a.left, a.left, 𝟙 a.left⟩ : Quiver.Total C) ∈ W :=
    ((continuous_unit.comp continuous_source).tendsto (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) hW
  filter_upwards [hW, hu] with a ha hua
  exact (hWc a.left).subset_connectedComponentIn ⟨hua, rfl⟩ inter_subset_right ⟨ha, rfl⟩

/-- **The source-connected component is open.** In a topological groupoid with open source map,
suppose that the arrows lying in the source component of their source form a neighbourhood of
every unit. Then they form an open subset of the total arrow space. -/
theorem isOpen_setOf_mem_sourceComponent
    (hs : IsOpenMap (Quiver.Total.left : Quiver.Total C → C))
    (hunit : ∀ x : C,
      {a : Quiver.Total C | a ∈ sourceComponent C a.left} ∈ 𝓝 ⟨x, x, 𝟙 x⟩) :
    IsOpen {a : Quiver.Total C | a ∈ sourceComponent C a.left} := by
  set S := {a : Quiver.Total C | a ∈ sourceComponent C a.left}
  refine isOpen_iff_mem_nhds.2 fun a ha ↦ ?_
  -- Inside the source fibre over `a.left`, the arrows at which `S` is a neighbourhood form an
  -- open set containing the unit and closed in the component of the unit, so they contain it.
  let u : Set {b : Quiver.Total C // b.left = a.left} := {b | S ∈ 𝓝 b.val}
  have hu : IsOpen u := by
    simp_rw [u, ← mem_interior_iff_mem_nhds]
    exact isOpen_interior.preimage continuous_subtypeVal
  suffices h : connectedComponent ⟨⟨a.left, a.left, 𝟙 a.left⟩, rfl⟩ ⊆ u from
    h ((mem_sourceComponent_iff C a.left ⟨a, rfl⟩).mp ha)
  refine isPreconnected_connectedComponent.subset_of_closure_inter_subset hu
    ⟨_, mem_connectedComponent, hunit a.left⟩ fun b ⟨hbu, _⟩ ↦ ?_
  -- Write `b` as an arrow `b'` of `u` near `b` followed by `(b'⁻¹ ≫ b)`, which is near the unit at
  -- `b.right`; composites of arrows near `b'` with arrows near that unit stay in `S`.
  let e : {b' : Quiver.Total C // b'.left = a.left} → Quiver.Total C := fun b' ↦
    let k := (⟨b.val.right, b.val.left, inv b.val.hom⟩ : Quiver.Total C).comp b'.val
      (b.property.trans b'.property.symm)
    ⟨k.right, k.left, inv k.hom⟩
  have he : Filter.Tendsto e (𝓝 b) (𝓝 ⟨b.val.right, b.val.right, 𝟙 b.val.right⟩) := by
    have hk := (tendsto_const_nhds (x := (⟨b.val.right, b.val.left, inv b.val.hom⟩ :
      Quiver.Total C))).totalComp continuous_subtypeVal.continuousAt
      (fun b' ↦ b.property.trans b'.property.symm) rfl
    rw [Quiver.Total.inv_comp_self] at hk
    have hk' := (continuous_inverse.tendsto _).comp hk
    rw [IsIso.inv_id] at hk'
    exact hk'
  obtain ⟨b', hb'u, hb'e⟩ :=
    ((mem_closure_iff_frequently.1 hbu).and_eventually (he.eventually
      (eventually_mem_nhds_iff.2 (hunit b.val.right)))).exists
  have hcomp := eventually_exists_comp_eq hs (Quiver.Total.comp_right _ _ _).symm hb'u hb'e
  rw [Quiver.Total.comp_inv_inv_comp] at hcomp
  filter_upwards [hcomp] with c ⟨c₁, hc₁, c₂, hc₂, h₁₂, hc⟩
  subst hc
  simpa only [S, Set.mem_ofPred_eq, Quiver.Total.comp_left] using
    comp_mem_sourceComponent C h₁₂ hc₁ hc₂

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

/-- The total arrows of the source-connected component are the arrows lying in the source
component of their source. -/
theorem setOf_mem_sourceConnectedComponent_arrows :
    {a : Quiver.Total C | a.hom ∈ (sourceConnectedComponent C).arrows a.left a.right} =
      {a | a ∈ sourceComponent C a.left} :=
  Set.ext fun a ↦ mem_sourceConnectedComponent_arrows C a.hom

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
  have h := hF.continuousOn.mapsTo_connectedComponentIn
    (s := {a : Quiver.Total C | a.left = x}) (a := ⟨x, x, 𝟙 x⟩) rfl
  have hs : F.toPrefunctor.mapTotal '' {a : Quiver.Total C | a.left = x} ⊆
      {a : Quiver.Total D | a.left = F.obj x} := by
    rintro _ ⟨a, ha, rfl⟩
    exact congrArg F.obj ha
  intro a ha
  simpa [sourceComponent] using connectedComponentIn_mono _ hs (h ha)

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

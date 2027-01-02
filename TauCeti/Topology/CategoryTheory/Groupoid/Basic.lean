/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.CategoryTheory.Category.QuiverTotal
public import TauCeti.Topology.Maps.LocalSections

/-!
# Topological groupoids on total arrows

`TauCeti.IsTopologicalGroupoid` records continuity of the structure maps of a categorical
groupoid, with separate topologies on objects and total arrows. Composable pairs have the
subspace topology from the product of total-arrow spaces. There is no topology on individual
hom types and no separation assumption on the arrow space.

Inversion is a homeomorphism, units embed the object space, and openness of source and target
are equivalent, as is their being local homeomorphisms. Composites of converging families of
composable arrows converge to the composite of the limits
(`Filter.Tendsto.totalComp`), so a composite of arrows depending continuously on a point is
continuous where they are composable (`ContinuousAt.dite_totalComp`). These facts let smooth
groupoids use the same topology when their smooth structure is forgotten.

When the source is an open map, composition is open: every arrow near a composite `a ≫ b` is a
composite of an arrow near `a` with an arrow near `b` (`TauCeti.eventually_exists_comp_eq`). The
proof factors a nearby arrow through an arrow near `a` with the same source.

Composition follows categorical order: `a.comp b h` first traverses `a`, then `b`.
Thus the product written `gh` in the opposite, geometric order is `h.comp g`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.1.
-/

public section

open CategoryTheory Topology

namespace TauCeti

/-- A groupoid with continuous source, target, units, inversion and composition on the
subspace of composable pairs of total arrows. The topology on arrows is supplied separately;
it need not be the disjoint-union topology of the hom types. -/
class IsTopologicalGroupoid (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] : Prop where
  /-- Source is continuous. -/
  continuous_source : Continuous (Quiver.Total.left : Quiver.Total C → C)
  /-- Target is continuous. -/
  continuous_target : Continuous (Quiver.Total.right : Quiver.Total C → C)
  /-- Units are continuous. -/
  continuous_unit : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)
  /-- Inversion is continuous. -/
  continuous_inverse : Continuous fun a : Quiver.Total C ↦
    (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C)
  /-- Composition is continuous on the subspace of composable pairs. -/
  continuous_comp : Continuous fun p :
    {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} ↦
      p.val.1.comp p.val.2 p.property

attribute [fun_prop] IsTopologicalGroupoid.continuous_source
  IsTopologicalGroupoid.continuous_target IsTopologicalGroupoid.continuous_unit
  IsTopologicalGroupoid.continuous_inverse IsTopologicalGroupoid.continuous_comp

namespace IsTopologicalGroupoid

variable (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]
  [IsTopologicalGroupoid C]

/-- Inversion exchanges source and target without changing the topology of the arrow space. -/
noncomputable def inverseHomeomorph : Quiver.Total C ≃ₜ Quiver.Total C where
  toFun a := ⟨a.right, a.left, inv a.hom⟩
  invFun a := ⟨a.right, a.left, inv a.hom⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp
  continuous_toFun := continuous_inverse
  continuous_invFun := continuous_inverse

@[simp]
theorem inverseHomeomorph_apply (a : Quiver.Total C) :
    inverseHomeomorph C a = ⟨a.right, a.left, inv a.hom⟩ := (rfl)

@[simp]
theorem inverseHomeomorph_symm_apply (a : Quiver.Total C) :
    (inverseHomeomorph C).symm a = ⟨a.right, a.left, inv a.hom⟩ := (rfl)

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

/-- The object topology is exactly the topology induced by the unit map. -/
theorem isEmbedding_unit :
    Topology.IsEmbedding (fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :=
  Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_source continuous_unit

/-- Source is open if and only if target is open; neither is required by the definition
of a topological groupoid. -/
theorem isOpenMap_source_iff_target :
    IsOpenMap (Quiver.Total.left : Quiver.Total C → C) ↔
      IsOpenMap (Quiver.Total.right : Quiver.Total C → C) := by
  constructor <;> intro h
  · exact h.comp (inverseHomeomorph C).isOpenMap
  · exact h.comp (inverseHomeomorph C).isOpenMap

/-- Source is a local homeomorphism if and only if target is, since inversion exchanges them. -/
theorem isLocalHomeomorph_source_iff_target :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C) ↔
      IsLocalHomeomorph (Quiver.Total.right : Quiver.Total C → C) := by
  constructor <;> intro h
  · exact h.comp (inverseHomeomorph C).isLocalHomeomorph
  · exact h.comp (inverseHomeomorph C).isLocalHomeomorph

/-- Continuous local source sections through every arrow make target open, by inversion.
Source itself is open by `IsOpenMap.of_local_sections`. For a Lie groupoid these sections
are supplied by the source-submersion charts. -/
theorem isOpenMap_target_of_local_source_sections
    (h : ∀ a : Quiver.Total C, ∃ σ : C → Quiver.Total C,
      ContinuousAt σ a.left ∧ σ a.left = a ∧
        (∀ᶠ x in 𝓝 a.left, (σ x).left = x)) :
    IsOpenMap (Quiver.Total.right : Quiver.Total C → C) :=
  (isOpenMap_source_iff_target C).mp (.of_local_sections h)

end IsTopologicalGroupoid

/-- In a topological groupoid, composites of composable arrows converging to `a` and `b` converge
to `a ≫ b`. -/
theorem _root_.Filter.Tendsto.totalComp {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {α : Type*} {l : Filter α} {u v : α → Quiver.Total C} {a b : Quiver.Total C}
    (hu : Filter.Tendsto u l (𝓝 a)) (hv : Filter.Tendsto v l (𝓝 b))
    (h : ∀ x, (u x).right = (v x).left) (h₀ : a.right = b.left) :
    Filter.Tendsto (fun x ↦ (u x).comp (v x) (h x)) l (𝓝 (a.comp b h₀)) :=
  (IsTopologicalGroupoid.continuous_comp.tendsto
    (⟨(a, b), h₀⟩ : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left})).comp
      ((tendsto_subtype_rng (f := fun x ↦ ⟨(u x, v x), h x⟩)).2 (hu.prodMk_nhds hv))

section Mk

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C] {X : Type*} [TopologicalSpace X]
  {x y z : X → C} {s : Set X}

/-- In a topological groupoid, composites `f p ≫ g p` of arrows depending continuously on `p ∈ s`
depend continuously on `p ∈ s`. -/
theorem _root_.ContinuousOn.totalMk_comp {f : ∀ p, x p ⟶ y p} {g : ∀ p, y p ⟶ z p}
    (hf : ContinuousOn (fun p ↦ (⟨_, _, f p⟩ : Quiver.Total C)) s)
    (hg : ContinuousOn (fun p ↦ (⟨_, _, g p⟩ : Quiver.Total C)) s) :
    ContinuousOn (fun p ↦ (⟨_, _, f p ≫ g p⟩ : Quiver.Total C)) s := fun p hp ↦ by
  have h := (hf p hp).totalComp (hg p hp) (fun _ ↦ rfl) rfl
  simp only [Quiver.Total.mk_comp_mk] at h
  exact h

/-- In a topological groupoid, the inverses of isomorphisms depending continuously on `p ∈ s`
depend continuously on `p ∈ s`. -/
theorem _root_.ContinuousOn.totalMk_iso_inv {e : ∀ p, x p ≅ y p}
    (he : ContinuousOn (fun p ↦ (⟨_, _, (e p).hom⟩ : Quiver.Total C)) s) :
    ContinuousOn (fun p ↦ (⟨_, _, (e p).inv⟩ : Quiver.Total C)) s := by
  simpa only [Function.comp_def, IsIso.Iso.inv_hom] using
    IsTopologicalGroupoid.continuous_inverse.comp_continuousOn he

end Mk

/-- In a topological groupoid, if `u` and `v` are continuous at `x` and composable near `x`, the
composite `u x' ≫ v x'`, defined by an arbitrary `w x'` where it does not make sense, is
continuous at `x`. -/
theorem _root_.ContinuousAt.dite_totalComp {C : Type*} [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]
    {X : Type*} [TopologicalSpace X] {u v w : X → Quiver.Total C} {x : X}
    [∀ x', Decidable ((u x').right = (v x').left)]
    (hu : ContinuousAt u x) (hv : ContinuousAt v x)
    (h : ∀ᶠ x' in 𝓝 x, (u x').right = (v x').left) :
    ContinuousAt
      (fun x' ↦ if h : (u x').right = (v x').left then (u x').comp (v x') h else w x') x := by
  -- On the neighbourhood `K` of `x` where the arrows are composable, the function is the
  -- composite, which converges because composition is continuous.
  let K : Set X := {x' | (u x').right = (v x').left}
  have hx : (u x).right = (v x).left := h.self_of_nhds
  have hu' : Filter.Tendsto (fun x' : K ↦ u x') (𝓝 ⟨x, hx⟩) (𝓝 (u x)) :=
    hu.tendsto.comp continuousAt_subtypeVal
  have hv' : Filter.Tendsto (fun x' : K ↦ v x') (𝓝 ⟨x, hx⟩) (𝓝 (v x)) :=
    hv.tendsto.comp continuousAt_subtypeVal
  rw [ContinuousAt, ← nhdsWithin_eq_nhds.2 h, tendsto_nhdsWithin_iff_subtype hx,
    dite_eq_left_of_eq_true (eq_true hx)]
  convert hu'.totalComp hv' (fun x' ↦ x'.property) hx using 1
  funext x'
  exact dite_eq_left_of_eq_true (eq_true x'.property)

section OpenSource

variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C]

/-- **Composition is open when the source is open.** If the source is an open map, then every
arrow near a composite `a ≫ b` is the composite of an arrow near `a` with an arrow near `b`:
for neighbourhoods `A` of `a` and `B` of `b`, the composites of arrows of `A` with arrows of `B`
form a neighbourhood of `a ≫ b`. This applies in particular to étale groupoids. -/
theorem eventually_exists_comp_eq
    (hs : IsOpenMap (Quiver.Total.left : Quiver.Total C → C))
    {a b : Quiver.Total C} (h : a.right = b.left) {A B : Set (Quiver.Total C)} (hA : A ∈ 𝓝 a)
    (hB : B ∈ 𝓝 b) :
    ∀ᶠ c in 𝓝 (a.comp b h), ∃ a' ∈ A, ∃ b' ∈ B, ∃ h' : a'.right = b'.left, a'.comp b' h' = c := by
  -- For arrows `a'` and `c` with the same source, `Ψ` is the inverse of `a'` followed by `c`,
  -- so that `c` is `a'` followed by `Ψ`. It sends `(a, a ≫ b)` to `b`.
  let Ψ : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.left} → Quiver.Total C := fun p ↦
    (⟨p.val.1.right, p.val.1.left, inv p.val.1.hom⟩ : Quiver.Total C).comp p.val.2 p.property
  have hΨ : Continuous Ψ := IsTopologicalGroupoid.continuous_comp.comp
    (((IsTopologicalGroupoid.continuous_inverse.comp
      (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk fun p ↦ p.property)
  let p₀ : {p : Quiver.Total C × Quiver.Total C // p.1.left = p.2.left} :=
    ⟨(a, a.comp b h), (Quiver.Total.comp_left a b h).symm⟩
  have hΨp₀ : Ψ p₀ = b := Quiver.Total.inv_comp_comp a b h _
  -- Pairs `(a', c)` with `a'` in `A'` and `c` in `C'` are sent into `B` by `Ψ`.
  have hpre : Ψ ⁻¹' B ∈ 𝓝 p₀ := hΨ.continuousAt.preimage_mem_nhds (by rwa [hΨp₀])
  obtain ⟨u, hu, hsub⟩ := Filter.mem_comap.mp (nhds_induced Subtype.val p₀ ▸ hpre)
  obtain ⟨A', hA', C', hC', hprod⟩ := mem_nhds_prod_iff.mp hu
  -- Since the source is open, an arrow near `a ≫ b` has the source of some `a'` in `A ∩ A'`.
  have hL : Quiver.Total.left '' (A ∩ A') ∈ 𝓝 (a.comp b h).left := by
    rw [Quiver.Total.comp_left]
    exact hs.image_mem_nhds (Filter.inter_mem hA hA')
  filter_upwards [hC', IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds hL]
    with c hcC ⟨a', ⟨ha'A, ha'A'⟩, ha'c⟩
  exact ⟨a', ha'A, Ψ ⟨(a', c), ha'c⟩, hsub (hprod ⟨ha'A', hcC⟩),
    (Quiver.Total.comp_left (⟨a'.right, a'.left, inv a'.hom⟩ : Quiver.Total C) c ha'c).symm,
    Quiver.Total.comp_inv_comp a' c ha'c _⟩

end OpenSource

end TauCeti

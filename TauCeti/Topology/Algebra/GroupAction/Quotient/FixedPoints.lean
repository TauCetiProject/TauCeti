/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction

/-!
# Fixed points in an orbit space

Let a group `G` act on a space `X` by homeomorphisms. The orbit of a fixed point is the point
itself, so the fixed points inject into the orbit space `X / G`. This file shows that this map is a
homeomorphism onto its image: the quotient map is open, and the orbits which meet an open set `O` in
a fixed point are those of the fixed points in `O`. No separation or properness is needed.

So if `X / G` is a local model of a space `M` near a point, and the fixed points are the points over
a subset `T` of `M`, then `X ^ G` is a local model of `T`. This is the case of the points of `M` of
the largest isotropy type occurring in the model.

## Main results

* `MulAction.mk_eq_mk_iff_of_mem_fixedPoints`: a point with the orbit of a fixed point is this
  point.
* `MulAction.isEmbedding_mk_fixedPoints`: the fixed points embed into the orbit space.
* `MulAction.isOpenEmbedding_codRestrict_mk_fixedPoints`: given an open embedding of `X / G` into
  `M`, the fixed points embed as an open subset into the subset of `M` which they fill.
* `MulAction.exists_isOpenEmbedding_mk_of_range_eq_inter_fixedPoints`: the same for a chart of
  the fixed points of an invariant subset.
-/

public section

open MulAction Set Topology

variable {G X : Type*} [Group G] [MulAction G X]

/-- A point with the same orbit as a fixed point is this fixed point. -/
theorem MulAction.mk_eq_mk_iff_of_mem_fixedPoints {x y : X} (hx : x ∈ fixedPoints G X) :
    (Quotient.mk'' y : orbitRel.Quotient G X) = Quotient.mk'' x ↔ y = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact h)
  exact hg.symm.trans (hx g)

variable [TopologicalSpace X] [ContinuousConstSMul G X]

/-- **The fixed points of an action by homeomorphisms embed into the orbit space.** -/
theorem MulAction.isEmbedding_mk_fixedPoints :
    IsEmbedding fun x : fixedPoints G X ↦ (Quotient.mk'' (x : X) : orbitRel.Quotient G X) := by
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)
  refine ⟨isInducing_iff_nhds.2 fun x ↦ le_antisymm
    (Filter.map_le_iff_le_comap.1 (hq.continuous.comp continuous_subtypeVal).continuousAt)
      fun s hs ↦ ?_, fun x y h ↦ Subtype.ext ((mk_eq_mk_iff_of_mem_fixedPoints y.property).1 h)⟩
  obtain ⟨O, hO, hOs⟩ := (mem_nhds_subtype _ _ _).1 hs
  refine ⟨_, hq.isOpenMap.image_mem_nhds hO, fun y ⟨z, hz, hzy⟩ ↦ hOs ?_⟩
  rw [mem_preimage, ← (mk_eq_mk_iff_of_mem_fixedPoints y.property).1 hzy]
  exact hz

/-- **Fixed points in a local model of a quotient.** Let `φ` be an open embedding of the orbit space
`X / G` into a space `M`, and `T` a subset of `M` such that the points of `X` over `T` are the fixed
points. Then `x ↦ φ [x]` is an open embedding of the fixed points into `T`. -/
theorem MulAction.isOpenEmbedding_codRestrict_mk_fixedPoints {M : Type*} [TopologicalSpace M]
    {φ : orbitRel.Quotient G X → M} (hφ : IsOpenEmbedding φ) {T : Set M}
    (hT : ∀ x : X, φ (Quotient.mk'' x) ∈ T ↔ x ∈ fixedPoints G X) :
    IsOpenEmbedding (codRestrict (fun x : fixedPoints G X ↦ φ (Quotient.mk'' (x : X))) T
      fun x ↦ (hT x).2 x.property) := by
  refine ⟨(hφ.isEmbedding.comp isEmbedding_mk_fixedPoints).codRestrict T _, ?_⟩
  convert hφ.isOpen_range.preimage (continuous_subtypeVal (p := (· ∈ T))) using 1
  ext ⟨m, hm⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, congrArg Subtype.val hx⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    exact ⟨⟨x, (hT x).1 hm⟩, rfl⟩

/-- **Charts of the fixed points in a local model of a quotient.** Let `Z` be an invariant subset of
`X`, `φ` an open embedding of the orbit space `Z / G` into a space `M`, and `T` a subset of `M` such
that the points of `Z` over `T` are the fixed points. Let `f` be an embedding of a space `Y` into
`X` whose range is the set of fixed points of `Z` in an open subset of `X`. Then `y ↦ φ [f y]` is an
open embedding of `Y` into `T`. -/
theorem MulAction.exists_isOpenEmbedding_mk_of_range_eq_inter_fixedPoints {M Y : Type*}
    [TopologicalSpace M] [TopologicalSpace Y] {Z : SubMulAction G X} {φ : orbitRel.Quotient G Z → M}
    (hφ : IsOpenEmbedding φ) {T : Set M}
    (hT : ∀ z : Z, φ (Quotient.mk'' z) ∈ T ↔ (z : X) ∈ fixedPoints G X) {f : Y → X}
    (hf : IsEmbedding f) {V : Set X} (hV : IsOpen V) (hfV : range f = V ∩ (Z ∩ fixedPoints G X)) :
    ∃ ψ : Y → T, IsOpenEmbedding ψ ∧
      ∀ (y : Y) (z : Z), (z : X) = f y → (ψ y : M) = φ (Quotient.mk'' z) := by
  have hfix (z : Z) : z ∈ fixedPoints G Z ↔ (z : X) ∈ fixedPoints G X :=
    forall_congr' fun g ↦ Subtype.ext_iff
  have hfY (y : Y) : f y ∈ V ∩ (Z ∩ fixedPoints G X) := hfV.le ⟨y, rfl⟩
  let e : Y → fixedPoints G Z := fun y ↦ ⟨⟨f y, (hfY y).2.1⟩, (hfix _).2 (hfY y).2.2⟩
  have he : IsOpenEmbedding e := by
    refine ⟨(hf.codRestrict Z fun y ↦ (hfY y).2.1).codRestrict (fixedPoints G Z) _, ?_⟩
    convert hV.preimage (continuous_subtypeVal.comp
      (continuous_subtypeVal (p := (· ∈ fixedPoints G Z)))) using 1
    ext ⟨z, hz⟩
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (hfY y).1, fun h ↦ (hfV.ge ⟨h, z.property, (hfix z).1 hz⟩).imp
      fun _ hy ↦ Subtype.ext (Subtype.ext hy)⟩
  refine ⟨_, (isOpenEmbedding_codRestrict_mk_fixedPoints hφ fun z ↦
    (hT z).trans (hfix z).symm).comp he, fun y z hz ↦ ?_⟩
  exact congrArg (fun z : Z ↦ φ (Quotient.mk'' z)) (Subtype.ext hz.symm)

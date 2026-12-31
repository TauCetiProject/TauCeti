/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The charts of a slice cut out by a vanishing coordinate

Let `e : T ⇀ V × F` be an open partial homeomorphism, and let `C ⊆ T` be the slice which `e` cuts
out by its first coordinate: on the source of `e`, a point lies in `C` exactly when its first
coordinate is `0`. Then

* `C` has the chart `c ↦ (e c).2` (`OpenPartialHomeomorph.zeroSliceChart`), the restriction
  `OpenPartialHomeomorph.subtypeFst` of `e` to `C` with the first coordinate `0` dropped;
* `T` has the chart `(v, c) ↦ e⁻¹(v, (e c).2)` on the product `V × C` of the first coordinate with
  the slice (`OpenPartialHomeomorph.zeroSliceProdChart`), which is the inclusion on `{0} × C`
  (`OpenPartialHomeomorph.zeroSliceProdChart_mk_zero`).

If an open partial homeomorphism `Ψ` matches a set `D` with `C`, then `Ψ` followed by `e` cuts out
`D` in the same way (`OpenPartialHomeomorph.IsImage.mem_iff_fst_trans_eq_zero`).

These are the charts in which a space is the product of a slice with its normal directions.
-/

public section

noncomputable section

open Set

namespace OpenPartialHomeomorph

variable {T V F : Type*} [TopologicalSpace T] [TopologicalSpace V] [Zero V] [TopologicalSpace F]
  (e : OpenPartialHomeomorph T (V × F)) {C : Set T} [Nonempty C]
  (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0)

omit [Nonempty C] in
/-- If `Ψ : S ⇀ T` matches `D ⊆ S` with the slice `C` which `e` cuts out by its first coordinate,
then `Ψ` followed by `e` cuts out `D` by its first coordinate. -/
theorem IsImage.mem_iff_fst_trans_eq_zero {S : Type*} [TopologicalSpace S]
    {Ψ : OpenPartialHomeomorph S T} {D : Set S} (hΨ : Ψ.IsImage D C)
    {e : OpenPartialHomeomorph T (V × F)} (hC : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0) :
    ∀ y ∈ (Ψ.trans e).source, y ∈ D ↔ (Ψ.trans e y).1 = 0 := fun y hy ↦ by
  rw [trans_source] at hy
  rw [trans_apply, ← hC _ hy.2, hΨ.apply_mem_iff hy.1]

/-- The chart `c ↦ (e c).2` of the slice `C` which a chart `e : T ⇀ V × F` cuts out by the
vanishing of its first coordinate. -/
def zeroSliceChart : OpenPartialHomeomorph C F :=
  (e.subtypeFst (t := {(0 : V)}) fun y hy ↦ (hC y hy).trans mem_singleton_iff.symm).transHomeomorph
    (Homeomorph.uniqueProd _ _)

@[simp]
theorem zeroSliceChart_apply (c : C) : e.zeroSliceChart hC c = (e c).2 := by
  simp [zeroSliceChart]

@[simp]
theorem zeroSliceChart_source : (e.zeroSliceChart hC).source = Subtype.val ⁻¹' e.source := by
  simp [zeroSliceChart]

/-- The inverse of `{0} × F ≃ₜ F`, read in `V × F`, puts the point `0` in front. -/
private theorem prodMap_uniqueProd_symm (y : F) :
    Prod.map Subtype.val id ((Homeomorph.uniqueProd ({(0 : V)} : Set V) F).symm y) = (0, y) :=
  Prod.ext (mem_singleton_iff.1 ((Homeomorph.uniqueProd ({(0 : V)} : Set V) F).symm y).1.property)
    (Homeomorph.uniqueProd_symm_apply_snd _ _ y)

/-- The target of the chart of the slice is the set of `y` with `(0, y)` in the target of `e`. -/
@[simp]
theorem zeroSliceChart_target : (e.zeroSliceChart hC).target = Prod.mk (0 : V) ⁻¹' e.target := by
  ext y
  rw [zeroSliceChart, transHomeomorph_target, mem_preimage, subtypeFst_target, mem_preimage,
    prodMap_uniqueProd_symm, mem_preimage]

/-- On its target, the inverse of the chart of the slice is `y ↦ e⁻¹(0, y)`. -/
@[simp]
theorem coe_zeroSliceChart_symm_apply {y : F} (hy : ((0 : V), y) ∈ e.target) :
    ((e.zeroSliceChart hC).symm y : T) = e.symm (0, y) := by
  have hy' := (prodMap_uniqueProd_symm (V := V) y).symm ▸ hy
  rw [zeroSliceChart, transHomeomorph_symm_apply, Function.comp_apply,
    coe_subtypeFst_symm_apply _ _ hy', prodMap_uniqueProd_symm]

/-- The chart `(v, c) ↦ e⁻¹(v, (e c).2)` of `T` on the product `V × C` of the normal directions
with the slice `C` which a chart `e : T ⇀ V × F` cuts out by the vanishing of its first
coordinate. -/
def zeroSliceProdChart : OpenPartialHomeomorph (V × C) T :=
  ((OpenPartialHomeomorph.refl V).prod (e.zeroSliceChart hC)).trans e.symm

@[simp]
theorem zeroSliceProdChart_apply (w : V × C) :
    e.zeroSliceProdChart hC w = e.symm (w.1, (e w.2).2) := by
  simp [zeroSliceProdChart]

@[simp]
theorem mem_zeroSliceProdChart_source {w : V × C} :
    w ∈ (e.zeroSliceProdChart hC).source ↔ (w.2 : T) ∈ e.source ∧ (w.1, (e w.2).2) ∈ e.target := by
  simp [zeroSliceProdChart]

/-- The target of the chart `(v, c) ↦ e⁻¹(v, (e c).2)` is the set of points `y` of the source of `e`
with `(0, (e y).2)` in the target of `e`. -/
@[simp]
theorem zeroSliceProdChart_target :
    (e.zeroSliceProdChart hC).target = e.source ∩ {y | ((0 : V), (e y).2) ∈ e.target} := by
  ext y
  simp [zeroSliceProdChart]

/-- The inverse of the chart `(v, c) ↦ e⁻¹(v, (e c).2)` is `y ↦ ((e y).1, e⁻¹(0, (e y).2))`, with
the second coordinate read through the chart of the slice. -/
@[simp]
theorem zeroSliceProdChart_symm_apply (y : T) :
    (e.zeroSliceProdChart hC).symm y = ((e y).1, (e.zeroSliceChart hC).symm (e y).2) := by
  simp [zeroSliceProdChart]

include hC in
omit [Nonempty C] in
/-- On the slice, the first coordinate of `e` is `0`. -/
private theorem zero_snd_eq {c : C} (hc : (c : T) ∈ e.source) : ((0 : V), (e c).2) = e c :=
  Prod.ext ((hC c hc).1 c.property).symm rfl

theorem mk_zero_mem_zeroSliceProdChart_source {c : C} (hc : (c : T) ∈ e.source) :
    ((0 : V), c) ∈ (e.zeroSliceProdChart hC).source := by
  rw [mem_zeroSliceProdChart_source, e.zero_snd_eq hC hc]
  exact ⟨hc, e.map_source hc⟩

/-- The chart `(v, c) ↦ e⁻¹(v, (e c).2)` is the inclusion on the slice `{0} × C`. -/
theorem zeroSliceProdChart_mk_zero {c : C} (hc : (c : T) ∈ e.source) :
    e.zeroSliceProdChart hC ((0 : V), c) = c := by
  rw [zeroSliceProdChart_apply, e.zero_snd_eq hC hc, e.left_inv hc]

end OpenPartialHomeomorph

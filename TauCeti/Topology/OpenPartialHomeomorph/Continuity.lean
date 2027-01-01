/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Topology.LimUnder

/-!
# Continuity and punctured neighbourhoods under open partial homeomorphisms

An open partial homeomorphism identifies a neighbourhood of a point of its source with a
neighbourhood of its image. Being injective there, it maps the punctured neighbourhood filter of a
point of its source onto that of the image (`OpenPartialHomeomorph.map_nhdsNE_eq`, with the
one-sided forms `OpenPartialHomeomorph.tendsto_nhdsNE` and
`OpenPartialHomeomorph.tendsto_symm_nhdsNE`). So a point of the source is not isolated
as soon as its image is not (`OpenPartialHomeomorph.nhdsNE_neBot`). For instance, no point in the
source of a chart into a nontrivially normed field is isolated. A function `k` has a limit along
the punctured neighbourhoods of `x` exactly when its representative `k ∘ e.symm` has the same
limit along those of `e x` (`OpenPartialHomeomorph.tendsto_comp_symm_nhdsNE_iff`). Eventual
constancy of a map `f` near `x` is likewise detected by its chart representative
`e' ∘ f ∘ e.symm` near `e x` (`OpenPartialHomeomorph.not_eventuallyConst_comp_symm`). The same
holds for the chosen limits `Filter.limUnder` along punctured neighbourhoods
(`OpenPartialHomeomorph.limUnder_comp_symm_nhdsNE`).

A function continuous on the target that is constant on the target off a compact subset of it,
read through the open partial homeomorphism on its source and extended by that constant, is
continuous on a Hausdorff domain (`OpenPartialHomeomorph.continuous_ite_source_of_eq_off_compact`).
This transplants a compactly supported function on a chart to the whole space.

For `u` continuous on `s` and a map `g` continuous on `t`, the coordinate expression
`g ∘ u ∘ e.symm` is continuous on the part `e.target ∩ e.symm ⁻¹' (s ∩ u ⁻¹' t)` of the target
(`OpenPartialHomeomorph.continuousOn_comp_comp_symm`), which is open when `s` and `t` are
(`OpenPartialHomeomorph.isOpen_inter_preimage_symm_inter_preimage`).

If the parameters `p` and the values of an equation `D` are the first coordinates of a chart
`x ↦ ((p, D x), y)`, then the solutions of `D x = c` near a given one are parametrized by `(p, y)`
(`OpenPartialHomeomorph.exists_tendsto_eventually_apply_eq`).
-/

public section

open Filter Set Topology

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The parametrization `z ↦ φ.symm (φ x + z)` of the source of a chart `φ` around `x` is
continuous at `0`. -/
theorem continuousAt_symm_add {F : Type*} [TopologicalSpace F] [AddCommGroup F]
    [IsTopologicalAddGroup F] {φ : OpenPartialHomeomorph X F} {x : X} (hxφ : x ∈ φ.source) :
    ContinuousAt (fun z : F ↦ φ.symm (φ x + z)) 0 := by
  have hcont : Continuous fun z : F ↦ φ x + z := continuous_const.add continuous_id
  refine ContinuousAt.comp (f := fun z : F ↦ φ x + z) ?_ hcont.continuousAt
  simpa using φ.continuousAt_symm (φ.map_source hxφ)

/-- An open partial homeomorphism sends the punctured neighbourhoods of a point of its source to
the punctured neighbourhoods of its image. -/
theorem tendsto_nhdsNE (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, e.eventually_ne_nhdsWithin hx⟩

/-- The inverse of an open partial homeomorphism sends the punctured neighbourhoods of the image of
a point of its source to the punctured neighbourhoods of that point. -/
theorem tendsto_symm_nhdsNE (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
  simpa only [e.left_inv hx] using e.symm.tendsto_nhdsNE (e.map_source hx)

/-- An open partial homeomorphism maps the punctured neighbourhood filter of a point of its source
onto the punctured neighbourhood filter of its image. This is the analogue of Mathlib's
`Homeomorph.map_punctured_nhds_eq`. -/
@[simp]
theorem map_nhdsNE_eq (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    map e (𝓝[≠] x) = 𝓝[≠] (e x) :=
  -- The proof follows Mathlib's `OpenPartialHomeomorph.map_nhds_eq`, with `tendsto_nhdsNE` in
  -- place of continuity.
  le_antisymm (e.tendsto_nhdsNE hx) <|
    le_map_of_right_inverse
      (eventually_nhdsWithin_of_eventually_nhds (e.eventually_right_inverse' hx))
      (e.tendsto_symm_nhdsNE hx)

/-- A point of the source of an open partial homeomorphism is not isolated if its image is not. -/
theorem nhdsNE_neBot (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    [(𝓝[≠] (e x)).NeBot] : (𝓝[≠] x).NeBot := by
  rw [← map_neBot_iff e, e.map_nhdsNE_eq hx]
  infer_instance

/-- A function `k` tends to `l` along the punctured neighbourhoods of a point `x` of the source of
`e` exactly when its representative `k ∘ e.symm` does along the punctured neighbourhoods of
`e x`. -/
theorem tendsto_comp_symm_nhdsNE_iff (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source)
    {α : Type*} {k : X → α} {l : Filter α} :
    Tendsto (k ∘ e.symm) (𝓝[≠] (e x)) l ↔ Tendsto k (𝓝[≠] x) l := by
  rw [← e.map_nhdsNE_eq hx, tendsto_map'_iff]
  exact tendsto_congr' <| ((e.eventually_left_inverse hx).filter_mono nhdsWithin_le_nhds).mono
    fun y hy ↦ congrArg k hy

/-- The chosen limit of a function `f` along the punctured neighbourhoods of a point `x` of the
source of `e` is the chosen limit of its representative `f ∘ e.symm` along the punctured
neighbourhoods of `e x`. -/
theorem limUnder_comp_symm_nhdsNE {α : Type*} [TopologicalSpace α] [Nonempty α]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) (f : X → α) :
    limUnder (𝓝[≠] x) f = limUnder (𝓝[≠] (e x)) (f ∘ e.symm) := by
  -- Rewrite `𝓝[≠] x` as the image of `𝓝[≠] (e x)` under `e.symm`, then compose.
  conv_lhs => rw [← e.left_inv hx]
  rw [← e.symm.map_nhdsNE_eq (e.map_source hx)]
  exact (Filter.limUnder_comp f e.symm).symm

/-- A function `g` that is continuous on the target of `e` and equal to `c` at the points of the
target off a compact subset `K` of the target, read through `e` on its source and extended by `c`,
is continuous when the domain is Hausdorff. Only the values of `g` on the target matter. -/
theorem continuous_ite_source_of_eq_off_compact [T2Space X] (e : OpenPartialHomeomorph X Y)
    [∀ z, Decidable (z ∈ e.source)] {Z : Type*} [TopologicalSpace Z] {g : Y → Z}
    (hg : ContinuousOn g e.target) {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) {c : Z}
    (hgK : ∀ z ∈ e.target, z ∉ K → g z = c) :
    Continuous fun z : X => if z ∈ e.source then g (e z) else c := by
  have hKclosed : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hzs : z ∈ e.source
  · have hgz : ContinuousAt g (e z) := hg.continuousAt (e.open_target.mem_nhds (e.map_source hzs))
    refine (hgz.comp (e.continuousAt hzs)).congr ?_
    filter_upwards [e.open_source.mem_nhds hzs] with w hw
    simp [hw]
  · have hz : z ∉ e.symm '' K := fun ⟨w, hw, hwz⟩ => hzs (hwz ▸ e.map_target (hKt hw))
    refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [hKclosed.isOpen_compl.mem_nhds hz] with w hw
    by_cases hws : w ∈ e.source
    · simp only [hws, ↓reduceIte]
      exact (hgK _ (e.map_source hws) fun hK => hw ⟨e w, hK, e.left_inv hws⟩).symm
    · simp [hws]

/-- If `u` is continuous on an open set `s` and `t` is open, then the points of the target of `e`
sent by `e.symm` into `s ∩ u ⁻¹' t` form an open set. -/
theorem isOpen_inter_preimage_symm_inter_preimage (e : OpenPartialHomeomorph X Y) {Z : Type*}
    [TopologicalSpace Z] {u : X → Z} {s : Set X} {t : Set Z} (hu : ContinuousOn u s)
    (hs : IsOpen s) (ht : IsOpen t) : IsOpen (e.target ∩ e.symm ⁻¹' (s ∩ u ⁻¹' t)) :=
  e.isOpen_inter_preimage_symm (hu.isOpen_inter_preimage hs ht)

/-- If `u` is continuous on `s` and `g` is continuous on `t`, then the coordinate expression
`g ∘ u ∘ e.symm` is continuous on the points of the target of `e` sent by `e.symm` into
`s ∩ u ⁻¹' t`. -/
theorem continuousOn_comp_comp_symm (e : OpenPartialHomeomorph X Y) {Z W : Type*}
    [TopologicalSpace Z] [TopologicalSpace W] {u : X → Z} {g : Z → W} {s : Set X} {t : Set Z}
    (hg : ContinuousOn g t) (hu : ContinuousOn u s) :
    ContinuousOn (g ∘ u ∘ e.symm) (e.target ∩ e.symm ⁻¹' (s ∩ u ⁻¹' t)) :=
  hg.comp (hu.comp (e.continuousOn_symm.mono inter_subset_left) fun _ hz ↦ hz.2.1)
    fun _ hz ↦ hz.2.2

/-- **Solving an equation in a chart.** Let `x` lie in the source of a chart `e` with values in
`(P × Z) × F`, and let `e x = ((p, c), y)`. Then some map `q : P × F → X`, tending to `x` at
`(p, y)`, solves the equation that the coordinate in `Z` is `c`, with the coordinates in `P` and `F`
prescribed: `e (q s) = ((s.1, c), s.2)` for all `s` near `(p, y)`. -/
theorem exists_tendsto_eventually_apply_eq {P Z F : Type*} [TopologicalSpace P]
    [TopologicalSpace Z] [TopologicalSpace F] (e : OpenPartialHomeomorph X ((P × Z) × F)) {x : X}
    (hx : x ∈ e.source) {p : P} {c : Z} {y : F} (hex : e x = ((p, c), y)) :
    ∃ q : P × F → X, Tendsto q (𝓝 (p, y)) (𝓝 x) ∧ ∀ᶠ s in 𝓝 (p, y), e (q s) = ((s.1, c), s.2) := by
  have hj : Tendsto (fun s : P × F ↦ ((s.1, c), s.2)) (𝓝 (p, y)) (𝓝 (e x)) :=
    Continuous.tendsto' (by fun_prop) _ _ hex.symm
  exact ⟨_, (e.tendsto_symm hx).comp hj, hj.eventually (e.eventually_right_inverse' hx)⟩

/-- If `f` is not eventually constant near `x`, then its chart representative `e' ∘ f ∘ e.symm`
is not eventually constant near `e x`, provided `f ∘ e.symm` maps a neighbourhood of `e x` into
the source of `e'`. -/
theorem not_eventuallyConst_comp_symm {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {f : X → Y} {x : X} (e : OpenPartialHomeomorph X Z) {e' : OpenPartialHomeomorph Y W}
    (hx : x ∈ e.source)
    (hZ2 : ∀ᶠ z in 𝓝 (e x), f (e.symm z) ∈ e'.source)
    (hne : ¬ EventuallyConst f (𝓝 x)) :
    ¬ EventuallyConst (fun z ↦ e' (f (e.symm z))) (𝓝 (e x)) := fun h ↦ by
  refine hne (((h.comp_tendsto (e.continuousAt hx)).comp e'.symm).congr ?_)
  filter_upwards [e.open_source.mem_nhds hx,
    (e.continuousAt hx).tendsto.eventually hZ2] with y hy hy'
  rw [e.left_inv hy] at hy'
  simp only [Function.comp_apply, e.left_inv hy, e'.left_inv hy']

end OpenPartialHomeomorph

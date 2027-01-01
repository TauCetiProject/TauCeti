/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Lebesgue number lemma for neighbourhood covers

Mathlib's `lebesgue_number_lemma_of_metric` is stated for a cover of a compact set by open sets.
This file records the variant for a family of sets such that every point of the compact set has
some member of the family as a neighbourhood, as happens for the preimages of such a cover under
a continuous map. It also records the consequence for an injective continuous map `f` from a
compact space to a metric space: points with close images lie in a common member of any open
cover of the domain, and so a map continuous near a closed set is uniformly continuous on it with
respect to the distances of the images. Finally, a neighbourhood of a compact set and the
Heine–Cantor modulus of a map continuous at its points admit a common positive radius.

## Main declarations

* `TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds`: a Lebesgue number for a family of sets
  one of which is a neighbourhood of each point of a compact set.
* `TauCeti.exists_pos_forall_exists_forall_dist_lt_mem`: for an injective continuous map `f` from a
  compact space to a metric space and an open cover of the domain, a positive `m` such that the
  points whose images are at distance less than `m` from any given image `f z` lie in a common
  member of the cover.
* `TauCeti.exists_pos_forall_dist_lt_exists_mem`: the same for two points at a time.
* `TauCeti.exists_pos_forall_dist_lt_mem_of_subset`: for such a map, a closed set `S` and an open
  set `O ⊇ S`, a positive `m` such that the points whose images are at distance less than `m` from
  the image of a point of `S` lie in `O`.
* `TauCeti.exists_pos_forall_dist_lt_prodMk_mem`: for such a map and a neighbourhood `D` of the
  diagonal, a positive `m` such that any two points whose images are at distance less than `m` form
  a pair in `D`.
* `TauCeti.exists_pos_forall_dist_lt_dist_lt_of_subset`: for such a map, a closed set `S`, an
  open set `O ⊇ S` and a map `g` continuous on `O`, a positive `m` such that two points of `S`
  whose images are at distance less than `m` have images under `g` less than `ε` apart.
* `IsCompact.exists_pos_forall_mem_and_dist_lt`: for a compact set `L`, a neighbourhood `U` of
  `L`, a map `h` continuous at the points of `L` and `ε > 0`, a positive `η` such that the points
  within `η` of a point `y ∈ L` lie in `U` and are mapped within `ε` of `h y`.
-/

public section

open Function Set Metric Topology

namespace TauCeti

/-- A Lebesgue number for a family of sets `c` such that every point of the compact set `s` has
some `c i` as a neighbourhood: there is `δ > 0` such that the ball of radius `δ` around any point
of `s` is contained in some `c i`. -/
theorem lebesgue_number_lemma_of_metric_of_mem_nhds {α : Type*} {ι : Sort*} [PseudoMetricSpace α]
    {s : Set α} {c : ι → Set α} (hs : IsCompact s) (hc : ∀ x ∈ s, ∃ i, c i ∈ 𝓝 x) :
    ∃ δ > 0, ∀ x ∈ s, ∃ i, ball x δ ⊆ c i := by
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hs (c := fun i ↦ interior (c i))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 <| (hc x hx).imp fun _ ↦ mem_interior_iff_mem_nhds.2
  exact ⟨δ, hδ, fun x hx ↦ (h x hx).imp fun _ hi ↦ hi.trans interior_subset⟩

/-- For an injective continuous map `f` from a compact space to a metric space, and an open cover
`W` of the domain, there is `m > 0` such that for every point `z` some member of the cover contains
every point whose image is at distance less than `m` from `f z`. -/
theorem exists_pos_forall_exists_forall_dist_lt_mem {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] {f : X → Y} (hf : Continuous f) (hinj : Injective f)
    {ι : Sort*} {W : ι → Set X} (hWo : ∀ i, IsOpen (W i)) (ht : univ ⊆ ⋃ i, W i) :
    ∃ m > 0, ∀ z : X, ∃ i, ∀ y : X, dist (f y) (f z) < m → y ∈ W i := by
  have hemb := hf.isClosedEmbedding hinj
  choose U hUo hU using fun i => hemb.isInducing.isOpen_iff.mp (hWo i)
  obtain ⟨m, hm, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_range hf) hUo
    (c := U) (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ y))
      exact mem_iUnion.mpr ⟨i, by rw [← mem_preimage, hU]; exact hi⟩)
  refine ⟨m, hm, fun z => (hball (f z) ⟨z, rfl⟩).imp fun i hi y hyz => ?_⟩
  rw [← hU i]
  exact hi hyz

/-- For an injective continuous map `f` from a compact space to a metric space, and an open cover
`W` of the domain, there is `m > 0` such that any two points whose images are at distance less
than `m` lie in a common member of the cover. -/
theorem exists_pos_forall_dist_lt_exists_mem {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f) (hinj : Injective f) {ι : Sort*}
    {W : ι → Set X} (hWo : ∀ i, IsOpen (W i)) (ht : univ ⊆ ⋃ i, W i) :
    ∃ m > 0, ∀ y z : X, dist (f y) (f z) < m → ∃ i, y ∈ W i ∧ z ∈ W i := by
  obtain ⟨m, hm, h⟩ := exists_pos_forall_exists_forall_dist_lt_mem hf hinj hWo ht
  exact ⟨m, hm, fun y z hyz => (h z).imp fun i hi => ⟨hi y hyz, hi z (by rwa [dist_self])⟩⟩

/-- **Separation through an injective map.** For an injective continuous map `f` from a compact
space to a metric space, a closed set `S` and an open set `O` containing `S`, there is `m > 0` such
that every point whose image is at distance less than `m` from the image of a point of `S` lies
in `O`. -/
theorem exists_pos_forall_dist_lt_mem_of_subset {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] {f : X → Y} (hf : Continuous f) (hinj : Injective f)
    {S O : Set X} (hS : IsClosed S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ m > 0, ∀ y z, z ∈ S → dist (f y) (f z) < m → y ∈ O := by
  -- Apply the Lebesgue number of the open cover `{O, Sᶜ}`.
  obtain ⟨m, hm, h⟩ := exists_pos_forall_dist_lt_exists_mem hf hinj
    (W := fun b : Bool ↦ bif b then O else Sᶜ) (fun b ↦ by cases b <;> simp [hO, hS.isOpen_compl])
    fun y _ ↦ by
      by_cases hy : y ∈ S
      · exact mem_iUnion.2 ⟨true, hSO hy⟩
      · exact mem_iUnion.2 ⟨false, hy⟩
  refine ⟨m, hm, fun y z hz hyz ↦ ?_⟩
  obtain ⟨b, hyb, hzb⟩ := h y z hyz
  cases b
  · exact absurd hz hzb
  · exact hyb

/-- **Points with close images are near the diagonal.** For an injective continuous map `f` from a
compact space to a metric space and a neighbourhood `D` of the diagonal, there is `m > 0` such that
any two points whose images are at distance less than `m` form a pair in `D`. -/
theorem exists_pos_forall_dist_lt_prodMk_mem {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f) (hinj : Injective f) {D : Set (X × X)}
    (hD : IsOpen D) (hdiag : ∀ x, (x, x) ∈ D) :
    ∃ m > 0, ∀ x y, dist (f x) (f y) < m → (x, y) ∈ D := by
  have : T2Space X := .of_injective_continuous hinj hf
  obtain ⟨m, hm, h⟩ := exists_pos_forall_dist_lt_mem_of_subset (hf.prodMap hf) (hinj.prodMap hinj)
    isClosed_diagonal hD fun p (hp : p.1 = p.2) ↦ by
      rw [← Prod.mk.eta (p := p), ← hp]
      exact hdiag _
  refine ⟨m, hm, fun x y hxy ↦ h (x, y) (x, x) rfl ?_⟩
  rwa [Prod.map_apply, Prod.map_apply, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]

/-- **Uniform continuity through an injective map.** For an injective continuous map `f` from a
compact space to a metric space, a closed set `S`, an open set `O ⊇ S` and a map `g` into a
pseudometric space continuous on `O`, for every `ε > 0` there is `m > 0` such that any two points
of `S` whose images under `f` are at distance less than `m` have images under `g` at distance less
than `ε`. -/
theorem exists_pos_forall_dist_lt_dist_lt_of_subset {X Y Z : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetricSpace Y] [PseudoMetricSpace Z] {f : X → Y} (hf : Continuous f)
    (hinj : Injective f) {S O : Set X} (hS : IsClosed S) (hO : IsOpen O) (hSO : S ⊆ O)
    {g : X → Z} (hg : ContinuousOn g O) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < m → dist (g x) (g y) < ε := by
  -- Apply the Lebesgue number of the open cover of `Sᶜ` and the sets `O ∩ g⁻¹ B(g z, ε / 2)`.
  obtain ⟨m, hm, h⟩ := exists_pos_forall_dist_lt_exists_mem hf hinj
    (W := fun i : Option X ↦ i.elim Sᶜ fun z ↦ O ∩ g ⁻¹' ball (g z) (ε / 2))
    (fun i ↦ by cases i <;> simp [hS.isOpen_compl, hg.isOpen_inter_preimage hO isOpen_ball])
    fun y _ ↦ by
      by_cases hy : y ∈ S
      · exact mem_iUnion.2 ⟨some y, hSO hy, mem_ball_self (half_pos hε)⟩
      · exact mem_iUnion.2 ⟨none, hy⟩
  refine ⟨m, hm, fun x hx y _ hxy ↦ ?_⟩
  obtain ⟨i, hxi, hyi⟩ := h x y hxy
  cases i with
  | none => exact absurd hx hxi
  | some z =>
    calc dist (g x) (g y) ≤ dist (g x) (g z) + dist (g y) (g z) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxi.2 hyi.2
      _ = ε := add_halves ε

end TauCeti

/-- **A uniform radius at a compact set.** Let `L` be compact, `U` a neighbourhood of `L` and `h`
a map continuous at the points of `L`. For every `ε > 0` there is `η > 0` such that every point
`z` within `η` of a point `y ∈ L` lies in `U` and satisfies `dist (h z) (h y) < ε`. -/
theorem IsCompact.exists_pos_forall_mem_and_dist_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L U : Set X} (hL : IsCompact L) (hU : U ∈ 𝓝ˢ L) {h : X → Y}
    (hh : ∀ y ∈ L, ContinuousAt h y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y ∈ L, ∀ z, dist z y < η → z ∈ U ∧ dist (h z) (h y) < ε := by
  obtain ⟨r, hr, hrU⟩ := (hasBasis_nhdsSet_thickening hL).mem_iff.1 hU
  obtain ⟨η, hη, H⟩ := mem_uniformity_dist.1 <|
    hL.uniformContinuousAt_of_continuousAt h hh (dist_mem_uniformity hε)
  refine ⟨min r η, lt_min hr hη, fun y hy z hzy ↦ ⟨?_, ?_⟩⟩
  · exact hrU (mem_thickening_iff.2 ⟨y, hy, hzy.trans_le (min_le_left _ _)⟩)
  · rw [dist_comm] at hzy ⊢
    exact H (hzy.trans_le (min_le_right _ _)) hy

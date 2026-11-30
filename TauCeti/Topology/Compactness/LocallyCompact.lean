/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local compactness from local data, and lifting compact sets along open maps

A space in which every point has a locally compact neighbourhood is locally compact
(`TauCeti.locallyCompactSpace_of_forall_exists_mem_nhds`).

On an open subset of a locally compact space, functions eventually bounded above on every compact
subset are eventually bounded above near each point
(`TauCeti.forall_exists_mem_nhds_eventually_forall_le_of_isCompact`).

Along an open map out of a weakly locally compact space, every compact subset of the range lies in
the image of a compact set (`IsOpenMap.exists_isCompact_subset_image`); if the map is continuous,
every closed compact subset of the range is exactly such an image
(`IsOpenMap.exists_isCompact_image_eq`). This is how a compactness statement about a quotient, such
as a group modulo a kernel, is pulled back to the group.

Joint limits of a moving parameter and a family of maps give fixed compact coordinate ranges on
one open product neighbourhood (`TauCeti.exists_isCompact_mapsTo_prod_of_tendsto`).

A continuous injection out of a weakly locally compact space into a Hausdorff space is a
topological embedding on an open neighbourhood of any compact set
(`Continuous.exists_opens_isEmbedding_restrict`). Removing a point from a locally compact `T₁`
space yields a locally compact subspace (`Subtype.instLocallyCompactSpaceNe`).

In a locally compact Hausdorff space, let `q` be continuous, above `a` off a compact set `Z`, and
such that every point is joined to `Z` by a preconnected set on which `q` does not increase. Then
for each open neighbourhood `U` of `Z`, the sublevels of `q` just above `a` lie in `U`, and their
closed versions are compact (`TauCeti.exists_gt_setOf_lt_subset_and_isCompact`). In particular
this holds for the sublevels of `q` just above `0` when `q ≤ 0` only on `Z` and rays
`a ↦ σ a x`, `a ∈ [0, 1]`, along which `q` does not increase, join every point to `Z`
(`TauCeti.exists_pos_setOf_lt_subset_and_isCompact`).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- A space in which every point has a locally compact neighbourhood is locally compact. -/
theorem locallyCompactSpace_of_forall_exists_mem_nhds {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, LocallyCompactSpace U) : LocallyCompactSpace X := by
  refine ⟨fun x W hW ↦ ?_⟩
  obtain ⟨U, hU, _⟩ := h x
  have hmap := IsInducing.subtypeVal.map_nhds_of_mem (⟨x, mem_of_mem_nhds hU⟩ : U)
    (by simpa using hU)
  rw [← hmap] at hW ⊢
  obtain ⟨K, hKx, hKW, hKc⟩ := local_compact_nhds hW
  exact ⟨(↑) '' K, Filter.image_mem_map hKx, image_subset_iff.mpr hKW,
    hKc.image continuous_subtypeVal⟩

/-- **Local bounds from bounds on compact sets.** On an open subset `O` of a locally compact
space, if functions `gᵢ` are eventually bounded above on every compact subset of `O` along `l`,
then they are eventually bounded above on a neighbourhood of every point of `O`. -/
theorem forall_exists_mem_nhds_eventually_forall_le_of_isCompact {X ι β : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [Preorder β] {O : Set X} (hO : IsOpen O)
    {l : Filter ι} {g : ι → X → β}
    (hbd : ∀ K, IsCompact K → K ⊆ O → ∃ A, ∀ᶠ i in l, ∀ y ∈ K, g i y ≤ A) :
    ∀ y ∈ O, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ i in l, ∀ x ∈ N, g i x ≤ A := fun y hy ↦ by
  obtain ⟨N, hN, hNO, hNc⟩ := local_compact_nhds (hO.mem_nhds hy)
  exact ⟨N, hN, hbd N hNc hNO⟩

/-- Let `q` be a continuous function which is above `a` off a compact set `Z`, and suppose every
point `x` lies in a preconnected set meeting `Z` on which `q ≤ q x`. Then for every open
neighbourhood `U` of `Z` there is `m > a` such that the sublevel `{q < m}` lies in `U` and the
closed sublevels `{q ≤ δ}`, `δ < m`, are compact: they lie in a compact neighbourhood of `Z`
inside `U`, on whose boundary `q ≥ m`. -/
theorem exists_gt_setOf_lt_subset_and_isCompact {X α : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] [NoMaxOrder α] {Z U : Set X} (hZ : IsCompact Z) (hU : IsOpen U)
    (hZU : Z ⊆ U) {q : X → α} (hq : Continuous q) {a : α} (hqZ : ∀ x, q x ≤ a → x ∈ Z)
    (hpath : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (C ∩ Z).Nonempty ∧ ∀ y ∈ C, q y ≤ q x) :
    ∃ m, a < m ∧ {x | q x < m} ⊆ U ∧ ∀ δ < m, IsCompact {x | q x ≤ δ} := by
  obtain ⟨N, hNc, hZN, hNU⟩ := exists_compact_between hZ hU hZU
  obtain ⟨m, hm, hmN⟩ : ∃ m, a < m ∧ ∀ x ∈ N \ interior N, m ≤ q x :=
    (hNc.diff isOpen_interior).exists_forall_le' hq.continuousOn fun x hx ↦
      not_le.1 fun hle ↦ hx.2 (hZN (hqZ x hle))
  -- A point with `q < m` is joined to `Z` without crossing the boundary of `N`.
  have hqN (x : X) (hx : q x < m) : x ∈ interior N := by
    obtain ⟨C, hC, hxC, hCZ, hCq⟩ := hpath x
    refine hC.subset_left_of_subset_union isOpen_interior hNc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun y hy ↦ ?_)
      (hCZ.mono (inter_subset_inter_right _ hZN)) hxC
    by_cases hyN : y ∈ N
    · exact Or.inl (by_contra fun hint ↦ (hmN y ⟨hyN, hint⟩).not_gt ((hCq y hy).trans_lt hx))
    · exact Or.inr hyN
  refine ⟨m, hm, fun x hx ↦ hNU (interior_subset (hqN x hx)), fun δ hδ ↦ ?_⟩
  exact hNc.of_isClosed_subset (isClosed_le hq continuous_const) fun x hx ↦
    interior_subset (hqN x (lt_of_le_of_lt hx hδ))

/-- Let `q` be a continuous real function on a locally compact Hausdorff space with `q ≤ 0` only
on a compact set `Z`, and let the rays `a ↦ σ a x`, continuous on `[0, 1]`, start in `Z` at
`a = 0`, end at `x` for `a = 1`, and not increase `q` beyond `q x`. Then for every open
neighbourhood `U` of `Z` there is `m > 0` such that `{q < m}` lies in `U` and the closed sublevels
`{q ≤ δ}`, `δ < m`, are compact. -/
theorem exists_pos_setOf_lt_subset_and_isCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {Z U : Set X} (hZ : IsCompact Z) (hU : IsOpen U)
    (hZU : Z ⊆ U) {q : X → ℝ} (hq : Continuous q) (hqZ : ∀ x, q x ≤ 0 → x ∈ Z)
    (σ : ℝ → X → X) (hσ : ∀ x, ContinuousOn (fun a ↦ σ a x) (Icc 0 1))
    (hσq : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x, q (σ a x) ≤ q x) (hσ₁ : ∀ x, σ 1 x = x)
    (hσZ : ∀ x, σ 0 x ∈ Z) :
    ∃ m > 0, {x | q x < m} ⊆ U ∧ ∀ δ < m, IsCompact {x | q x ≤ δ} :=
  exists_gt_setOf_lt_subset_and_isCompact hZ hU hZU hq hqZ fun x ↦
    ⟨(fun a ↦ σ a x) '' Icc 0 1, isPreconnected_Icc.image _ (hσ x),
      ⟨1, ⟨zero_le_one, le_rfl⟩, hσ₁ x⟩, ⟨σ 0 x, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hσZ x⟩, by
        rintro _ ⟨a, ha, rfl⟩
        exact hσq a ha x⟩

/-- Joint limits of a moving parameter and a family of maps give a common open product
neighbourhood on which the original and transformed readings lie in fixed compact sets.
Both compact sets are neighbourhoods of the limiting coordinates, within the prescribed
neighbourhoods `S` and `T`. -/
theorem exists_isCompact_mapsTo_prod_of_tendsto
    {κ X Y P E F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace E] [LocallyCompactSpace (P × E)] [TopologicalSpace F] [LocallyCompactSpace F]
    {l : Filter κ} {a : X} {b : Y} {p : P} {q : F}
    (ζ : κ → X → P) (χ : Y → E) (f : κ → P × E → F)
    (hζ : Tendsto (fun x : κ × X ↦ ζ x.1 x.2) (l ×ˢ 𝓝 a) (𝓝 p))
    (hχ : ContinuousAt χ b)
    {S : Set (P × E)} (hS : S ∈ 𝓝 (p, χ b))
    {T : Set F} (hT : T ∈ 𝓝 q)
    (hf : Tendsto (fun x : κ × (P × E) ↦ f x.1 x.2) (l ×ˢ 𝓝 (p, χ b)) (𝓝 q)) :
    ∃ (O : Set X) (W : Set Y) (B : Set (P × E)) (C : Set F),
      IsOpen O ∧ a ∈ O ∧ IsOpen W ∧ b ∈ W ∧ IsCompact B ∧ B ∈ 𝓝 (p, χ b) ∧ B ⊆ S ∧
      IsCompact C ∧ C ∈ 𝓝 q ∧ C ⊆ T ∧
      ∀ᶠ i in l, MapsTo (fun v : X × Y ↦ (ζ i v.1, χ v.2)) (O ×ˢ W) B ∧
        MapsTo (fun v : X × Y ↦ f i (ζ i v.1, χ v.2)) (O ×ˢ W) C := by
  obtain ⟨C, ⟨hCn, hC⟩, hCT⟩ := (compact_basis_nhds q).mem_iff.1 hT
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_prod_iff.1 (hf hCn)
  obtain ⟨B, ⟨hBn, hB⟩, hBSD⟩ := (compact_basis_nhds (p, χ b)).mem_iff.1 (inter_mem hS hD)
  have hBS := hBSD.trans inter_subset_left
  have hBprod : B ∈ 𝓝 p ×ˢ 𝓝 (χ b) := by rwa [← nhds_prod_eq]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hBprod
  obtain ⟨J, hJ, O', hO', hJO⟩ := mem_prod_iff.1 (hζ hU)
  obtain ⟨O, hOO, hOo, haO⟩ := mem_nhds_iff.1 hO'
  have hχV : χ ⁻¹' V ∈ 𝓝 b := hχ hV
  obtain ⟨W, hWV, hWo, hbW⟩ := mem_nhds_iff.1 hχV
  refine ⟨O, W, B, C, hOo, haO, hWo, hbW, hB, hBn, hBS, hC, hCn, hCT, ?_⟩
  filter_upwards [hA, hJ] with i hiA hiJ
  have hMap : MapsTo (fun v : X × Y ↦ (ζ i v.1, χ v.2)) (O ×ˢ W) B := by
    intro v hv
    have hFirst : ζ i v.1 ∈ U := hJO (mk_mem_prod hiJ (hOO hv.1))
    exact hUV (mk_mem_prod hFirst (hWV hv.2))
  exact ⟨hMap, fun v hv ↦ hAD (mk_mem_prod hiA (hBSD (hMap hv)).2)⟩

end TauCeti

/-- Along an open map out of a weakly locally compact space, every compact subset of the range is
contained in the image of a compact set. -/
theorem IsOpenMap.exists_isCompact_subset_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f)
    {K : Set Y} (hK : IsCompact K) (hKf : K ⊆ range f) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ f '' L := by
  choose s hc hmem using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ f '' interior (s x))
    (fun x ↦ hf _ isOpen_interior) fun _ hy ↦ by
      obtain ⟨x, rfl⟩ := hKf hy
      exact mem_iUnion.2 ⟨x, mem_image_of_mem f (mem_interior_iff_mem_nhds.2 (hmem x))⟩
  refine ⟨⋃ x ∈ t, s x, t.isCompact_biUnion fun x _ ↦ hc x, ht.trans ?_⟩
  rw [image_iUnion₂]
  exact iUnion₂_mono fun x _ ↦ image_mono interior_subset

/-- Along a continuous open map out of a weakly locally compact space, every closed compact subset
of the range is the image of a compact set: the intersection of its preimage with a compact set
whose image covers it. -/
theorem IsOpenMap.exists_isCompact_image_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] {f : X → Y} (hf : IsOpenMap f)
    (hfc : Continuous f) {K : Set Y} (hK : IsCompact K) (hKc : IsClosed K) (hKf : K ⊆ range f) :
    ∃ L : Set X, IsCompact L ∧ f '' L = K := by
  obtain ⟨L, hL, hKL⟩ := hf.exists_isCompact_subset_image hK hKf
  refine ⟨L ∩ f ⁻¹' K, hL.inter_right (hKc.preimage hfc), ?_⟩
  rw [image_inter_preimage, inter_eq_right.2 hKL]

/-- A continuous injection from a weakly locally compact space into a Hausdorff space restricts
to a topological embedding on some open neighbourhood of any compact set. -/
theorem Continuous.exists_opens_isEmbedding_restrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [WeaklyLocallyCompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hinj : Function.Injective f) {K : Set X} (hK : IsCompact K) :
    ∃ W : TopologicalSpace.Opens X, K ⊆ W ∧ IsEmbedding fun q : W => f q := by
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have h : IsEmbedding fun q : L => f q :=
    ((hf.comp continuous_subtypeVal).isClosedEmbedding
      (hinj.comp Subtype.val_injective)).isEmbedding
  exact ⟨⟨interior L, isOpen_interior⟩, hKL, h.comp (IsEmbedding.inclusion interior_subset)⟩

/-- Removing a point from a locally compact `T₁` space yields a locally compact subspace. -/
instance Subtype.instLocallyCompactSpaceNe {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T1Space X] {x₀ : X} : LocallyCompactSpace {x : X // x ≠ x₀} :=
  isClosed_singleton.isOpen_compl.locallyCompactSpace

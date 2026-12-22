/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Compact sets in uniform spaces: separating maps, disjoint images and near retractions

A continuous injection of a compact uniform space into a Hausdorff uniform space is uniformly
inducing (`Continuous.isUniformInducing_of_injective`).

## Finite subfamilies of separating maps

If continuous maps `f i : X → Y` from a compact uniform space separate points through a closed
set `V` (`∀ i, (f i x, f i y) ∈ V` implies `x = y`), then for every entourage `W` there is a
finite set `F` of indices such that `∀ i ∈ F, (f i x, f i y) ∈ V` already implies `(x, y) ∈ W`
(`TauCeti.exists_finset_forall_mem_of_isClosed`). The closed sets
`{(x, y) | (f i x, f i y) ∈ V}` meet the compact complement of the interior of `W` in the empty
set, so finitely many of them already do.

## Disjoint images of compact sets

Finitely many pairwise disjoint compact closed sets `F i` have an entourage `U` whose images
`U.image (F i)` are pairwise disjoint (`TauCeti.exists_mem_uniformity_disjoint_image`), by
intersecting the entourages that Mathlib's `Disjoint.exists_uniform_thickening` gives for each pair.

## Near retractions onto compact sets

Let `S` be a compact subset of a uniform space `X`, and assign to every point `s ∈ S` a
neighbourhood `G s`. There are a neighbourhood `U` of `S` and a map `r : X → X` sending `U` into
`S`, not necessarily continuous, which is close to the identity relative to the sets `G s`: every
point of `U` has a neighbourhood `V` such that `V` and the image under `r` of `V ∩ U` lie in a
single set `G s` (`IsCompact.exists_mem_nhdsSet_mapsTo_forall_exists_nhds`). Such maps compare
cochains on a neighbourhood of `S` with cochains on `S` itself, for instance in the continuity of
Alexander–Spanier cohomology for compact subsets.

If `X = A ∪ B` is covered by two closed sets with compact intersection, there is a map
`ρ : X → X` close to the identity in the same sense at every point of `X`, which sends `A` into
`A`, `B` into `B`, and the points near any point of `A` (of `B`) into `A` (into `B`)
(`IsCompact.exists_mapsTo_mapsTo_forall_exists_nhds`). This is what excision for closed covers in
Alexander–Spanier cohomology uses.

## Neighbourhoods of the diagonal of a compact space

On a compact R₁ space the neighbourhoods of the diagonal are the entourages of the uniformity
`uniformSpaceOfCompactR1`, so every one contains the composite `D₁ ○ D₁` of a smaller one
(`TauCeti.exists_mem_nhdsSet_diagonal_comp_subset`).
-/

public section

open Function Set

/-- A continuous injection from a compact uniform space into a Hausdorff uniform
space induces the source uniformity. -/
theorem Continuous.isUniformInducing_of_injective {α : Type*} [UniformSpace α] [CompactSpace α]
    {β : Type*} [UniformSpace β] [T2Space β] {f : α → β}
    (hf : Continuous f) (hfi : Injective f) : IsUniformInducing f := by
  have : CompactSpace (range f) := isCompact_iff_compactSpace.1 (isCompact_range hf)
  let e := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph
  have hcomp : e.symm ∘ e = id := funext e.symm_apply_apply
  have he : IsUniformInducing e :=
    IsUniformInducing.of_comp (CompactSpace.uniformContinuous_of_continuous e.continuous)
      (CompactSpace.uniformContinuous_of_continuous e.symm.continuous)
      (hcomp ▸ IsUniformInducing.id)
  exact (isUniformInducing_val (range f)).comp he

namespace TauCeti

open Function Set
open scoped Uniformity

variable {X : Type*} [UniformSpace X]

/-- Finitely many pairwise disjoint compact closed sets `F i` in a uniform space have an entourage
whose images of the `F i` are pairwise disjoint. -/
theorem exists_mem_uniformity_disjoint_image {ι : Type*} [Finite ι] {F : ι → Set X}
    (hK : ∀ i, IsCompact (F i)) (hF : ∀ i, IsClosed (F i))
    (hdisj : Pairwise (Disjoint on F)) :
    ∃ U ∈ 𝓤 X, Pairwise (Disjoint on fun i ↦ SetRel.image U (F i)) := by
  have hpair (p : ι × ι) : ∃ V ∈ 𝓤 X,
      p.1 ≠ p.2 → Disjoint (SetRel.image V (F p.1)) (SetRel.image V (F p.2)) := by
    by_cases hp : p.1 = p.2
    · exact ⟨univ, Filter.univ_mem, fun h ↦ (h hp).elim⟩
    · obtain ⟨V, hV, hd⟩ := (hdisj hp).exists_uniform_thickening (hK p.1) (hF p.2)
      -- The image under the symmetrization of `V` lies in the `V`-thickening.
      have himage (A : Set X) : (SetRel.symmetrize V).image A ⊆ ⋃ x ∈ A, SetRel.ball V x :=
        fun b hb ↦ by
          obtain ⟨a, ha, hab⟩ := SetRel.mem_image.1 hb
          exact mem_iUnion₂.2
            ⟨a, ha, SetRel.mem_ball.2 (SetRel.mem_inv.1 (SetRel.symmetrize_subset_inv hab))⟩
      exact ⟨_, symmetrize_mem_uniformity hV, fun _ ↦ hd.mono (himage _) (himage _)⟩
  choose V hV hd using hpair
  refine ⟨⋂ p, V p, Filter.iInter_mem.2 hV, fun i j hij ↦ (hd (i, j) hij).mono ?_ ?_⟩ <;>
    exact SetRel.image_subset_image_left (iInter_subset V (i, j))

variable [CompactSpace X]

/-- **Finite windows.** On a compact uniform space, if continuous maps `f i` into a topological
space `Y` separate points through a closed set `V`, then for every entourage `W` a finite set `F`
of indices suffices: `(f i x, f i y) ∈ V` for every `i ∈ F` implies `(x, y) ∈ W`. -/
theorem exists_finset_forall_mem_of_isClosed {ι Y : Type*} [TopologicalSpace Y] {f : ι → X → Y}
    (hf : ∀ i, Continuous (f i)) {V : Set (Y × Y)} (hV : IsClosed V)
    (hsep : ∀ x y, (∀ i, (f i x, f i y) ∈ V) → x = y) {W : Set (X × X)} (hW : W ∈ 𝓤 X) :
    ∃ F : Finset ι, ∀ x y, (∀ i ∈ F, (f i x, f i y) ∈ V) → (x, y) ∈ W := by
  have hK : IsCompact (interior W)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hclosed (i : ι) : IsClosed {p : X × X | (f i p.1, f i p.2) ∈ V} :=
    hV.preimage (((hf i).comp continuous_fst).prodMk ((hf i).comp continuous_snd))
  obtain ⟨F, hF⟩ := hK.elim_finite_subfamily_closed _ hclosed <| by
    refine Set.disjoint_left.2 fun p hp hmem ↦ hp ?_
    obtain ⟨x, y⟩ := p
    obtain rfl : x = y := hsep x y fun i ↦ Set.mem_iInter.1 hmem i
    exact refl_mem_uniformity (interior_mem_uniformity hW)
  refine ⟨F, fun x y hxy ↦ interior_subset (by_contra fun hp ↦ ?_)⟩
  exact Set.disjoint_left.1 hF hp (Set.mem_iInter₂.2 fun i hi ↦ hxy i hi)

end TauCeti

open Topology

/-- **Near retractions onto a compact set.** Let `S` be a compact subset of a uniform space and
assign to every `s ∈ S` a neighbourhood `G s` of `s`. There are a neighbourhood `U` of `S` and a
map `r : X → X` sending `U` into `S` such that every point of `U` has a neighbourhood `V` for which
`V` and `r '' (V ∩ U)` lie in a single set `G s`.

The map `r` sends each point of `U` to a point of `S` that is close to it; it is not continuous in
general. -/
theorem IsCompact.exists_mem_nhdsSet_mapsTo_forall_exists_nhds {X : Type*} [UniformSpace X]
    {S : Set X} (hS : IsCompact S) {G : S → Set X} (hG : ∀ s : S, G s ∈ 𝓝 (s : X)) :
    ∃ U ∈ 𝓝ˢ S, ∃ r : X → X, Set.MapsTo r U S ∧
      ∀ y ∈ U, ∃ s : S, ∃ V ∈ 𝓝 y, V ⊆ G s ∧ Set.MapsTo r (V ∩ U) (G s) := by
  classical
  -- A Lebesgue entourage `D` of the cover by the sets `G s`, and a symmetric `E` with
  -- `E ○ E ○ E ⊆ D`.
  obtain ⟨D, hD, hDG⟩ := lebesgue_number_lemma_nhds' hS (U := fun x hx ↦ G ⟨x, hx⟩)
    fun x hx ↦ hG ⟨x, hx⟩
  obtain ⟨E, hE, hEs, hEEE⟩ := comp_comp_symm_mem_uniformity_sets hD
  -- `U` is the `E`-neighbourhood of `S`, and `r` picks an `E`-close point of `S`.
  let U : Set X := {x | ∃ s ∈ S, (s, x) ∈ E}
  let r : X → X := fun x ↦ if h : ∃ s ∈ S, (s, x) ∈ E then h.choose else x
  have hr (x : X) (hx : x ∈ U) : r x ∈ S ∧ (r x, x) ∈ E := by
    simp only [U, Set.mem_ofPred_eq] at hx
    simp only [r, dite_eq_left hx]
    exact hx.choose_spec
  have hE3 {a b c d : X} (hab : (a, b) ∈ E) (hbc : (b, c) ∈ E) (hcd : (c, d) ∈ E) :
      (a, d) ∈ D :=
    hEEE ⟨c, ⟨b, hab, hbc⟩, hcd⟩
  refine ⟨U, mem_nhdsSet_iff_forall.2 fun s hs ↦ ?_, r, fun x hx ↦ (hr x hx).1, fun y hy ↦ ?_⟩
  · exact Filter.mem_of_superset (mem_nhds_left s hE) fun x hx ↦ ⟨s, hs, hx⟩
  · -- Near `y`, everything is `D`-close to the point `r y` of `S`.
    obtain ⟨hyS, hyE⟩ := hr y hy
    obtain ⟨s, hs⟩ := hDG (r y) hyS
    refine ⟨s, {x | (y, x) ∈ E}, mem_nhds_left y hE, fun x hx ↦ hs ?_, fun x hx ↦ hs ?_⟩
    · exact hE3 (refl_mem_uniformity hE) (SetRel.symm E hx) (SetRel.symm E hyE)
    · exact hE3 (hr x hx.2).2 (SetRel.symm E hx.1) (SetRel.symm E hyE)

/-- **Near retractions for a closed cover.** Let `X = A ∪ B` be a uniform space covered by two
closed sets whose intersection is compact, and assign to every point `p` a neighbourhood `G p`.
There is a map `ρ : X → X`, not necessarily continuous, sending `A` into `A` and `B` into `B`, such
that every point `x` has a neighbourhood `V` for which `V` and `ρ '' V` lie in a single set `G p`,
where `p` lies in `A` and `ρ '' V` lies in `A` if `x ∈ A`, and likewise for `B`. -/
theorem IsCompact.exists_mapsTo_mapsTo_forall_exists_nhds {X : Type*} [UniformSpace X]
    {A B : Set X} (hC : IsCompact (A ∩ B)) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = Set.univ) {G : X → Set X} (hG : ∀ x, G x ∈ 𝓝 x) :
    ∃ ρ : X → X, Set.MapsTo ρ A A ∧ Set.MapsTo ρ B B ∧ ∀ x, ∃ p, ∃ V ∈ 𝓝 x, V ⊆ G p ∧
      Set.MapsTo ρ V (G p) ∧ (x ∈ A → p ∈ A ∧ Set.MapsTo ρ V A) ∧
        (x ∈ B → p ∈ B ∧ Set.MapsTo ρ V B) := by
  classical
  obtain ⟨U, hU, r, hrU, hr⟩ :=
    hC.exists_mem_nhdsSet_mapsTo_forall_exists_nhds (G := fun s ↦ G s) fun s ↦ hG s
  obtain ⟨W, hWo, hCW, hWU⟩ := hC.exists_isOpen_closure_subset hU
  -- `ρ` follows `r` on the closed neighbourhood `closure W` of `A ∩ B`, and is the identity
  -- elsewhere.
  let ρ : X → X := fun x ↦ if x ∈ closure W then r x else x
  have hρW {x : X} (hx : x ∈ closure W) : ρ x = r x := ite_eq_left_iff.2 fun h ↦ (h hx).elim
  have hρW' {x : X} (hx : x ∉ closure W) : ρ x = x := ite_eq_right_iff.2 fun h ↦ (hx h).elim
  -- `ρ` preserves every set containing `A ∩ B`, since `r` maps `closure W` into `A ∩ B`.
  have hρS {S : Set X} (hS : A ∩ B ⊆ S) : Set.MapsTo ρ S S := fun x hx ↦ by
    by_cases h : x ∈ closure W
    · rw [hρW h]
      exact hS (hrU (hWU h))
    · rwa [hρW' h]
  have hρA : Set.MapsTo ρ A A := hρS Set.inter_subset_left
  have hρB : Set.MapsTo ρ B B := hρS Set.inter_subset_right
  -- Near each point, `ρ` maps into `A` or into `B`, as the point lies in `A` or in `B`.
  have hloc (x : X) : ∃ V ∈ 𝓝 x, (x ∈ A → Set.MapsTo ρ V A) ∧ (x ∈ B → Set.MapsTo ρ V B) := by
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have hWAB : Set.MapsTo ρ W (A ∩ B) := fun y hy ↦
        hρW (subset_closure hy) ▸ hrU (hWU (subset_closure hy))
      exact ⟨W, hWo.mem_nhds (hCW ⟨hxA, hxB⟩), fun _ ↦ hWAB.mono_right Set.inter_subset_left,
        fun _ ↦ hWAB.mono_right Set.inter_subset_right⟩
    · exact ⟨Bᶜ, hB.isOpen_compl.mem_nhds hxB,
        fun _ ↦ hρA.mono_left (Set.compl_subset_iff_union.2 ((Set.union_comm B A).trans hAB)),
        fun h ↦ (hxB h).elim⟩
    · exact ⟨Aᶜ, hA.isOpen_compl.mem_nhds hxA, fun h ↦ (hxA h).elim,
        fun _ ↦ hρB.mono_left (Set.compl_subset_iff_union.2 hAB)⟩
    · exact ((hAB ▸ Set.mem_univ x : x ∈ A ∪ B).elim hxA hxB).elim
  refine ⟨ρ, hρA, hρB, fun x ↦ ?_⟩
  obtain ⟨V₀, hV₀, hV₀A, hV₀B⟩ := hloc x
  by_cases hx : x ∈ closure W
  · -- Near `closure W`, the near retraction `r` keeps `V` and `ρ '' V` inside `G s`.
    obtain ⟨s, V, hV, hVG, hrV⟩ := hr x (hWU hx)
    refine ⟨s, V ∩ V₀, Filter.inter_mem hV hV₀, Set.inter_subset_left.trans hVG,
      fun y hy ↦ ?_, fun h ↦ ⟨s.property.1, (hV₀A h).mono_left Set.inter_subset_right⟩,
      fun h ↦ ⟨s.property.2, (hV₀B h).mono_left Set.inter_subset_right⟩⟩
    by_cases hy' : y ∈ closure W
    · rw [hρW hy']
      exact hrV ⟨hy.1, hWU hy'⟩
    · rw [hρW' hy']
      exact hVG hy.1
  · -- Away from `closure W`, `ρ` is the identity.
    refine ⟨x, (closure W)ᶜ ∩ (G x ∩ V₀),
      Filter.inter_mem (isClosed_closure.isOpen_compl.mem_nhds hx) (Filter.inter_mem (hG x) hV₀),
      fun y hy ↦ hy.2.1, fun y hy ↦ by rw [hρW' hy.1]; exact hy.2.1,
      fun h ↦ ⟨h, (hV₀A h).mono_left fun _ hy ↦ hy.2.2⟩,
      fun h ↦ ⟨h, (hV₀B h).mono_left fun _ hy ↦ hy.2.2⟩⟩

namespace TauCeti

/-- On a compact R₁ space, every neighbourhood `D` of the diagonal contains the composite `D₁ ○ D₁`
of a smaller one: the neighbourhoods of the diagonal are the entourages of
`uniformSpaceOfCompactR1`. -/
theorem exists_mem_nhdsSet_diagonal_comp_subset {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [R1Space X] {D : SetRel X X} (hD : D ∈ 𝓝ˢ (Set.diagonal X)) :
    ∃ D₁ ∈ 𝓝ˢ (Set.diagonal X), SetRel.comp D₁ D₁ ⊆ D := by
  let _ : UniformSpace X := uniformSpaceOfCompactR1
  rw [nhdsSet_diagonal_eq_uniformity] at hD ⊢
  exact comp_mem_uniformity_sets hD

end TauCeti

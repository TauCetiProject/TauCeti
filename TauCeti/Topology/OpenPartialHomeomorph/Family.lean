/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Compact coordinate ranges for families of open partial homeomorphisms

Joint convergence of a moving parameter and coordinate change gives one product of open
neighbourhoods on which both coordinate readings have fixed compact ranges. The compact sets
are neighbourhoods of the corresponding limiting coordinates and fit inside the eventual
sources and targets. The index family may be along any filter.
-/

public section

open Filter Set Topology

namespace OpenPartialHomeomorph

/-- A moving parameter and an eventual family of compatible charts with joint limits at a
base point admit a fixed open product neighbourhood on which the original and transformed
coordinate readings lie in compact neighbourhoods in the common chart source and target. -/
theorem exists_isCompact_mapsTo_prod_of_tendsto
    {κ X Y P E F : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace E] [LocallyCompactSpace (P × E)] [TopologicalSpace F] [LocallyCompactSpace F]
    {l : Filter κ} {a : X} {b : Y} {p : P} {q : F}
    (ζ : κ → X → P) (χ : Y → E) (e : κ → OpenPartialHomeomorph (P × E) F)
    (hζ : Tendsto (fun x : κ × X ↦ ζ x.1 x.2) (l ×ˢ 𝓝 a) (𝓝 p))
    (hχ : ContinuousAt χ b)
    {S : Set (P × E)} (hS : S ∈ 𝓝 (p, χ b))
    {T : Set F} (hT : T ∈ 𝓝 q)
    (hST : ∀ᶠ i in l, S ⊆ (e i).source ∧ T ⊆ (e i).target)
    (he : Tendsto (fun x : κ × (P × E) ↦ e x.1 x.2) (l ×ˢ 𝓝 (p, χ b)) (𝓝 q)) :
    ∃ (O : Set X) (W : Set Y) (B : Set (P × E)) (C : Set F),
      IsOpen O ∧ a ∈ O ∧ IsOpen W ∧ b ∈ W ∧ IsCompact B ∧ B ∈ 𝓝 (p, χ b) ∧ B ⊆ S ∧
      IsCompact C ∧ C ∈ 𝓝 q ∧ C ⊆ T ∧
      ∀ᶠ i in l, B ⊆ (e i).source ∧ C ⊆ (e i).target ∧
        MapsTo (fun v : X × Y ↦ (ζ i v.1, χ v.2)) (O ×ˢ W) B ∧
        MapsTo (fun v : X × Y ↦ e i (ζ i v.1, χ v.2)) (O ×ˢ W) C := by
  obtain ⟨C, ⟨hCn, hC⟩, hCT⟩ := (compact_basis_nhds q).mem_iff.1 hT
  obtain ⟨A, hA, D, hD, hAD⟩ := mem_prod_iff.1 (he hCn)
  obtain ⟨B, ⟨hBn, hB⟩, hBSD⟩ := (compact_basis_nhds (p, χ b)).mem_iff.1 (inter_mem hS hD)
  have hBS := hBSD.trans inter_subset_left
  have hBprod : B ∈ 𝓝 p ×ˢ 𝓝 (χ b) := by rwa [← nhds_prod_eq]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hBprod
  obtain ⟨J, hJ, O', hO', hJO⟩ := mem_prod_iff.1 (hζ hU)
  obtain ⟨O, hOO, hOo, haO⟩ := eventually_nhds_iff.1 hO'
  obtain ⟨W, hW, hWo, hbW⟩ := eventually_nhds_iff.1 (hχ hV)
  refine ⟨O, W, B, C, hOo, haO, hWo, hbW, hB, hBn, hBS, hC, hCn, hCT, ?_⟩
  filter_upwards [hA, hJ, hST] with i hiA hiJ hiST
  have hMap : MapsTo (fun v : X × Y ↦ (ζ i v.1, χ v.2)) (O ×ˢ W) B := by
    intro v hv
    have hFirst : ζ i v.1 ∈ U := hJO (show (i, v.1) ∈ J ×ˢ O' from ⟨hiJ, hOO _ hv.1⟩)
    exact hUV ⟨hFirst, hW _ hv.2⟩
  exact ⟨hBS.trans hiST.1, hCT.trans hiST.2, hMap, fun v hv ↦
    hAD (show (i, (ζ i v.1, χ v.2)) ∈ A ×ˢ D from ⟨hiA, (hBSD (hMap hv)).2⟩)⟩

end OpenPartialHomeomorph

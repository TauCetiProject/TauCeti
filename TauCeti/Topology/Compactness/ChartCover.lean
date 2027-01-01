/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.Compactness.LocallyCompact

/-! # Compact chart covers from open embeddings

A compact set covered by open embeddings admits a finite cover by images of compact pieces
inside any prescribed open neighborhood. Only points of the compact set need charts.

## References

* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Cover a compact set by finitely many compact chart pieces whose images stay in a given open
neighborhood. The interiors of the pieces already cover the compact set. -/
theorem exists_finiteCompactChartCover {Z ι : Type*} [TopologicalSpace Z]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, LocallyCompactSpace (X i)]
    {c : ∀ i, X i → Z} (hc : ∀ i, IsOpenEmbedding (c i))
    {A V : Set Z} (hcover : ∀ z ∈ A, ∃ i x, c i x = z) (hA : IsCompact A) (hV : IsOpen V)
    (hAV : A ⊆ V) :
    ∃ (i : A → ι) (C : ∀ x : A, Set (X (i x))) (s : Finset A),
      (∀ x ∈ s, IsCompact (C x) ∧ c (i x) '' C x ⊆ V) ∧
      A ⊆ ⋃ x ∈ s, c (i x) '' interior (C x) := by
  choose i p hp using fun x : A ↦ hcover (x : Z) x.property
  have hsmall (x : A) : ∃ C : Set (X (i x)),
      IsCompact C ∧ p x ∈ interior C ∧ C ⊆ c (i x) ⁻¹' V := by
    have hv : c (i x) (p x) ∈ V := hp x ▸ hAV x.property
    obtain ⟨C, hC, hPC, hCV⟩ := exists_compact_between (isCompact_singleton (x := p x))
      (hV.preimage (hc (i x)).continuous) (singleton_subset_iff.mpr hv)
    exact ⟨C, hC, hPC (mem_singleton _), hCV⟩
  choose C hC hpC hCV using hsmall
  let W : A → Set Z := fun x ↦ c (i x) '' interior (C x)
  have hW (x : A) : W x ∈ 𝓝 (x : Z) :=
    ((hc (i x)).isOpenMap _ isOpen_interior).mem_nhds ⟨p x, hpC x, hp x⟩
  obtain ⟨s, hs⟩ := hA.elim_nhds_subcover' (fun x hx ↦ W ⟨x, hx⟩) (fun x hx ↦ hW ⟨x, hx⟩)
  exact ⟨i, C, s, fun x _ ↦ ⟨hC x, image_subset_iff.mpr (hCV x)⟩, hs⟩

end TauCeti

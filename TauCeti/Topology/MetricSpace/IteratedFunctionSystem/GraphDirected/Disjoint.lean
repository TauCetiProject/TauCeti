/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic

/-!
# Disjoint images along walks of a graph-directed system

Let `G : TauCeti.GraphIFS V ι X` be a graph-directed system and `U v` a set for each vertex, such
that the map of each edge is injective on the set of its target and sends it into the set of its
source, with disjoint images for distinct edges with the same source. Then the images of the sets
`U w` under the composites along two walks from the same vertex, neither of which is a prefix of the
other, are disjoint (`TauCeti.GraphIFS.disjoint_wordMap_image`).

The proof adapts the induction on words first given in Tau Ceti for iterated function systems, as
`TauCeti.IFS.disjoint_wordMap_image`. That theorem is the case of a graph with one vertex and is
deduced from the one here.
-/

public section

open Set

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [MetricSpace X] {G : GraphIFS V ι X}

/-- Let the map of each edge be injective on the set `U` of its target and send it into the set of
its source, with disjoint images for distinct edges with the same source. Then the images of the
sets of the last vertices under two walks from the same vertex, neither of which is a prefix of the
other, are disjoint. -/
theorem disjoint_wordMap_image {U : V → Set X} (hinj : ∀ e, InjOn (G e) (U (G.tgt e)))
    (hU : ∀ e, MapsTo (G e) (U (G.tgt e)) (U (G.src e)))
    (hdisj : Pairwise fun e e' ↦ G.src e = G.src e' →
      Disjoint (G e '' U (G.tgt e)) (G e' '' U (G.tgt e')))
    {v w w' : V} {σ τ : List ι} (hσ : G.IsWalk v w σ) (hτ : G.IsWalk v w' τ) (hστ : ¬σ <+: τ)
    (hτσ : ¬τ <+: σ) : Disjoint (G.wordMap σ '' U w) (G.wordMap τ '' U w') := by
  induction hσ generalizing τ with
  | nil v => exact absurd List.nil_prefix hστ
  | @cons e w σ hσ ih =>
    cases τ with
    | nil => exact absurd List.nil_prefix hτσ
    | cons e' τ =>
      obtain ⟨he, hτ⟩ := MultiDigraph.isWalk_cons.1 hτ
      have hσU := (mapsTo_wordMap_of_isWalk hU hσ).image_subset
      have hτU := (mapsTo_wordMap_of_isWalk hU hτ).image_subset
      rw [IFS.wordMap_cons, IFS.wordMap_cons, image_comp, image_comp]
      by_cases hee : e = e'
      · subst hee
        simp only [List.cons_prefix_cons, true_and] at hστ hτσ
        exact (ih hτ hστ hτσ).image (hinj e) hσU hτU
      · exact (hdisj hee he.symm).mono (image_mono hσU) (image_mono hτU)

end TauCeti.GraphIFS

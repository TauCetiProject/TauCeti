/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition

/-!
# The open set condition for graph-directed systems

A graph-directed system `G : TauCeti.GraphIFS V ι X` satisfies the *open set condition*
(`TauCeti.GraphIFS.OpenSetCondition`) if there are nonempty open sets `U v`, one for each vertex,
such that the map of each edge sends the set of its target into the set of its source, and the
images under two distinct edges with the same source are disjoint. Nothing is asked of the sets of
different vertices, which may overlap. Over a graph with one vertex it is the open set condition of
the iterated function system of the maps (`TauCeti.GraphIFS.openSetCondition_iff_toIFS`).

If the maps are injective, the images of the sets `U w` under the composites along two walks from
the same vertex, neither of which is a prefix of the other, are disjoint; this is
`TauCeti.GraphIFS.disjoint_wordMap_image`, in the file `GraphDirected/Disjoint.lean`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829. In place of the open sets they take compact sets with
  nonempty interior whose images do not overlap; the interiors are then open sets as here.
-/

public section

open Set

namespace TauCeti.GraphIFS

variable {V ι X : Type*} [MetricSpace X] {G : GraphIFS V ι X}

variable (G) in
/-- A graph-directed system satisfies the *open set condition* if there are nonempty open sets
`U v`, one for each vertex, such that the map of each edge sends the set of its target into the set
of its source and the images `G e '' U (G.tgt e)` under distinct edges with the same source are
disjoint. -/
def OpenSetCondition : Prop :=
  ∃ U : V → Set X, (∀ v, IsOpen (U v)) ∧ (∀ v, (U v).Nonempty) ∧
    (∀ e, MapsTo (G e) (U (G.tgt e)) (U (G.src e))) ∧
      Pairwise fun e e' ↦ G.src e = G.src e' →
        Disjoint (G e '' U (G.tgt e)) (G e' '' U (G.tgt e'))

theorem openSetCondition_iff :
    G.OpenSetCondition ↔ ∃ U : V → Set X, (∀ v, IsOpen (U v)) ∧ (∀ v, (U v).Nonempty) ∧
      (∀ e, MapsTo (G e) (U (G.tgt e)) (U (G.src e))) ∧
        Pairwise fun e e' ↦ G.src e = G.src e' →
          Disjoint (G e '' U (G.tgt e)) (G e' '' U (G.tgt e')) :=
  Iff.rfl

/-- Over a graph with one vertex, on which every edge is a loop, the open set condition is that of
the iterated function system of the maps. -/
theorem openSetCondition_iff_toIFS [Subsingleton V] [Nonempty V] :
    G.OpenSetCondition ↔ G.toIFS.OpenSetCondition := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [IFS.openSetCondition_iff]
  constructor
  · rintro ⟨U, hUo, hU₀, hU, hdisj⟩
    refine ⟨U v, hUo v, hU₀ v, fun e ↦ ?_, fun e e' he ↦ ?_⟩
    · simpa only [Subsingleton.elim _ v] using hU e
    · simpa only [Subsingleton.elim _ v] using hdisj he (Subsingleton.elim _ _)
  · rintro ⟨U, hUo, hU₀, hU, hdisj⟩
    exact ⟨fun _ ↦ U, fun _ ↦ hUo, fun _ ↦ hU₀, hU, fun e e' he _ ↦ hdisj he⟩

end TauCeti.GraphIFS

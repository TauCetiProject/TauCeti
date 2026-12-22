/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BrauerGraph.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic

/-!
# The successor quiver of a Brauer graph

There is one quiver vertex per edge. An active dart gives an arrow from its edge to the
edge of its successor. Keeping the dart in the arrow distinguishes parallel arrows, including
the two possible loops at a single quiver vertex.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061v3](https://arxiv.org/abs/1612.00061v3),
  §§2.2–2.3.
-/

public section

namespace TauCeti.BrauerGraph

variable {D : Type*} (G : BrauerGraph D)

/-- An edge tagged by its Brauer graph, so the quiver remembers the multiplicities. -/
@[ext] structure Node where
  /-- The underlying pair of half-edges. -/
  edge : G.map.Edge

instance [Finite D] : Finite G.Node :=
  Finite.of_injective Node.edge fun ⟨_⟩ ⟨_⟩ h => congrArg Node.mk h

/-- The quiver vertex containing a given dart. -/
def node (d : D) : G.Node := ⟨G.map.edgeOf d⟩

@[simp]
theorem node_edge (d : D) : (G.node d).edge = G.map.edgeOf d := (rfl)

@[simp]
theorem node_out (i : G.Node) : G.node i.edge.out = i :=
  Node.ext (G.map.edgeOf_out i.edge)

@[simp]
theorem node_opposite (d : D) : G.node (G.map.α d) = G.node d :=
  congrArg Node.mk (G.map.edgeOf_α d)

theorem node_eq_node_iff {d e : D} :
    G.node d = G.node e ↔ e = d ∨ e = G.map.α d := by
  rw [node, node, Node.mk.injEq, G.map.edgeOf_eq_edgeOf_iff]

variable {G}

/-- An incidence specifying a successor arrow with given endpoints. -/
@[ext] structure Arrow (i j : G.Node) where
  /-- The starting half-edge. -/
  dart : D
  /-- The dart contributes an arrow. -/
  active : G.Active dart
  /-- Source edge. -/
  src : G.node dart = i
  /-- Target edge. -/
  tgt : G.node (G.map.σ dart) = j

instance (G : BrauerGraph D) : Quiver G.Node where
  Hom := Arrow

/-- The successor arrow at an active half-edge. -/
def arrow {d : D} (h : G.Active d) : G.node d ⟶ G.node (G.map.σ d) :=
  ⟨d, h, rfl, rfl⟩

@[simp]
theorem arrow_dart {d : D} (h : G.Active d) : (arrow h).dart = d := (rfl)

/-- Outgoing arrows are determined by their darts, including the target index. -/
theorem outgoing_injective (i : G.Node) :
    Function.Injective fun a : Σ j, i ⟶ j => a.2.dart := by
  rintro ⟨_, d, hd, hs, rfl⟩ ⟨_, e, he, ht, rfl⟩ (rfl : d = e)
  rfl

/-- Incoming arrows are determined by their darts, including the source index. -/
theorem incoming_injective (j : G.Node) :
    Function.Injective fun a : Σ i, i ⟶ j => a.2.dart := by
  rintro ⟨_, d, hd, rfl, ht⟩ ⟨_, e, he, rfl, hu⟩ (rfl : d = e)
  rfl

/-- An injectively labelled family of incidences at an edge has size at most two. -/
private theorem card_le_two {A : Type*} {f : A → D} (hf : Function.Injective f)
    (i : G.Node) (hi : ∀ a, G.node (f a) = i) : ENat.card A ≤ 2 := by
  classical
  have h (a : A) : f a = i.edge.out ∨ f a = G.map.α i.edge.out :=
    G.map.edgeOf_eq_edgeOf_iff.mp
      ((G.map.edgeOf_out i.edge).trans (congrArg Node.edge (hi a)).symm)
  have hinj : Function.Injective fun a => decide (f a = i.edge.out) := by
    intro a b hab
    apply hf
    rcases h a with ha | ha <;> rcases h b with hb | hb <;>
      simp_all [G.map.α_free]
  exact (ENat.card_le_card_of_injective hinj).trans (by
    simp [ENat.card_eq_coe_fintype_card])

/-- The two darts at an edge bound both stars of the corresponding quiver vertex. -/
theorem hasTwoBranches (G : BrauerGraph D) : PathAlgebra.HasTwoBranches G.Node where
  outgoing i := card_le_two (outgoing_injective i) i fun a => a.2.src
  incoming i := card_le_two (G.map.σ.injective.comp (incoming_injective i)) i fun a => a.2.tgt

end TauCeti.BrauerGraph

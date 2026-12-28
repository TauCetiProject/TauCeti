/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BrauerGraph.Basic
public import TauCeti.RepresentationTheory.Quiver.Bisection.Basic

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
theorem node_α (d : D) : G.node (G.map.α d) = G.node d :=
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

/-- In the successor quiver an arrow from `i` to `j` is an active dart on
edge `i` whose rotation lies on edge `j`. -/
instance (G : BrauerGraph D) : Quiver G.Node where
  Hom := Arrow

/-- Two successor arrows with the same endpoints agree if their darts agree. -/
@[ext]
theorem Arrow.hom_ext {i j : G.Node} {a b : i ⟶ j} (h : a.dart = b.dart) : a = b :=
  Arrow.ext h

/-- The successor arrow at an active half-edge. -/
def arrow {d : D} (h : G.Active d) : G.node d ⟶ G.node (G.map.σ d) :=
  ⟨d, h, rfl, rfl⟩

@[simp]
theorem arrow_dart {d : D} (h : G.Active d) : (arrow h).dart = d := (rfl)

/-- Outgoing arrows are determined by their darts, including the target index. -/
theorem outgoing_dart_injective (i : G.Node) :
    Function.Injective fun a : Σ j, i ⟶ j => a.2.dart := by
  rintro ⟨_, d, hd, hs, rfl⟩ ⟨_, e, he, ht, rfl⟩ (rfl : d = e)
  rfl

/-- Incoming arrows are determined by their darts, including the source index. -/
theorem incoming_dart_injective (j : G.Node) :
    Function.Injective fun a : Σ i, i ⟶ j => a.2.dart := by
  rintro ⟨_, d, hd, rfl, ht⟩ ⟨_, e, he, rfl, hu⟩ (rfl : d = e)
  rfl

private theorem dart_eq_of_iff {d e : D} {i : G.Node}
    (hd : G.node d = i) (he : G.node e = i) (h : d = i.edge.out ↔ e = i.edge.out) :
    d = e := by
  by_cases h₁ : d = i.edge.out
  · exact h₁.trans (h.mp h₁).symm
  have h₂ := mt h.mpr h₁
  have hd' := G.node_eq_node_iff.mp ((G.node_out i).trans hd.symm)
  have he' := G.node_eq_node_iff.mp ((G.node_out i).trans he.symm)
  exact (hd'.resolve_left h₁).trans (he'.resolve_left h₂).symm

open scoped Classical in
/-- The sign at either end records whether the incident dart is the chosen
representative of that edge. At the target the incident dart is the rotated one. -/
noncomputable def bisection (G : BrauerGraph D) : PathAlgebra.Bisection G.Node where
  sourceSign {i _} a := decide (a.dart = i.edge.out)
  targetSign {_ j} a := decide (G.map.σ a.dart = j.edge.out)
  sourceSign_injective i := by
    intro a b h
    exact outgoing_dart_injective i (dart_eq_of_iff a.2.src b.2.src (decide_eq_decide.mp h))
  targetSign_injective j := by
    intro a b h
    exact incoming_dart_injective j (G.map.σ.injective
      (dart_eq_of_iff a.2.tgt b.2.tgt (decide_eq_decide.mp h)))

@[simp]
theorem bisection_sourceSign {i j : G.Node} (a : i ⟶ j) :
    G.bisection.sourceSign a = true ↔ a.dart = i.edge.out := by
  simp [bisection]

@[simp]
theorem bisection_targetSign {i j : G.Node} (a : i ⟶ j) :
    G.bisection.targetSign a = true ↔ G.map.σ a.dart = j.edge.out := by
  simp [bisection]

/-- At most two arrows leave and at most two enter each vertex of the successor quiver,
counting parallel arrows separately. -/
theorem hasTwoBranches (G : BrauerGraph D) : PathAlgebra.HasTwoBranches G.Node :=
  G.bisection.hasTwoBranches

end TauCeti.BrauerGraph

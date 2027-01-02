/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BrauerGraph.Cycle

/-!
# Defining relations of a Brauer graph algebra

Type I identifies the two powered cycles at an edge. Type II kills a powered cycle
followed by its initial arrow. Type III kills a composable pair unless the second dart
is the rotation of the first. Thus a repeated loop is allowed by type III at a vertex
of valency one. On an exceptional edge type II makes its single loop square-zero.

The path algebra multiplies in composition order, with the first arrow on the right.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061v3](https://arxiv.org/abs/1612.00061v3),
  §2.4.
-/

public section

namespace TauCeti.BrauerGraph

open _root_.Quiver PathAlgebra

variable {D : Type*} (G : BrauerGraph D) (k : Type*) [Ring k]

/-- The three families generating the relation ideal in the successor quiver. -/
inductive Relation : pathAlgebra k G.Node → Prop
  /-- Type I, at an edge with two active darts. -/
  | difference {d : D} (h : G.Active d) (ho : G.Active (G.map.α d)) :
      Relation (ofPath ⟨_, _, poweredCycle h⟩ - ofPath ⟨_, _, poweredCycle ho⟩)
  /-- Type II, one step past the multiplicity power. -/
  | overrun {d : D} (h : G.Active d) :
      Relation (ofArrow (arrow h) * ofPath ⟨_, _, poweredCycle h⟩)
  /-- Type III, a turn that does not follow the rotation. -/
  | forbidden {i j l : G.Node} (a : i ⟶ j) (b : j ⟶ l) (hne : b.dart ≠ G.map.σ a.dart) :
      Relation (ofArrow b * ofArrow a)

variable [Finite D]

/-- The two-sided ideal of Brauer graph relations. -/
noncomputable def relationIdeal : Ideal (pathAlgebra k G.Node) :=
  (TwoSidedIdeal.span {x | G.Relation k x}).asIdeal

theorem relationIdeal_eq_span :
    G.relationIdeal k = (TwoSidedIdeal.span {x | G.Relation k x}).asIdeal := (rfl)

instance : (G.relationIdeal k).IsTwoSided := by
  unfold relationIdeal
  infer_instance

variable {G k}

theorem mem_relationIdeal_iff {x : pathAlgebra k G.Node} :
    x ∈ G.relationIdeal k ↔ x ∈ TwoSidedIdeal.span {y | G.Relation k y} := by
  rw [relationIdeal_eq_span, TwoSidedIdeal.mem_asIdeal]

/-- Each defining relation belongs to the ideal. -/
theorem Relation.mem {x : pathAlgebra k G.Node} (h : G.Relation k x) :
    x ∈ G.relationIdeal k :=
  mem_relationIdeal_iff.mpr (TwoSidedIdeal.subset_span h)

/-- Test containment of the relation ideal on the three families of generators. -/
theorem relationIdeal_le_iff {I : Ideal (pathAlgebra k G.Node)} [I.IsTwoSided] :
    G.relationIdeal k ≤ I ↔ ∀ ⦃x⦄, G.Relation k x → x ∈ I := by
  lift I to TwoSidedIdeal (pathAlgebra k G.Node) using (inferInstance : I.IsTwoSided)
  rw [relationIdeal_eq_span, TwoSidedIdeal.asIdeal_le_asIdeal]
  simp only [TwoSidedIdeal.span_le, Set.subset_def, Set.mem_ofPred_eq, SetLike.mem_coe,
    TwoSidedIdeal.mem_asIdeal]

/-- The single loop of an exceptional component squares to zero modulo the relations. -/
theorem ofArrow_sq_mem_relationIdeal_of_exceptional (k : Type*) [Ring k] {d : D} (h : G.Active d)
    (he : G.Exceptional d) : ofArrow (arrow h) ^ 2 ∈ G.relationIdeal k := by
  have hm := (Relation.overrun (k := k) h).mem
  rw [poweredCycle_of_exceptional h he, ← ofArrow_eq_ofPath] at hm
  rwa [sq]

/-- All relations have order at least two, even at truncated edges. -/
theorem relationIdeal_le_arrowIdeal_sq (G : BrauerGraph D) (k : Type*) [CommRing k] :
    G.relationIdeal k ≤ arrowIdeal k G.Node ^ 2 := by
  rw [relationIdeal_le_iff]
  intro x hx
  cases hx with
  | difference h ho =>
    apply Ideal.sub_mem
    · exact Ideal.pow_le_pow_right (two_le_length_poweredCycle h ho)
        (ofPath_mem_arrowIdeal_pow ⟨_, _, poweredCycle h⟩)
    · exact Ideal.pow_le_pow_right (two_le_length_poweredCycle ho (by rwa [G.map.α_α]))
        (ofPath_mem_arrowIdeal_pow ⟨_, _, poweredCycle ho⟩)
  | overrun h =>
    rw [ofArrow_mul_ofPath]
    have hl : 2 ≤ ((poweredCycle h).cons (arrow h)).length := by
      rw [Path.length_cons]
      exact Nat.succ_le_succ (length_poweredCycle_pos h)
    exact Ideal.pow_le_pow_right hl
      (ofPath_mem_arrowIdeal_pow ⟨_, _, (poweredCycle h).cons (arrow h)⟩)
  | forbidden a b _ =>
    rw [ofArrow_mul_ofArrow]
    have hl : 2 ≤ (a.toPath.cons b).length := by
      rw [Path.length_cons, Path.length_toPath]
    exact Ideal.pow_le_pow_right hl (ofPath_mem_arrowIdeal_pow ⟨_, _, a.toPath.cons b⟩)

end TauCeti.BrauerGraph

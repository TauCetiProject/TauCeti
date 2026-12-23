/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Basic

/-!
# Brauer graphs and truncation

The darts of a combinatorial map are the half-edges of a Brauer graph. The vertex quotient
carries the multiplicities, so the two ends of a loop remain distinct incidences with the
same multiplicity. We use no connectedness assumption.

For a component consisting of one edge with both ends truncated we keep one dart, selected
by the edge quotient, to index the square-zero loop. Edge representatives also determine the
signs of the successor quiver bisection.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061v3](https://arxiv.org/abs/1612.00061v3),
  §§2.1–2.4.
-/

public section

namespace TauCeti

/-- A rotation of the darts, an edge pairing and positive multiplicities on
rotation orbits. The dart type `D` is arbitrary and the orbits may be infinite.
Positive periods and the relation ideal use the separate hypothesis `[Finite D]`. -/
structure BrauerGraph (D : Type*) where
  /-- The rotation and edge pairing. -/
  map : CombinatorialMap D
  /-- Multiplicity at each rotation orbit. -/
  mult : map.Vertex → ℕ
  /-- Multiplicities are strictly positive. -/
  mult_pos : ∀ v, 0 < mult v

namespace BrauerGraph

variable {D : Type*} (G : BrauerGraph D)

/-- The vertex of a half-edge is truncated if it has valency and multiplicity one. -/
def Truncated (d : D) : Prop :=
  G.map.vertexDegree d = 1 ∧ G.mult (G.map.vertexOf d) = 1

theorem truncated_iff (d : D) :
    G.Truncated d ↔ G.map.σ d = d ∧ G.mult (G.map.vertexOf d) = 1 := by
  rw [Truncated, G.map.vertexDegree_def, Function.minimalPeriod_eq_one_iff_isFixedPt]
  rfl

@[simp]
theorem truncated_rotate (d : D) : G.Truncated (G.map.σ d) ↔ G.Truncated d := by
  rw [Truncated, G.map.vertexDegree_σ, G.map.vertexOf_σ, Truncated]

/-- A component consisting of a single edge with two truncated ends. -/
def Exceptional (d : D) : Prop := G.Truncated d ∧ G.Truncated (G.map.α d)

theorem exceptional_iff (d : D) :
    G.Exceptional d ↔ G.Truncated d ∧ G.Truncated (G.map.α d) := Iff.rfl

@[simp]
theorem exceptional_opposite (d : D) : G.Exceptional (G.map.α d) ↔ G.Exceptional d := by
  rw [Exceptional, G.map.α_α, and_comm, Exceptional]

/-- Darts indexing successor arrows, including one loop per exceptional component. -/
def Active (d : D) : Prop :=
  ¬ G.Truncated d ∨ G.Exceptional d ∧ (G.map.edgeOf d).out = d

/-- An active dart is truncated precisely on an exceptional edge. -/
theorem truncated_iff_of_active {d : D} (h : G.Active d) :
    G.Truncated d ↔ G.Exceptional d :=
  ⟨fun ht => (h.resolve_left (not_not.mpr ht)).1, fun he => he.1⟩

theorem truncated_iff_degree_mult (d : D) : G.Truncated d ↔
    G.map.vertexDegree d = 1 ∧ G.mult (G.map.vertexOf d) = 1 := Iff.rfl

theorem active_iff (d : D) : G.Active d ↔
    ¬ G.Truncated d ∨ G.Exceptional d ∧ (G.map.edgeOf d).out = d := Iff.rfl

theorem active_iff_of_not_exceptional {d : D} (h : ¬ G.Exceptional d) :
    G.Active d ↔ ¬ G.Truncated d := by
  simp [Active, h]

theorem active_iff_of_exceptional {d : D} (h : G.Exceptional d) :
    G.Active d ↔ (G.map.edgeOf d).out = d := by
  simp [Active, h, h.1]

/-- Exactly one of the two darts contributes the exceptional loop. -/
theorem active_opposite_iff_of_exceptional {d : D} (h : G.Exceptional d) :
    G.Active (G.map.α d) ↔ ¬ G.Active d := by
  rw [G.active_iff_of_exceptional ((G.exceptional_opposite d).2 h),
    G.active_iff_of_exceptional h, G.map.edgeOf_α]
  rcases (G.map.edgeOf_eq_edgeOf_iff.mp (G.map.edgeOf_out (G.map.edgeOf d)).symm) with e | e
  · simp [e, Ne.symm (G.map.α_free d)]
  · simp [e, G.map.α_free d]

@[simp]
theorem active_rotate (d : D) : G.Active (G.map.σ d) ↔ G.Active d := by
  by_cases h : G.Truncated d
  · rw [((G.truncated_iff d).mp h).1]
  · simp [Active, h]

/-- Rotation permutes the arrows, even on exceptional components. -/
def rotation : Equiv.Perm {d // G.Active d} :=
  G.map.σ.subtypeEquiv (G.active_rotate · |>.symm)

@[simp]
theorem rotation_apply (d : {d // G.Active d}) : (G.rotation d).val = G.map.σ d.val := (rfl)

end BrauerGraph

end TauCeti

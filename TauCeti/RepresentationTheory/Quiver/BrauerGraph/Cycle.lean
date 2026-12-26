/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.BrauerGraph.Quiver
public import TauCeti.Combinatorics.Quiver.Path.OfFn
public import TauCeti.Combinatorics.Quiver.Path.Power
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Successor cycles in the Brauer quiver

Iterate the rotation on active darts and append an arrow at every step. For a periodic dart,
a full turn uses its period, since returning to the same edge can happen earlier at a loop.
On an infinite rotation orbit the minimal period is zero, so both the cycle and its
multiplicity power are empty.

## References

* S. Schroll, *Brauer graph algebras*, [arXiv:1612.00061v3](https://arxiv.org/abs/1612.00061v3),
  §§2.3–2.4.
-/

public section

namespace TauCeti.BrauerGraph

open _root_.Quiver

variable {D : Type*} {G : BrauerGraph D} {d : D}

theorem active_iterate (h : G.Active d) (n : ℕ) : G.Active (G.map.σ^[n] d) := by
  exact (Function.iterate_iff G.active_rotate n d).2 h

/-- The first `n` successor arrows starting at a dart, traversed in rotation order. -/
def walk (h : G.Active d) (n : ℕ) : Path (G.node d) (G.node (G.map.σ^[n] d)) :=
  Path.ofFn (fun i : Fin (n + 1) => G.node (G.map.σ^[i.val] d))
    (fun i => ⟨G.map.σ^[i.val] d, active_iterate h i.val, rfl,
      congrArg G.node (Function.iterate_succ_apply' G.map.σ i.val d).symm⟩)

@[simp]
theorem walk_zero (h : G.Active d) : walk h 0 = .nil := by
  simp only [walk, Path.ofFn_zero]
  rfl

theorem walk_succ (h : G.Active d) (n : ℕ) :
    walk h (n + 1) = (walk h n).cons
      ⟨G.map.σ^[n] d, active_iterate h n, rfl,
        congrArg G.node (Function.iterate_succ_apply' G.map.σ n d).symm⟩ := by
  -- The prefix uses the same iterates since castSucc preserves the index value.
  unfold walk
  rw [Path.ofFn_succ]
  rfl

/-- A one-step walk is the path of the initial successor arrow. -/
theorem walk_one (h : G.Active d) :
    (⟨_, _, walk h 1⟩ : TauCeti.Quiver.TotalPath G.Node) = ⟨_, _, (arrow h).toPath⟩ := by
  have he : (⟨G.map.σ^[0] d, active_iterate h 0, rfl,
      congrArg G.node (Function.iterate_succ_apply' G.map.σ 0 d).symm⟩ :
      G.node d ⟶ G.node (G.map.σ d)) = arrow h := by
    apply Arrow.hom_ext
    -- At iterate zero the constructed arrow has dart d.
    exact (arrow_dart h).symm
  have hs := walk_succ h 0
  rw [walk_zero] at hs
  -- A singleton path is the empty path followed by its only arrow.
  exact congrArg (fun p : Path (G.node d) (G.node (G.map.σ d)) =>
    (⟨_, _, p⟩ : TauCeti.Quiver.TotalPath G.Node))
    (hs.trans (congrArg (fun a : G.node d ⟶ G.node (G.map.σ d) => a.toPath) he))

@[simp]
theorem length_walk (h : G.Active d) (n : ℕ) : (walk h n).length = n := by
  induction n with
  | zero => rw [walk_zero, Path.length_nil]
  | succ n ih => rw [walk_succ, Path.length_cons, ih]

/-- A full turn about the incident graph vertex for a periodic dart, or the empty path
on an infinite rotation orbit. -/
noncomputable def cycle (h : G.Active d) : Path (G.node d) (G.node d) :=
  Path.cast rfl (congrArg G.node (Function.isPeriodicPt_minimalPeriod G.map.σ d))
    (walk h (Function.minimalPeriod G.map.σ d))

theorem cycle_def (h : G.Active d) :
    cycle h = Path.cast rfl (congrArg G.node (Function.isPeriodicPt_minimalPeriod G.map.σ d))
      (walk h (Function.minimalPeriod G.map.σ d)) := (rfl)

@[simp]
theorem length_cycle (h : G.Active d) : (cycle h).length = G.map.vertexDegree d := by
  simp [cycle, G.map.vertexDegree_def]

/-- The cycle repeated according to the multiplicity at its vertex. It remains empty
on an infinite rotation orbit. -/
noncomputable def poweredCycle (h : G.Active d) : Path (G.node d) (G.node d) :=
  (cycle h).loopPow (G.mult (G.map.vertexOf d))

theorem poweredCycle_def (h : G.Active d) :
    poweredCycle h = (cycle h).loopPow (G.mult (G.map.vertexOf d)) := (rfl)

@[simp]
theorem length_poweredCycle (h : G.Active d) :
    (poweredCycle h).length = G.mult (G.map.vertexOf d) * G.map.vertexDegree d := by
  simp [poweredCycle]

/-- On an exceptional edge the powered cycle is the one extra arrow. -/
theorem poweredCycle_exceptional (h : G.Active d) (he : G.Exceptional d) :
    (⟨_, _, poweredCycle h⟩ : TauCeti.Quiver.TotalPath G.Node) = ⟨_, _, (arrow h).toPath⟩ := by
  obtain ⟨hd, hm⟩ := (G.truncated_iff_degree_mult d).mp ((G.truncated_iff_of_active h).mpr he)
  rw [poweredCycle, hm, Path.loopPow_one, cycle, Quiver.TotalPath.mk_cast_target,
    ← G.map.vertexDegree_def, hd]
  exact walk_one h

variable [Finite D]

theorem length_cycle_pos (h : G.Active d) : 0 < (cycle h).length := by
  rw [length_cycle, G.map.vertexDegree_def]
  exact Equiv.Perm.minimalPeriod_pos G.map.σ d

theorem length_poweredCycle_pos (h : G.Active d) : 0 < (poweredCycle h).length := by
  rw [poweredCycle, Path.length_loopPow]
  exact Nat.mul_pos (G.mult_pos _) (length_cycle_pos h)

omit [Finite D] in
/-- Only the extra loop at a doubly truncated edge has powered length one. -/
theorem length_poweredCycle_eq_one_iff (h : G.Active d) :
    (poweredCycle h).length = 1 ↔ G.Exceptional d := by
  rw [length_poweredCycle, mul_eq_one, and_comm]
  rw [← G.truncated_iff_degree_mult, G.truncated_iff_of_active h]

/-- At either end of a type I relation, the powered cycle has length at least two. -/
theorem two_le_length_poweredCycle (h : G.Active d) (ho : G.Active (G.map.α d)) :
    2 ≤ (poweredCycle h).length := by
  have hn : (poweredCycle h).length ≠ 1 :=
    fun e =>
      (G.active_opposite_iff_of_exceptional ((length_poweredCycle_eq_one_iff h).mp e)).mp ho h
  have := length_poweredCycle_pos h
  omega

end TauCeti.BrauerGraph

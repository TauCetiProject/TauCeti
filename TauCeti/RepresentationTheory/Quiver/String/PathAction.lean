/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Action
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# Paths acting on a string

On a basis vector a path acts by following the corresponding walk, or by zero
if a step fails. Hence the action kills every monomial relation. Length-zero
paths require separate treatment since the string condition tests only nonempty
factors. Containment in the arrow ideal suffices for this step.

See Butler and Ringel, *Auslander–Reiten sequences with few middle terms
and applications to string algebras*, §3.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position HasUniqueSteps)

universe u v t

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {a b : Symmetrify Q}
variable {k : Type t} [CommSemiring k] {I : Ideal (pathAlgebra k Q)}
variable {w : Path a b} {i j : Q} {p : Path i j} {x y : Position w}

/-- Following a walk gives the basis vector at its last position. -/
theorem Walk.action_ofPath_single (k : Type t) [CommSemiring k] (h : Walk p x y)
    (hw : HasUniqueSteps w) :
    action k w (ofPath ⟨i, j, p⟩) (Finsupp.single x 1) = Finsupp.single y 1 := by
  induction h with
  | nil he => rw [← vertexIdempotent_eq_ofPath, action_vertexIdempotent_single, ite_eq_left he]
  | cons _ he ih =>
    rw [← ofArrow_mul_ofPath, map_mul, mul_apply_eq_comp, ih,
      action_ofArrow_single_of_step k hw he]

private theorem apply_action_eq_zero_of_walk (f : Module.End k (Position w →₀ k))
    (h : ∀ y, Walk p x y → f (Finsupp.single y 1) = 0) :
    f (action k w (ofPath ⟨i, j, p⟩) (Finsupp.single x 1)) = 0 := by
  induction p generalizing f with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, action_vertexIdempotent_single]
    split
    · exact h x (.nil ‹_›)
    · exact map_zero _
  | cons p e ih =>
    rw [← ofArrow_mul_ofPath, map_mul, mul_apply_eq_comp]
    refine ih (f.comp (action k w (ofArrow e))) fun y hy => ?_
    rw [LinearMap.comp_apply, action_ofArrow_single, map_sum]
    exact Finset.sum_eq_zero fun z hz => h z (hy.cons (mem_destinations.mp hz))

/-- Every nonzero image is witnessed by a walk starting at the given position. -/
theorem exists_walk_of_action_ne_zero
    (h : action k w (ofPath ⟨i, j, p⟩) (Finsupp.single x 1) ≠ 0) :
    ∃ y, Walk p x y := by
  by_contra hn
  exact h (apply_action_eq_zero_of_walk (p := p) (x := x) (k := k) LinearMap.id
    fun y hy => (hn ⟨y, hy⟩).elim)

/-- A nonempty path lying in `I` acts as zero on the string `w`. -/
theorem action_ofPath_eq_zero (hw : IsString I w) (hn : p.length ≠ 0)
    (hp : (ofPath ⟨i, j, p⟩ : pathAlgebra k Q) ∈ I) :
    action k w (ofPath ⟨i, j, p⟩) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  by_contra h
  obtain ⟨_, g⟩ := exists_walk_of_action_ne_zero h
  exact g.notMem hw hn hp

/-- The path algebra action annihilates a monomial ideal contained in the arrow ideal. -/
theorem action_eq_zero_of_mem (hw : IsString I w) (hm : IsMonomialIdeal I)
    (hle : I ≤ arrowIdeal k Q) (r : pathAlgebra k Q) (hr : r ∈ I) :
    action k w r = 0 := by
  nontriviality k
  rw [← (pathAlgebraBasis k Q).linearCombination_repr r, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun ⟨i, j, p⟩ hp => ?_
  have h := hm.mem_iff.mp hr ⟨i, j, p⟩ (Finsupp.mem_support_iff.mp hp)
  rw [map_smul, coe_pathAlgebraBasis]
  cases p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath] at h
    exact (vertexIdempotent_notMem_arrowIdeal i (hle h)).elim
  | cons => rw [action_ofPath_eq_zero hw (by simp) h, smul_zero]

end TauCeti.PathAlgebra.Position

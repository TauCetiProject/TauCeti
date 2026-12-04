/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.AffineSubspace
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Topology of affine subspaces

Proper affine subspaces over topological rings in which zero is a limit of units have empty
interior and dense complement (`AffineSubspace.interior_eq_empty_of_ne_top`,
`AffineSubspace.dense_compl_of_ne_top`).
-/

public section

open Set Filter Topology

namespace AffineSubspace

variable {R V P : Type*} [Ring R] [TopologicalSpace R]
  [NeBot (𝓝[{ x : R | IsUnit x }] 0)]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul R V]
  [AddTorsor V P] [TopologicalSpace P] [ContinuousVAdd V P]

/-- A proper affine subspace over a topological ring in which zero is a limit of units has empty
interior. -/
theorem interior_eq_empty_of_ne_top (S : AffineSubspace R P) (hS : S ≠ ⊤) :
    interior (S : Set P) = ∅ := by
  rcases S.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hf : Continuous fun v : V => v +ᵥ p := continuous_id.vadd continuous_const
    have hpre : (fun v : V => v +ᵥ p) ⁻¹' (S : Set P) = (S.direction : Set V) := by
      ext v
      exact AffineSubspace.vadd_mem_iff_mem_direction v hp
    have hxpre : x -ᵥ p ∈ interior (S.direction : Set V) := by
      rw [← hpre]
      refine preimage_interior_subset_interior_preimage hf ?_
      simpa only [mem_preimage, vsub_vadd] using hx
    have hdir : S.direction = ⊤ := S.direction.eq_top_of_nonempty_interior' ⟨x -ᵥ p, hxpre⟩
    exact hS ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, hp⟩).mp hdir)

/-- The complement of a proper affine subspace over a topological ring in which zero is a limit of
units is dense. -/
theorem dense_compl_of_ne_top (S : AffineSubspace R P) (hS : S ≠ ⊤) :
    Dense (S : Set P)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (S.interior_eq_empty_of_ne_top hS)

end AffineSubspace

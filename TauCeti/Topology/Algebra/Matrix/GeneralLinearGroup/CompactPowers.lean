/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Units

/-!
# Compact containment in the general linear group

Uniform bounds on the entries of a set of real invertible matrices and
their inverses put the set inside a compact subset of the unit group.
For integer powers, bounds on the powers also bound their inverses.
-/

public section

open Set Topology

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set of invertible real matrices with bounded entries and bounded inverse
entries is contained in a compact subset of the general linear group. -/
theorem exists_isCompact_superset_of_bounded_entries {S : Set (GeneralLinearGroup ι ℝ)}
    (h : ∀ i j, ∃ C : ℝ, ∀ x ∈ S, ‖x.val i j‖ ≤ C ∧ ‖(x⁻¹).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ S ⊆ K := by
  choose C hc using h
  let K := {A : Matrix ι ι ℝ | ∀ i j, A i j ∈ Icc (-(C i j)) (C i j)}
  have hk : IsCompact K := isCompact_pi_infinite fun i ↦
    isCompact_pi_infinite fun j ↦ isCompact_Icc
  have he := Units.isClosedEmbedding_embedProduct (α := Matrix ι ι ℝ)
  refine ⟨_, he.isCompact_preimage (hk.prod (hk.image MulOpposite.continuous_op)), ?_⟩
  intro x hx
  have h₁ : x.val ∈ K := fun i j ↦ abs_le.mp (hc i j x hx).1
  have h₂ : (x⁻¹).val ∈ K := fun i j ↦ abs_le.mp (hc i j x hx).2
  exact ⟨h₁, mem_image_of_mem MulOpposite.op h₂⟩

/-- An entrywise bound on integer powers gives compact containment in the unit group. -/
theorem exists_isCompact_forall_zpow_mem_of_bounded_entries {x : GeneralLinearGroup ι ℝ}
    (h : ∀ i j, ∃ C : ℝ, ∀ n : ℤ, ‖(x ^ n).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K := by
  simp_rw [← range_subset_iff]
  apply exists_isCompact_superset_of_bounded_entries
  intro i j
  obtain ⟨C, hc⟩ := h i j
  refine ⟨C, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨hc n, by simpa only [_root_.zpow_neg] using hc (-n)⟩

end Matrix.GeneralLinearGroup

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
# Compact containment of integer powers

Uniform bounds on the entries of all integer powers of an invertible real
matrix yield one compact subset of the general linear group containing them.
-/

public section

open Set Topology

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entrywise bound on integer powers gives compact containment in
the unit group, since it also bounds the inverse matrices. -/
theorem exists_compact_of_bounded_entries {x : GeneralLinearGroup ι ℝ}
    (h : ∀ i j, ∃ C : ℝ, ∀ n : ℤ, ‖(x ^ n).val i j‖ ≤ C) :
    ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧ ∀ n : ℤ, x ^ n ∈ K := by
  choose C hc using h
  let K := {A : Matrix ι ι ℝ | ∀ i j, A i j ∈ Icc (-(C i j)) (C i j)}
  have hk : IsCompact K := isCompact_pi_infinite fun i ↦
    isCompact_pi_infinite fun j ↦ isCompact_Icc
  have hm (n : ℤ) : (x ^ n).val ∈ K := fun i j ↦ abs_le.mp (hc i j n)
  have he := Units.isClosedEmbedding_embedProduct (α := Matrix ι ι ℝ)
  refine ⟨_, he.isCompact_preimage (hk.prod (hk.image MulOpposite.continuous_op)), fun n ↦ ?_⟩
  refine ⟨hm n, mem_image_of_mem MulOpposite.op ?_⟩
  -- The inverse coordinate of the unit embedding is the opposite of this matrix.
  change ((x ^ n)⁻¹).val ∈ K
  simpa only [_root_.zpow_neg] using hm (-n)

end Matrix.GeneralLinearGroup

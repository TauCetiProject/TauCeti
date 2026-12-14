/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-!
# Compact supports in finite products of real lines

`HasCompactSupport.exists_support_subset_pi_Ioc` places the support of a compactly supported
function on a finite product of real lines inside a cube with integer endpoints.
-/

public section

open Set Function

/-- The support of a compactly supported function on a finite product of real lines lies
in an integer cube `∏ i, (-A, A]`. The codomain only needs a zero. -/
theorem HasCompactSupport.exists_support_subset_pi_Ioc {ι Y : Type*} [Finite ι] [Zero Y]
    {v : (ι → ℝ) → Y} (hvc : HasCompactSupport v) :
    ∃ A : ℕ, support v ⊆ univ.pi fun _ : ι ↦ Ioc (-(A : ℝ)) A := by
  let := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨A, hA⟩ := exists_nat_gt r
  refine ⟨A, ?_⟩
  intro x hx
  have hxn : ‖x‖ ≤ r := by simpa using hr (subset_tsupport v hx)
  simp only [mem_univ_pi, mem_Ioc]
  intro i
  have hi : ‖x i‖ ≤ r := (norm_le_pi_norm x i).trans hxn
  rw [Real.norm_eq_abs] at hi
  constructor <;> linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]

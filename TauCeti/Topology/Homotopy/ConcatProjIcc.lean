/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Path

/-!
# Concatenations of paths, evaluated at projected parameters

Mathlib evaluates a concatenation of paths, or of homotopies of paths, at a parameter `t` by a case
distinction in which each case carries a proof that `2 * t`, or `2 * t - 1`, lies in the unit
interval (`Path.trans_apply`, `Path.Homotopy.trans_apply`, `Path.Homotopy.hcomp_apply`). Here the
same formulas are stated with the projection `Set.projIcc 0 1` of these parameters, so that the two
branches make sense for every `t`. In this form they can be rewritten, and compared near the
junction `t = 1 / 2`, without carrying membership proofs.

## Main results

* `Path.trans_apply_projIcc`: the concatenation of two paths.
* `Path.Homotopy.hcomp_apply_projIcc`: the homotopy obtained by concatenating the paths of two
  homotopies.
* `Path.Homotopy.trans_apply_projIcc`: one homotopy followed by another.
-/

public section

open Set unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- The concatenation of two paths, evaluated at the projections of the parameters `2 * t` and
`2 * t - 1`. -/
theorem trans_apply_projIcc (γ : Path x y) (γ' : Path y z) (t : I) :
    γ.trans γ' t = if (t : ℝ) ≤ 1 / 2 then γ (projIcc 0 1 zero_le_one (2 * t))
      else γ' (projIcc 0 1 zero_le_one (2 * t - 1)) := by
  rw [trans_apply]
  split_ifs <;> rw [projIcc_of_mem]

namespace Homotopy

/-- The concatenation of the paths of two homotopies, evaluated at the projections of the parameters
`2 * t` and `2 * t - 1`. -/
theorem hcomp_apply_projIcc {p₀ q₀ : Path x y} {p₁ q₁ : Path y z} (F : p₀.Homotopy q₀)
    (G : p₁.Homotopy q₁) (s t : I) :
    F.hcomp G (s, t) = if (t : ℝ) ≤ 1 / 2 then F (s, projIcc 0 1 zero_le_one (2 * t))
      else G (s, projIcc 0 1 zero_le_one (2 * t - 1)) := by
  rw [hcomp_apply]
  split_ifs with h
  · rw [projIcc_of_mem zero_le_one ((mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩), eval_apply,
      ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]
  · rw [projIcc_of_mem zero_le_one (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.property.2⟩),
      eval_apply, ContinuousMap.Homotopy.curry_apply, ContinuousMap.HomotopyWith.coe_toHomotopy]

/-- One homotopy of paths followed by another, evaluated at the projections of the parameters
`2 * s` and `2 * s - 1`. -/
theorem trans_apply_projIcc {p q r : Path x y} (F : p.Homotopy q) (G : q.Homotopy r) (s t : I) :
    F.trans G (s, t) = if (s : ℝ) ≤ 1 / 2 then F (projIcc 0 1 zero_le_one (2 * s), t)
      else G (projIcc 0 1 zero_le_one (2 * s - 1), t) := by
  rw [trans_apply]
  split_ifs <;> rw [projIcc_of_mem]

end Homotopy

end Path

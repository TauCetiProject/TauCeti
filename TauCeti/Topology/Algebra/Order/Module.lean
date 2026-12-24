/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Lattice
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ordered real topological modules

A real topological module with a lattice order that is compatible with addition and has closed
upper rays is an ordered module: multiplication by a nonnegative scalar is monotone. In
particular, this holds for every real normed lattice, since a solid norm makes the order closed.

## Main results

* `PosSMulMono.of_closedIciTopology`: multiplication by nonnegative real scalars is monotone.
-/

public section

open Filter Topology

/-- In a real topological module with a lattice order that is compatible with addition and has
closed upper rays, multiplication by a nonnegative scalar is monotone. -/
theorem PosSMulMono.of_closedIciTopology {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [ClosedIciTopology E] : PosSMulMono ℝ E := by
  -- In a lattice-ordered group, `0 ≤ y + y` implies `0 ≤ y`, because then `|y| = y`.
  have half {y : E} (hy : 0 ≤ y + y) : 0 ≤ y :=
    (abs_nonneg y).trans_eq (sup_eq_left.2 (neg_le_iff_add_nonneg.2 hy))
  refine .of_smul_nonneg fun a ha x hx ↦ ?_
  have hdyadic (k n : ℕ) : 0 ≤ ((n : ℝ) / 2 ^ k) • x := by
    induction k with
    | zero => simpa [Nat.cast_smul_eq_nsmul] using nsmul_nonneg hx n
    | succ k ih =>
      refine half (ih.trans_eq ?_)
      rw [← add_smul]
      congr 1
      field_simp
      ring
  -- The dyadic numbers `⌊a * 2 ^ k⌋₊ / 2 ^ k` tend to `a`.
  have hlim := (tendsto_nat_floor_mul_div_atTop ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  exact ge_of_tendsto' (hlim.smul_const x) fun k ↦ hdyadic k _

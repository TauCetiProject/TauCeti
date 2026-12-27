/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Unipotent units are joined to the identity

In a topological ring `R` with a continuous action of `ℝ`, a unit `u` with `x = u - 1` nilpotent is
joined to `1` by the path `t ↦ 1 + t x` of units (`Units.joined_one_of_isNilpotent_sub_one`). The
inverse along the path is a finite geometric sum in `-t x`, hence continuous, so neither
completeness nor openness of the units is needed. The statement applies to the elementary and
unitriangular matrices over any such ring.
-/

public section

open Finset

/-- A unipotent unit of a topological real algebra is joined to `1` by a path of units. -/
theorem Units.joined_one_of_isNilpotent_sub_one {R : Type*} [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra ℝ R] [ContinuousSMul ℝ R] {u : Rˣ}
    (hu : IsNilpotent ((u : R) - 1)) : Joined 1 u := by
  obtain ⟨k, hk⟩ := hu
  -- The path is `t ↦ 1 - y t` with `y t = t (1 - u)`, and `(y t) ^ k = 0`.
  let y (t : unitInterval) : R := (t : ℝ) • (1 - (u : R))
  have hy : Continuous y := continuous_subtypeVal.smul continuous_const
  have hyk (t : unitInterval) : y t ^ k = 0 := by
    rw [smul_pow, ← neg_sub, neg_pow, hk, mul_zero, smul_zero]
  let v (t : unitInterval) : Rˣ :=
    ⟨1 - y t, ∑ i ∈ range k, y t ^ i, by rw [mul_neg_geom_sum, hyk, sub_zero],
      by rw [geom_sum_mul_neg, hyk, sub_zero]⟩
  have hv : Continuous v := Units.continuous_iff.2
    ⟨by simp only [Function.comp_def, v]; fun_prop, by simp only [v, Units.inv_mk]; fun_prop⟩
  exact ⟨⟨⟨v, hv⟩, Units.ext (by simp [v, y]), Units.ext (by simp [v, y])⟩⟩

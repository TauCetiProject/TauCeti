/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Balls around `0` in nonnegative real coordinates

On the nonnegative reals the ball `B(0, δ)` is the interval `[0, δ)`
(`Real.Ici_inter_ball_zero_eq_Ico`), and for a finite type `ι` and `δ > 0`, on the nonnegative
orthant of `ι → ℝ` with the supremum metric, it is the box `[0, δ)^ι`
(`TauCeti.setOf_forall_nonneg_inter_ball_zero_eq_pi_univ_Ico`). These are the depth coordinates of
the half-ball and corner-ball models of `TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` and
`TauCeti.Geometry.Manifold.Corners.CornerBall`.
-/

public section

open Set Metric

namespace TauCeti

/-- On the nonnegative reals, the ball `B(0, δ)` is `[0, δ)`. -/
theorem _root_.Real.Ici_inter_ball_zero_eq_Ico (δ : ℝ) : Ici (0 : ℝ) ∩ ball 0 δ = Ico 0 δ := by
  ext t
  simp only [mem_inter_iff, mem_Ici, mem_ball_zero_iff, Real.norm_eq_abs, mem_Ico]
  exact ⟨fun h ↦ ⟨h.1, (abs_of_nonneg h.1).symm.trans_lt h.2⟩,
    fun h ↦ ⟨h.1, (abs_of_nonneg h.1).trans_lt h.2⟩⟩

/-- For a finite type `ι` and `δ > 0`, on the nonnegative orthant, the ball `B(0, δ)` of `ι → ℝ`
is `[0, δ)^ι`. -/
theorem setOf_forall_nonneg_inter_ball_zero_eq_pi_univ_Ico {ι : Type*} [Fintype ι] {δ : ℝ}
    (hδ : 0 < δ) :
    {a : ι → ℝ | ∀ i, 0 ≤ a i} ∩ ball 0 δ = Set.univ.pi fun _ ↦ Ico 0 δ := by
  rw [ball_pi _ hδ, ← Real.Ici_inter_ball_zero_eq_Ico]
  ext a
  simp [forall_and]

end TauCeti

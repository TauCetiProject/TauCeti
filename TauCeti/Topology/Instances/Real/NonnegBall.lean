/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real

/-!
# Balls around `0` in nonnegative real coordinates

On the nonnegative reals the ball `B(0, δ)` is the interval `[0, δ)`
(`Real.Ici_inter_ball_zero_eq_Ico`), and for a finite type `ι` and `δ > 0`, on the nonnegative
orthant of `ι → ℝ` with the supremum metric, it is the box `[0, δ)^ι`
(`TauCeti.setOf_forall_nonneg_inter_ball_zero_eq_pi_univ_Ico`). In a product `ℝ × F` or
`(ι → ℝ) × F` with a pseudometric space `F` with a point `0`, the closed half-space and the closed
orthant meet the ball in the half-ball `[0, δ) × B(0, δ)` and the corner ball
`[0, δ)^ι × B(0, δ)`. For any topological space `F` they lie in the closure of the strictly
positive half-space and the strictly positive orthant, which are open when `ι` is finite.
These are the models of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` and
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

/-- The closed half-space `{s | 0 ≤ s.1}` of `ℝ × F` meets the ball `B(0, δ)` in the half-ball
`[0, δ) × B(0, δ)`. -/
theorem setOf_nonneg_fst_inter_ball_zero_eq_Ico_prod_ball {F : Type*} [PseudoMetricSpace F]
    [Zero F] (δ : ℝ) :
    {s : ℝ × F | 0 ≤ s.1} ∩ ball 0 δ = Ico 0 δ ×ˢ ball 0 δ := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same, ← Real.Ici_inter_ball_zero_eq_Ico]
  ext s
  simp only [mem_inter_iff, mem_prod, mem_Ici]
  tauto

/-- The closed half-space `{s | 0 ≤ s.1}` of `ℝ × F` lies in the closure of the open one. -/
theorem setOf_nonneg_fst_subset_closure {F : Type*} [TopologicalSpace F] :
    {s : ℝ × F | 0 ≤ s.1} ⊆ closure {s | 0 < s.1} := by
  have h : {s : ℝ × F | 0 < s.1} = Ioi 0 ×ˢ univ := by
    ext s
    simp
  rw [h, closure_prod_eq, closure_Ioi, closure_univ]
  exact fun s hs ↦ ⟨hs, mem_univ _⟩

/-- For a finite type `ι`, the closed orthant `{s | ∀ i, 0 ≤ s.1 i}` of `(ι → ℝ) × F` meets the
ball `B(0, δ)` in the corner ball `[0, δ)^ι × B(0, δ)`. -/
theorem setOf_forall_nonneg_fst_inter_ball_zero_eq_pi_prod_ball {ι F : Type*} [Fintype ι]
    [PseudoMetricSpace F] [Zero F] (δ : ℝ) :
    {s : (ι → ℝ) × F | ∀ i, 0 ≤ s.1 i} ∩ ball 0 δ = (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [ball_eq_empty.2 hδ]
  rw [← Prod.mk_zero_zero, ← ball_prod_same,
    ← setOf_forall_nonneg_inter_ball_zero_eq_pi_univ_Ico hδ]
  ext s
  simp only [mem_inter_iff, mem_prod]
  tauto

/-- The closed orthant `{s | ∀ i, 0 ≤ s.1 i}` of `(ι → ℝ) × F` lies in the closure of the strictly
positive orthant. -/
theorem setOf_forall_nonneg_fst_subset_closure {ι F : Type*} [TopologicalSpace F] :
    {s : (ι → ℝ) × F | ∀ i, 0 ≤ s.1 i} ⊆ closure {s | ∀ i, 0 < s.1 i} := by
  have h : {s : (ι → ℝ) × F | ∀ i, 0 < s.1 i} = (Set.univ.pi fun _ ↦ Ioi 0) ×ˢ univ := by
    ext s
    simp
  rw [h, closure_prod_eq, closure_pi_set, closure_univ]
  exact fun s hs ↦ ⟨fun i _ ↦ by simpa using hs i, mem_univ _⟩

end TauCeti

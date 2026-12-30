/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
import Mathlib.Order.SuccPred.Relation

/-!
# Asymptotic dimension of the natural squares

The squares in the real line form an unbounded space of asymptotic dimension zero
(G. Bell, *Asymptotic dimension*, Office Hour 11 in Clay and Margalit (eds.),
*Office Hours with a Geometric Group Theorist*, Exercise 12).

At scale `r`, the component of zero ends at `N²` for `N = ⌊(r + 1) / 2⌋`, and all other
components are singletons. Thus even for dimension zero the diameter bound can grow
quadratically with the scale.
-/

public section

open Set Relation Filter
open scoped NNReal

namespace Metric

local notation "S" => range (fun n : ℕ ↦ (n : ℝ) ^ 2)

variable {r : ℝ≥0}

-- A step to a larger square must span at least the last gap before it.
private theorem sq_pair_le_of_dist_le {m n : ℕ} (hmn : m < n)
    (h : dist ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) ≤ r) :
    (m : ℝ) ^ 2 ≤ (⌊((r : ℝ) + 1) / 2⌋₊ : ℝ) ^ 2 ∧
      (n : ℝ) ^ 2 ≤ (⌊((r : ℝ) + 1) / 2⌋₊ : ℝ) ^ 2 := by
  have hsucc : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) (le_sub_iff_add_le.mpr hsucc) 2
  rw [dist_comm, Real.dist_eq] at h
  have hn : n ≤ ⌊((r : ℝ) + 1) / 2⌋₊ :=
    Nat.le_floor (by linarith [le_abs_self ((n : ℝ) ^ 2 - (m : ℝ) ^ 2)])
  exact ⟨pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hmn.le.trans hn)) 2,
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hn) 2⟩

/-- Two natural squares are joined by a chain of squares with steps at most `r` exactly
when they coincide or both lie at or below the last square reachable from zero. -/
theorem reflTransGen_dist_le_range_natCast_sq_iff {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ dist a b ≤ r) x y ↔
      x = y ∨ x ≤ (⌊((r : ℝ) + 1) / 2⌋₊ : ℝ) ^ 2 ∧ y ≤ (⌊((r : ℝ) + 1) / 2⌋₊ : ℝ) ^ 2 := by
  set N := ⌊((r : ℝ) + 1) / 2⌋₊
  constructor
  · intro h
    clear hx hy
    induction h using ReflTransGen.trans_induction_on with
    | refl => exact Or.inl rfl
    | single h =>
      obtain ⟨⟨m, rfl⟩, ⟨n, rfl⟩, h⟩ := h
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exact Or.inr (sq_pair_le_of_dist_le hmn h)
      · exact Or.inl rfl
      · rw [dist_comm] at h
        exact Or.inr (sq_pair_le_of_dist_le hnm h).symm
    | trans _ _ hab hbc => grind
  · rintro (rfl | ⟨hx', hy'⟩)
    · exact .refl
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    have step (i : ℕ) (hi : i < N) : dist ((i : ℝ) ^ 2) ((↑(i + 1) : ℝ) ^ 2) ≤ r := by
      have hi' : (i : ℝ) + 1 ≤ ((r : ℝ) + 1) / 2 := by
        simpa using (Nat.cast_le.mpr hi : (↑(i + 1) : ℝ) ≤ N).trans (Nat.floor_le (by positivity))
      rw [Real.dist_eq, Nat.cast_add, Nat.cast_one, abs_le]
      constructor <;> linarith [r.coe_nonneg, Nat.cast_nonneg (α := ℝ) i]
    have le_N {k : ℕ} (h : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2) : k ≤ N :=
      (Nat.cast_le (α := ℝ)).mp ((sq_le_sq₀ (by positivity) (by positivity)).mp h)
    refine ReflTransGen.lift (r := fun i j : ℕ ↦ dist ((i : ℝ) ^ 2) ((j : ℝ) ^ 2) ≤ r)
      (fun i ↦ (i : ℝ) ^ 2) (fun i j h ↦ ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩) m n ?_
    exact reflTransGen_of_succ _ (fun i hi ↦ step i (hi.2.trans_le (le_N hy')))
      (fun i hi ↦ (dist_comm _ _).trans_le (step i (hi.2.trans_le (le_N hx'))))

/-- The set of natural squares in the real line is unbounded. -/
theorem not_isBounded_range_natCast_sq : ¬ Bornology.IsBounded S := by
  intro h
  exact not_bddAbove_of_tendsto_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop) h.bddAbove

/-- The subspace of natural squares in the real line has asymptotic dimension zero. -/
theorem asdim_range_natCast_sq : asdim S = 0 := by
  rw [asdim_eq_zero_iff, asdimLE_zero_iff]
  intro r
  rw [← isometry_subtypeVal.hasDimZeroAtScale_image_iff, image_univ, Subtype.range_coe]
  refine hasDimZeroAtScale_iff_reflTransGen.2
    ⟨⟨(⌊((r : ℝ) + 1) / 2⌋₊ : ℝ) ^ 2, by positivity⟩, ?_⟩
  intro x hx y hy h
  rcases (reflTransGen_dist_le_range_natCast_sq_iff hx hy).1 h with rfl | ⟨hx', hy'⟩
  · rw [dist_self]
    exact NNReal.coe_nonneg _
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  have hb := Real.dist_le_of_mem_Icc ⟨sq_nonneg (m : ℝ), hx'⟩ ⟨sq_nonneg (n : ℝ), hy'⟩
  rwa [sub_zero] at hb

end Metric

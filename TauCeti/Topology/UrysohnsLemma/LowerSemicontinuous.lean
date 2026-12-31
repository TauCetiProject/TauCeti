/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn's construction with closed separators for a second topology

Let `X` carry a topology and a second topology `t₀`. Suppose that every pair `C ⊆ U`, with `C`
closed and `U` open, which is separated by a `t₀`-closed set `K` (that is, `C ⊆ K ⊆ U`), can be
split by an open set `V` such that both `(C, V)` and `(closure V, U)` are again separated by
`t₀`-closed sets. Mathlib's construction for Urysohn's lemma (`Urysohns.CU`) then gives, for every
such pair, a continuous function with values in `[0, 1]`, equal to `0` on `C` and to `1` off `U`,
which is moreover lower semicontinuous for `t₀`. For the density topology and the topology of a
metric this is the step behind Zahorski's lemma on approximately continuous functions.

## Main results

* `TauCeti.exists_continuous_zero_one_lowerSemicontinuous`

## Proof

The function is the limit of Mathlib's construction. If `x` lies outside the open set of the left
half of a pair, it lies outside a `t₀`-closed set containing the open set of the left half of
that left half, so the function of the latter equals `1` near `x`. Comparing the midpoint formula
at `x` and at `t₀`-nearby points shows by induction that the function drops by at most
`(3 / 4) ^ m` near `x` for every `m`, as in Mathlib's proof of `Urysohns.CU.continuous_lim`.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X : Type*} {t₀ : TopologicalSpace X} [TopologicalSpace X]

/-- A function of Urysohn's construction in which every pair is separated by a set closed for a
second topology `t₀` drops, for `t₀`, by at most `(3 / 4) ^ m` near each point. -/
private theorem lim_sub_pow_le
    (c : Urysohns.CU fun C U : Set X => ∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ U) (m : ℕ) (x : X) :
    ∀ᶠ y in @nhds X t₀ x, c.lim x - (3 / 4 : ℝ) ^ m ≤ c.lim y := by
  have key : ∀ (d : Urysohns.CU fun C U : Set X => ∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ U)
      (z : X), d.lim z = (d.left.lim z + d.right.lim z) / 2 := fun d z => by
    rw [d.lim_eq_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  induction m generalizing c with
  | zero =>
    filter_upwards with y
    linarith [c.lim_le_one x, c.lim_nonneg y, pow_zero (3 / 4 : ℝ)]
  | succ m ih =>
    have hp : (3 / 4 : ℝ) ^ (m + 1) = 3 / 4 * (3 / 4) ^ m := by ring
    have h0 : (0 : ℝ) ≤ (3 / 4) ^ m := by positivity
    by_cases hx : x ∈ c.left.U
    · have hr : c.right.lim x = 0 := c.right.lim_of_mem_C x (c.left_U_subset_right_C hx)
      filter_upwards [ih c.left] with y hy
      linarith [key c x, key c y, c.right.lim_nonneg y]
    · -- `c.left.right` separates `c.left.left.U` from `c.left.U` by a `t₀`-closed set `K ∌ x`,
      -- so `c.left.left.lim = 1` near `x`
      obtain ⟨K, hK, hCK, hKU⟩ := c.left.right.P_C_U
      have hKU' : K ⊆ c.left.U := by simpa only [Urysohns.CU.right_U] using hKU
      have hxK : x ∉ K := fun h => hx (hKU' h)
      have hKn : Kᶜ ∈ @nhds X t₀ x :=
        @IsOpen.mem_nhds X t₀ _ _ (@IsClosed.isOpen_compl X t₀ _ hK) hxK
      have hll : ∀ z ∉ K, c.left.left.lim z = 1 := fun z hz =>
        c.left.left.lim_of_notMem_U z fun h => hz (hCK (c.left.left_U_subset_right_C h))
      filter_upwards [ih c.left.right, ih c.right, hKn] with y h1 h2 hy
      linarith [key c x, key c y, key c.left x, key c.left y, hll x hxK, hll y hy]

/-- **Urysohn's construction with closed separators.** Suppose that every pair `C ⊆ U`, with `C`
closed and `U` open, which is separated by a `t₀`-closed set can be split by an open `V` such
that both `(C, V)` and `(closure V, U)` are separated by `t₀`-closed sets. Then for every such
pair `C ⊆ U` there is a continuous function with values in `[0, 1]`, equal to `0` on `C` and to `1`
off `U`,
which is lower semicontinuous for `t₀`. -/
theorem exists_continuous_zero_one_lowerSemicontinuous
    (hP : ∀ {C U : Set X}, IsClosed C → (∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ U) → IsOpen U →
      C ⊆ U → ∃ V, IsOpen V ∧ C ⊆ V ∧ closure V ⊆ U ∧ (∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ V) ∧
        ∃ K, IsClosed[t₀] K ∧ closure V ⊆ K ∧ K ⊆ U)
    {C U : Set X} (hCU : ∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ U) (hC : IsClosed C) (hU : IsOpen U) :
    ∃ g : X → ℝ, Continuous g ∧ @LowerSemicontinuous X ℝ t₀ _ g ∧
      (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ C, g x = 0) ∧ ∀ x ∉ U, g x = 1 := by
  let c : Urysohns.CU fun C U : Set X => ∃ K, IsClosed[t₀] K ∧ C ⊆ K ∧ K ⊆ U :=
    ⟨C, U, hCU, hC, hU, hCU.elim fun _ hK => hK.2.1.trans hK.2.2, hP⟩
  refine ⟨c.lim, c.continuous_lim, fun x t ht => ?_, c.lim_mem_Icc, c.lim_of_mem_C,
    c.lim_of_notMem_U⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ht) (by norm_num : (3 / 4 : ℝ) < 1)
  filter_upwards [lim_sub_pow_le c m x] with y hy
  linarith

end TauCeti

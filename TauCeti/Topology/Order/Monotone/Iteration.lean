/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import TauCeti.Order.Iterate
public import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Monotone iteration

Let `X` be a partially ordered topological space whose upper and lower rays `[x, ∞)` and
`(-∞, x]` are closed, for instance a metric space with a closed order (`OrderClosedTopology`). Let
`a ≤ b` in `X` and let `T : X → X` be continuous and monotone on the order interval `[a, b]`, with
`a ≤ T a` and `T b ≤ b`, mapping `[a, b]` into a compact set. Then:

* `T` maps `[a, b]` into itself, since `a ≤ T a ≤ T x ≤ T b ≤ b` for `x ∈ [a, b]`; this is
  `MonotoneOn.mapsTo_Icc` followed by `Set.Icc_subset_Icc`;
* the iterates `Tᵏ a` increase (`MonotoneOn.monotone_iterate_of_le_map`) to the least fixed point
  of `T` in `[a, b]`;
* the iterates `Tᵏ b` decrease (`MonotoneOn.antitone_iterate_of_map_le`) to the greatest fixed
  point of `T` in `[a, b]`.

This is the method of monotone iteration. In the method of sub- and supersolutions for a
semilinear elliptic equation `Δ⁺u = F(x, u)` on a closed manifold, `X` is the space of continuous
functions with the pointwise order, `a` is a subsolution, `b` a supersolution, and `T` is
`u ↦ (Δ⁺ + K)⁻¹(F(·, u) + K u)` for a constant `K` large enough that `T` is monotone on `[a, b]`;
`T` is compact by elliptic estimates, and its fixed points are the solutions between `a` and `b`.

No normality of the order, and no completeness, is used: the iterates converge because a monotone
sequence in a compact set has only one cluster point (`Monotone.exists_tendsto_of_isCompact`), and
the limit is a fixed point because it is squeezed between itself and its image.

## Main statements

* `MonotoneOn.exists_isLeast_fixedPoints_tendsto_iterate`: `T` has a least fixed point in `[a, b]`,
  and the iterates `Tᵏ a` tend to it.
* `MonotoneOn.exists_isGreatest_fixedPoints_tendsto_iterate`: `T` has a greatest fixed point in
  `[a, b]`, and the iterates `Tᵏ b` tend to it.

## References

* D. H. Sattinger, *Monotone methods in nonlinear elliptic and parabolic boundary value problems*,
  Indiana Univ. Math. J. 21 (1972), 979–1000.
* H. Amann, *Fixed point equations and nonlinear eigenvalue problems in ordered Banach spaces*,
  SIAM Rev. 18 (1976), 620–709.
-/

public section

open Filter Function Set Topology

namespace MonotoneOn

variable {X : Type*} [TopologicalSpace X] [PartialOrder X] [ClosedIicTopology X]
  [ClosedIciTopology X] {T : X → X} {a b : X} {K : Set X}

/-- **Monotone iteration from below.** Let `T` be monotone and continuous on `[a, b]`, with
`a ≤ T a` and `T b ≤ b`, and map `[a, b]` into a compact set. Then `T` has a least fixed point in
`[a, b]`, and the iterates `Tᵏ a` converge to it. -/
theorem exists_isLeast_fixedPoints_tendsto_iterate (hmono : MonotoneOn T (Icc a b))
    (hab : a ≤ b) (hT : ContinuousOn T (Icc a b)) (ha : a ≤ T a) (hb : T b ≤ b)
    (hK : IsCompact K) (hTK : MapsTo T (Icc a b) K) :
    ∃ lo, IsLeast (Icc a b ∩ fixedPoints T) lo ∧ Tendsto (fun k ↦ T^[k] a) atTop (𝓝 lo) := by
  have hmaps : MapsTo T (Icc a b) (Icc a b) := hmono.mapsTo_Icc.mono_right (Icc_subset_Icc ha hb)
  have hmem (k : ℕ) : T^[k] a ∈ Icc a b := hmaps.iterate k (left_mem_Icc.2 hab)
  have hu := hmono.monotone_iterate_of_le_map hmaps (left_mem_Icc.2 hab) ha
  -- From the first step on, the iterates lie in the compact set `K`, so they converge.
  have hevK : ∀ᶠ k in atTop, T^[k] a ∈ K := (eventually_ge_atTop 1).mono fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [iterate_succ_apply']
    exact hTK (hmem j)
  obtain ⟨lo, -, -, hlim⟩ := hu.exists_tendsto_of_isCompact hK hevK
  have hlo : lo ∈ Icc a b := by
    rw [← Ici_inter_Iic]
    exact (isClosed_Ici.inter isClosed_Iic).mem_of_tendsto hlim (.of_forall hmem)
  have hle : ∀ k, T^[k] a ≤ lo := hlim.mapClusterPt.ge_of_monotone_atTop hu
  -- Every iterate lies below every fixed point `z ∈ [a, b]`, the limit `lo` included.
  have hbelow {z : X} (hz : z ∈ Icc a b ∩ fixedPoints T) (k : ℕ) : T^[k] a ≤ z := by
    induction k with
    | zero => exact hz.1.1
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (hmono (hmem k) hz.1 ih).trans_eq hz.2.eq
  -- `lo` is fixed: the iterates `Tᵏ⁺¹ a = T (Tᵏ a)` tend both to `lo` and to `T lo`, and lie
  -- below `T lo` and below `lo`.
  have hshift : Tendsto (fun k ↦ T^[k + 1] a) atTop (𝓝 lo) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  have hTlim : Tendsto (fun k ↦ T^[k + 1] a) atTop (𝓝 (T lo)) := by
    simp_rw [iterate_succ_apply']
    exact (hT lo hlo).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hmem⟩)
  have hfix : IsFixedPt T lo := by
    refine le_antisymm (le_of_tendsto' hTlim fun k ↦ hle (k + 1))
      (le_of_tendsto' hshift fun k ↦ ?_)
    rw [iterate_succ_apply']
    exact hmono (hmem k) hlo (hle k)
  exact ⟨lo, ⟨⟨hlo, hfix⟩, fun z hz ↦ le_of_tendsto' hlim (hbelow hz)⟩, hlim⟩

/-- **Monotone iteration from above.** Let `T` be monotone and continuous on `[a, b]`, with
`a ≤ T a` and `T b ≤ b`, and map `[a, b]` into a compact set. Then `T` has a greatest fixed point
in `[a, b]`, and the iterates `Tᵏ b` converge to it. -/
theorem exists_isGreatest_fixedPoints_tendsto_iterate (hmono : MonotoneOn T (Icc a b))
    (hab : a ≤ b) (hT : ContinuousOn T (Icc a b)) (ha : a ≤ T a) (hb : T b ≤ b)
    (hK : IsCompact K) (hTK : MapsTo T (Icc a b) K) :
    ∃ hi, IsGreatest (Icc a b ∩ fixedPoints T) hi ∧ Tendsto (fun k ↦ T^[k] b) atTop (𝓝 hi) := by
  -- In `Xᵒᵈ` the interval `[a, b]` is `[toDual b, toDual a]` (`Set.Icc_toDual`), and the
  -- iteration from below starts at `b`.
  obtain ⟨hi, hhi, hlim⟩ := exists_isLeast_fixedPoints_tendsto_iterate (X := Xᵒᵈ)
    (T := OrderDual.toDual ∘ T ∘ OrderDual.ofDual) (a := OrderDual.toDual b)
    (b := OrderDual.toDual a) (K := OrderDual.ofDual ⁻¹' K)
    (by rw [Icc_toDual]; exact hmono.dual) hab (by rw [Icc_toDual]; exact hT) hb ha hK
    (by rw [Icc_toDual]; exact hTK)
  rw [Icc_toDual] at hhi
  exact ⟨OrderDual.ofDual hi, hhi, hlim⟩

end MonotoneOn

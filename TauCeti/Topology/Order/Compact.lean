/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boundary extrema on compact sets

A continuous function on a nonempty compact set attains an extremum on the frontier when
interior local extrema are excluded. On a connected noncompact space, transferring every
frontier upper bound to the whole compact set also gives a maximum on the frontier, assuming
continuity there.

A sequence of continuous functions on a compact set is uniformly bounded above as soon as each
point has a neighbourhood on which the functions are eventually bounded above
(`IsCompact.exists_forall_le_of_eventually_nhds`): finitely many such neighbourhoods cover the set,
and each of the finitely many earlier functions is bounded on the compact set. A finite family of
functions continuous on a compact set has a common upper bound
(`IsCompact.exists_forall_le_of_finite_continuousOn`). Likewise, if `f, g : α → ℝ` are continuous
on a compact set `S` with `f ≥ 0` on `S` and `g > 0` on `{x ∈ S | f x = 0}`, then `f + t * g ≥ 0`
on `S` for some `t > 0` (`IsCompact.exists_pos_add_mul_nonneg_of_continuousOn`).
-/

public section

open Filter Set Topology

/-- If every interior point of a compact set is forbidden from being a local maximum, then a
continuous function on the compact set has a maximum point on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMaxOn_of_forall_mem_interior_not_isLocalMax {X β : Type*}
    [TopologicalSpace X] [TopologicalSpace β] [LinearOrder β] [ClosedIciTopology β] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → β} (hcont : ContinuousOn f K)
    (hnot : ∀ ⦃x⦄, x ∈ interior K → ¬ IsLocalMax f x) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  obtain ⟨x, hxK, hxmax⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨x, ?_, hxmax⟩
  rw [frontier]
  refine ⟨subset_closure hxK, ?_⟩
  intro hxint
  exact hnot hxint (hxmax.isLocalMax (mem_interior_iff_mem_nhds.mp hxint))

/-- If every interior point of a compact set is forbidden from being a local minimum, then a
continuous function on the compact set has a minimum point on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMinOn_of_forall_mem_interior_not_isLocalMin {X β : Type*}
    [TopologicalSpace X] [TopologicalSpace β] [LinearOrder β] [ClosedIicTopology β] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {f : X → β} (hcont : ContinuousOn f K)
    (hnot : ∀ ⦃x⦄, x ∈ interior K → ¬ IsLocalMin f x) :
    ∃ x ∈ frontier K, IsMinOn f K x := by
  obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨x, ?_, hxmin⟩
  rw [frontier]
  refine ⟨subset_closure hxK, ?_⟩
  intro hxint
  exact hnot hxint (hxmin.isLocalMin (mem_interior_iff_mem_nhds.mp hxint))

/-- If a function is continuous on the frontier of a nonempty compact set and every frontier
upper bound also bounds the whole set, then the function attains a maximum on the frontier. -/
theorem IsCompact.exists_mem_frontier_isMaxOn_of_le_frontier {X β : Type*} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] [NoncompactSpace X] [LinearOrder β] [TopologicalSpace β]
    [ClosedIciTopology β] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) {f : X → β}
    (hcont : ContinuousOn f (frontier K))
    (hbound : ∀ {m : β}, (∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) →
      ∀ ⦃x⦄, x ∈ K → f x ≤ m) :
    ∃ x ∈ frontier K, IsMaxOn f K x := by
  have hfrsub : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfrcompact : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfrsub
  have hfrne : (frontier K).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h => noncompact_univ X (h ▸ hK)⟩
  obtain ⟨z, hzfr, hzmax⟩ := hfrcompact.exists_isMaxOn hfrne hcont
  exact ⟨z, hzfr, fun y hyK => hbound (fun w hw => hzmax hw) hyK⟩

/-- **Local eventual bounds on a compact set give one bound.** If each `g n` is continuous on the
compact set `C`, and each point of `C` has a neighbourhood on which the `g n` are eventually
bounded above by a common bound, then a single bound holds for all `g n` on all of `C`. -/
theorem IsCompact.exists_forall_le_of_eventually_nhds {X β : Type*} [TopologicalSpace X]
    [LinearOrder β] [TopologicalSpace β] [ClosedIciTopology β] [Nonempty β] {C : Set X}
    (hC : IsCompact C) {g : ℕ → X → β} (hg : ∀ n, ContinuousOn (g n) C)
    (h : ∀ x ∈ C, ∃ U ∈ 𝓝 x, ∃ M, ∀ᶠ n in atTop, ∀ y ∈ U, g n y ≤ M) :
    ∃ M, ∀ n, ∀ y ∈ C, g n y ≤ M := by
  choose! U hU M hM using h
  -- Finitely many of the neighbourhoods `U x` cover `C`, and their bounds hold from some `N` on.
  obtain ⟨T, hTC, hCT⟩ := hC.elim_nhds_subcover U hU
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset T).2 fun x hx ↦ hM x (hTC x hx))
  obtain ⟨A, hA⟩ : BddAbove (M '' T) := (T.finite_toSet.image M).bddAbove
  -- Each of the finitely many earlier terms is bounded on `C`.
  obtain ⟨B, hB⟩ : BddAbove (⋃ n ∈ Iio N, g n '' C) :=
    (finite_Iio N).bddAbove_biUnion.2 fun n _ ↦ hC.bddAbove_image (hg n)
  refine ⟨max A B, fun n y hy ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (mem_biUnion hn (mem_image_of_mem _ hy))).trans (le_max_right _ _)
  · obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hCT hy)
    exact ((hN n hn x hxT y hyx).trans (hA (mem_image_of_mem _ hxT))).trans (le_max_left _ _)

/-- A finite family of functions continuous on a compact set has a common upper bound. -/
theorem IsCompact.exists_forall_le_of_finite_continuousOn {X ι α : Type*} [TopologicalSpace X]
    [Finite ι] [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α] [Nonempty α]
    {K : Set X} (hK : IsCompact K) {f : ι → X → α} (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ M, ∀ x ∈ K, ∀ i, f i x ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_iUnion fun i ↦ hK.image_of_continuousOn (hf i)).bddAbove
  exact ⟨M, fun x hx i ↦ hM (mem_iUnion.2 ⟨i, mem_image_of_mem (f i) hx⟩)⟩

/-- If `f, g : α → ℝ` are continuous on a compact set `S`, `f ≥ 0` on `S`, and `g > 0` wherever
`f = 0` on `S`, then `f + t * g ≥ 0` on `S` for some `t > 0`. -/
theorem IsCompact.exists_pos_add_mul_nonneg_of_continuousOn {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsCompact S) {f g : α → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hf₀ : ∀ a ∈ S, 0 ≤ f a) (hg₀ : ∀ a ∈ S, f a = 0 → 0 < g a) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ S, 0 ≤ f a + t * g a := by
  classical
  have hlocal : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∃ t : ℝ, 0 < t ∧ ∀ y ∈ U ∩ S, 0 ≤ f y + t * g y := by
    intro x hx
    rcases (hf₀ x hx).eq_or_lt with hfx | hfx
    · obtain ⟨U, hU, hpos⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        ((hg x hx).eventually (isOpen_Ioi.mem_nhds (hg₀ x hx hfx.symm)))
      refine ⟨U, hU, 1, one_pos, fun y hy ↦ ?_⟩
      have hgy : 0 < g y := hpos hy
      linarith [hf₀ y hy.2]
    · have ht_exists : ∃ t : ℝ, 0 < t ∧ 0 < f x + t * g x := by
        rcases le_total 0 (g x) with hgx | hgx
        · exact ⟨1, one_pos, by linarith⟩
        · have hden : 0 < 1 - g x := by linarith
          refine ⟨f x / (2 * (1 - g x)), by positivity, ?_⟩
          have hmul : f x / (2 * (1 - g x)) * (1 - g x) = f x / 2 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden.ne']
          nlinarith [show 0 < f x / (2 * (1 - g x)) by positivity]
      obtain ⟨t, ht, hpos⟩ := ht_exists
      have hcont : ContinuousWithinAt (fun y ↦ f y + t * g y) S x :=
        (hf x hx).add (continuousWithinAt_const.mul (hg x hx))
      obtain ⟨U, hU, hgt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (hcont.eventually (isOpen_Ioi.mem_nhds hpos))
      exact ⟨U, hU, t, ht, fun y hy ↦ (hgt hy).le⟩
  choose! U hU t htpos ht using hlocal
  obtain ⟨T, hTS, hST⟩ := hS.elim_nhds_subcover U hU
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨1, one_pos, fun a ha ↦ absurd (hST ha) (by simp)⟩
  set t₀ := T.inf' hTne t
  have ht₀ : 0 < t₀ := (Finset.lt_inf'_iff hTne).2 fun x hx ↦ htpos x (hTS x hx)
  refine ⟨t₀, ht₀, fun a ha ↦ ?_⟩
  obtain ⟨x, hxT, haU⟩ := mem_iUnion₂.1 (hST ha)
  have hle : t₀ ≤ t x := Finset.inf'_le _ hxT
  have htx : 0 ≤ f a + t x * g a := ht x (hTS x hxT) a ⟨haU, ha⟩
  have hfa : 0 ≤ f a := hf₀ a ha
  rcases le_total (g a) 0 with hga | hga <;> nlinarith

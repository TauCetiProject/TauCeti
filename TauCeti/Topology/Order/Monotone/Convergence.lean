/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Topology.Order.OrderClosed

/-!
# Monotone convergence on a closed half-line, along finite exhaustions, and in compact sets

A function that is monotone and bounded above on a closed half-line `[a, ∞)` tends at infinity to
its supremum over that half-line, and dually for antitone functions bounded below. These are the
half-line forms of Mathlib's `tendsto_atTop_ciSup` and `tendsto_atTop_ciInf`, which ask for
monotonicity on the whole domain. They apply, for instance, to a quantity monotone along a
trajectory that is only defined, or only monotone, in forward time.

Along a monotone exhaustion of the domain by nonempty `Finset`s, the finite maxima of a function
bounded above increase and tend to the supremum of the function. This reduces a supremum over a
domain exhausted by finite subsets, such as a countable one, to a limit of finite maxima.

Without any completeness of the order, a monotone family that eventually stays in a compact set
converges, as soon as the upper and lower rays `[x, ∞)` and `(-∞, x]` are closed: each of its
cluster points is an upper bound of its values below every other upper bound, so there is only one.
This is the compactness form of monotone convergence used for monotone iteration in ordered function
spaces, such as spaces of continuous functions with the pointwise order, which are not
conditionally complete.

## Main results

* `TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici` — a function monotone and bounded above on
  `[a, ∞)` tends to its supremum there.
* `TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici` — a function antitone and bounded below on
  `[a, ∞)` tends to its infimum there.
* `TauCeti.exists_tendsto_of_monotoneOn_Ici_of_sum_le` — each member of a finite family of
  functions monotone on `[a, ∞)` whose sum is bounded above there converges.
* `TauCeti.tendsto_finset_sup'_ciSup` — along a monotone family of nonempty `Finset`s covering
  the domain, the maxima of a function bounded above tend to its supremum.
* `Monotone.exists_tendsto_of_isCompact` — a monotone family that eventually lies in a compact set
  converges to the least upper bound of its values.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {ι α : Type*} [Preorder ι] [TopologicalSpace α] {f : ι → α} {a : ι}

/-- **Monotone convergence on a half-line.** A function monotone and bounded above on `[a, ∞)`
tends at infinity to its supremum over `[a, ∞)`. -/
theorem tendsto_atTop_ciSup_of_monotoneOn_Ici [ConditionallyCompletePartialOrderSup α]
    [SupConvergenceClass α] (hf : MonotoneOn f (Ici a)) (hbdd : BddAbove (f '' Ici a)) :
    Tendsto f atTop (𝓝 (⨆ t : Ici a, f t)) := by
  by_cases h : (atTop : Filter ι).NeBot
  · have := (atTop_neBot_iff.1 h).2
    exact tendsto_comp_val_Ici_atTop.mp <|
      tendsto_atTop_ciSup (fun s t hst ↦ hf s.property t.property hst) (by rwa [← image_eq_range])
  · rw [not_neBot.1 h]
    exact tendsto_bot

/-- **Antitone convergence on a half-line.** A function antitone and bounded below on `[a, ∞)`
tends at infinity to its infimum over `[a, ∞)`. -/
theorem tendsto_atTop_ciInf_of_antitoneOn_Ici [ConditionallyCompletePartialOrderInf α]
    [InfConvergenceClass α] (hf : AntitoneOn f (Ici a)) (hbdd : BddBelow (f '' Ici a)) :
    Tendsto f atTop (𝓝 (⨅ t : Ici a, f t)) := by
  by_cases h : (atTop : Filter ι).NeBot
  · have := (atTop_neBot_iff.1 h).2
    exact tendsto_comp_val_Ici_atTop.mp <|
      tendsto_atTop_ciInf (fun s t hst ↦ hf s.property t.property hst) (by rwa [← image_eq_range])
  · rw [not_neBot.1 h]
    exact tendsto_bot

/-- **A monotone summand of a bounded sum converges.** If finitely many functions are monotone on
`[a, ∞)` and their sum is bounded above there, then each of them converges at infinity: it is
bounded above by its value at `a` plus the slack `c` of the bound at `a`, where
`M = ∑ i ∈ s, f i a + c`. -/
theorem exists_tendsto_of_monotoneOn_Ici_of_sum_le {κ : Type*} [AddCommMonoid α]
    [ConditionallyCompletePartialOrderSup α] [IsOrderedCancelAddMonoid α] [ExistsAddOfLE α]
    [SupConvergenceClass α] {s : Finset κ} {f : κ → ι → α} {M : α}
    (hf : ∀ i ∈ s, MonotoneOn (f i) (Ici a)) (hM : ∀ t ∈ Ici a, ∑ i ∈ s, f i t ≤ M) {i : κ}
    (hi : i ∈ s) :
    ∃ l, Tendsto (f i) atTop (𝓝 l) := by
  classical
  obtain ⟨c, hc⟩ := exists_add_of_le (hM a (mem_Ici.2 le_rfl))
  refine ⟨_, tendsto_atTop_ciSup_of_monotoneOn_Ici (hf i hi) ⟨f i a + c, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hrest : ∑ j ∈ s.erase i, f j a ≤ ∑ j ∈ s.erase i, f j t :=
    Finset.sum_le_sum fun j hj ↦ hf j (Finset.mem_of_mem_erase hj) (mem_Ici.2 le_rfl) ht ht
  have h := hM t ht
  rw [hc, ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, add_right_comm] at h
  exact le_of_add_le_add_right ((add_le_add_right hrest _).trans h)

/-- **Finite maxima along an exhaustion.** If a monotone family of nonempty `Finset`s covers `T`,
the maxima of a function bounded above over its members tend to the supremum of the function. -/
theorem tendsto_finset_sup'_ciSup {T : Type*} [ConditionallyCompleteLattice α]
    [SupConvergenceClass α] {F : ι → Finset T} (hFm : Monotone F) (hFne : ∀ k, (F k).Nonempty)
    (hFcov : ∀ t, ∃ k, t ∈ F k) {g : T → α} (hg : BddAbove (Set.range g)) :
    Tendsto (fun k ↦ (F k).sup' (hFne k) g) atTop (𝓝 (⨆ t, g t)) := by
  by_cases h : (atTop : Filter ι).NeBot
  · obtain ⟨k₀⟩ := (atTop_neBot_iff.1 h).1
    have : Nonempty T := ⟨(hFne k₀).choose⟩
    have hmono : Monotone fun k ↦ (F k).sup' (hFne k) g :=
      fun j k hjk ↦ Finset.sup'_mono g (hFm hjk) (hFne j)
    refine tendsto_atTop_isLUB hmono ⟨?_, fun b hb ↦ ciSup_le fun t ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Finset.sup'_le _ _ fun t _ ↦ le_ciSup hg t
    · obtain ⟨k, hk⟩ := hFcov t
      exact (Finset.le_sup' g hk).trans (hb ⟨k, rfl⟩)
  · rw [not_neBot.1 h]
    exact tendsto_bot

end TauCeti

/-- **A monotone family in a compact set converges.** In a partial order whose upper and lower rays
are closed, a monotone family indexed by a directed order which eventually lies in a compact set `K`
converges to a point of `K`, and that limit is the least upper bound of its values. -/
theorem Monotone.exists_tendsto_of_isCompact {ι α : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] [TopologicalSpace α] [PartialOrder α] [ClosedIicTopology α] [ClosedIciTopology α]
    {f : ι → α} {K : Set α} (hf : Monotone f) (hK : IsCompact K) (hfK : ∀ᶠ i in atTop, f i ∈ K) :
    ∃ x ∈ K, IsLUB (Set.range f) x ∧ Tendsto f atTop (𝓝 x) := by
  -- A cluster point of a monotone family is the least upper bound of its values; this is the
  -- order dual of `MapClusterPt.isGLB_range_of_antitone`.
  have hlub {y : α} (hy : MapClusterPt y atTop f) : IsLUB (Set.range f) y :=
    MapClusterPt.isGLB_range_of_antitone (Y := αᵒᵈ) hy hf.dual_right
  obtain ⟨x, hxK, hx⟩ := hK.exists_mapClusterPt (tendsto_principal.2 hfK)
  exact ⟨x, hxK, hlub hx,
    hK.tendsto_nhds_of_unique_mapClusterPt hfK fun y _ hy ↦ (hlub hy).unique (hlub hx)⟩

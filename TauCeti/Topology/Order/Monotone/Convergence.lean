/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Topology.Order.OrderClosed
import TauCeti.Topology.Order.LeftRight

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

Monotone functions `b n` that converge on a dense set `D` to a function `f` need not converge at the
other points, even where `f` is right-continuous. If `f` is right-continuous at `t`, and `t ∈ D` in
case `t` is isolated on the right, then `b n t` is eventually below each value above `f t`. Under
the same conditions at `s < t`, it is eventually above each value below `f s`.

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
* `Dense.eventually_lt_of_tendsto_of_monotone`, `Dense.eventually_gt_of_tendsto_of_monotone` —
  eventual bounds at a point for monotone functions converging on a dense set.
* `Dense.limsup_mem_Icc_of_tendsto_of_monotone` — the upper limit at `t` of monotone functions
  converging on a dense set to `f` lies between `f s` and `f t`, for `s < t`.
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

namespace Dense

variable {ι κ α : Type*} [LinearOrder ι] [TopologicalSpace ι] {l : Filter κ} {b : κ → ι → α}
  {f : ι → α} {D : Set ι} {s t : ι}

/-- Let monotone functions converge to `f` on a dense set, which contains `t` if `t` is isolated on
the right. If `f` is right-continuous at `t`, then the functions are at `t` eventually below every
value above `f t`. -/
theorem eventually_lt_of_tendsto_of_monotone [ClosedIicTopology ι] [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] (hD : Dense D) (ht : 𝓝[>] t = ⊥ → t ∈ D)
    (hb : ∀ᶠ n in l, Monotone (b n)) (hf : ContinuousWithinAt f (Ioi t) t)
    (hbf : ∀ d ∈ D, Tendsto (b · d) l (𝓝 (f d))) {c : α} (hc : f t < c) :
    ∀ᶠ n in l, b n t < c := by
  obtain ⟨d, hdD, htd, hdc⟩ := hD.exists_mem_Ici_apply_mem ht hf (Iio_mem_nhds hc)
  filter_upwards [hb, (hbf d hdD).eventually_lt_const hdc] with n hn hnd
  exact (hn htd).trans_lt hnd

/-- Let monotone functions converge to `f` on a dense set, which contains `s` if `s` is isolated on
the right. If `f` is right-continuous at `s`, then the functions are at every `t > s` eventually
above every value below `f s`. -/
theorem eventually_gt_of_tendsto_of_monotone [ClosedIicTopology ι] [ClosedIciTopology ι]
    [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α] (hD : Dense D)
    (hs : 𝓝[>] s = ⊥ → s ∈ D)
    (hb : ∀ᶠ n in l, Monotone (b n)) (hf : ContinuousWithinAt f (Ioi s) s)
    (hbf : ∀ d ∈ D, Tendsto (b · d) l (𝓝 (f d))) (hst : s < t) {c : α} (hc : c < f s) :
    ∀ᶠ n in l, c < b n t := by
  obtain ⟨d, hdD, hdt, hdc⟩ := hD.exists_mem_Ico_apply_mem hs hst hf (Ioi_mem_nhds hc)
  filter_upwards [hb, (hbf d hdD).eventually_const_lt hdc] with n hn hnd
  exact hnd.trans_le (hn hdt.2.le)

/-- Let monotone functions converge to `f` on a dense set, which contains those of the points
`s < t` that are isolated on the right. If `f` is right-continuous at `s` and at `t`, then the upper
limit of the functions at `t` lies between `f s` and `f t`. -/
theorem limsup_mem_Icc_of_tendsto_of_monotone [ClosedIicTopology ι] [ClosedIciTopology ι]
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [ClosedIicTopology α]
    [ClosedIciTopology α] [l.NeBot]
    (hD : Dense D) (hs : 𝓝[>] s = ⊥ → s ∈ D) (ht : 𝓝[>] t = ⊥ → t ∈ D)
    (hb : ∀ᶠ n in l, Monotone (b n)) (hfs : ContinuousWithinAt f (Ioi s) s)
    (hft : ContinuousWithinAt f (Ioi t) t) (hbf : ∀ d ∈ D, Tendsto (b · d) l (𝓝 (f d)))
    (hst : s < t) : limsup (b · t) l ∈ Icc (f s) (f t) := by
  have hbdd : IsBoundedUnder (· ≤ ·) l (b · t) := by
    obtain ⟨d, hdD, htd, -⟩ := hD.exists_mem_Ici_apply_mem ht hft univ_mem
    exact (hbf d hdD).isBoundedUnder_le.mono_le (hb.mono fun n hn ↦ hn htd)
  have hcob : IsCoboundedUnder (· ≤ ·) l (b · t) := by
    obtain ⟨d, hdD, hdt, -⟩ := hD.exists_mem_Ico_apply_mem hs hst hfs univ_mem
    exact ((hbf d hdD).isBoundedUnder_ge.mono_ge
      (hb.mono fun n hn ↦ hn hdt.2.le)).isCoboundedUnder_le
  exact ⟨(le_limsup_iff hcob hbdd).2 fun c hc ↦
      (hD.eventually_gt_of_tendsto_of_monotone hs hb hfs hbf hst hc).frequently,
    (limsup_le_iff hcob hbdd).2 fun c hc ↦
      hD.eventually_lt_of_tendsto_of_monotone ht hb hft hbf hc⟩

end Dense

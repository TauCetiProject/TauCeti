/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.LeftStep
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Data.Set.FiniteExhaustion

/-!
# Convergence of left steps

Along finite sets that eventually contain every point of a dense set, the left steps
`Finset.leftStep (s n) t` converge to `t` strictly from the left, at every time `t ≠ ⊥` that covers
no point. At a time that covers `p` they are equal to `p` as soon as `p ∈ s n`.

In a second-countable order topology the points isolated from the right, among them all the points
covered by another one, form a countable set. A single increasing sequence of finite sets therefore
handles both kinds of times, without any density assumption on the order.

## Main statements

* `Dense.tendsto_leftStep_nhdsLT`: convergence of left steps from the left.
* `TauCeti.exists_seq_finset_tendsto_leftStep`: an increasing sequence of finite sets whose left
  steps at `t` converge to `t` from the left if `t ≠ ⊥` covers no point, and are eventually `p` if
  `t` covers `p`.
* `ContinuousWithinAt.tendsto_comp_leftStep`: along such left steps, the values of a function that
  is left-continuous at `t`, and does not jump there if `t` covers another point, converge to its
  value at `t`.
* `Continuous.tendstoUniformlyOn_comp_leftStep`: on a densely ordered index with the order topology
  and compact intervals, for a continuous function this convergence is uniform on every `[⊥, T]`.
* `TauCeti.exists_seq_finset_eventually_le_leftStep`: an increasing sequence of finite sets whose
  left steps at `t` are eventually above each `a < t`.
* `TauCeti.isCountablyGenerated_atTop_of_eventually_le_leftStep`: countably many finite sets with
  this property exist only if the order has a countable cofinal subset.
* `Filter.Tendsto.comp_leftStep`: along such left steps, the values of a function converge to its
  left value at `t`, the limit along `atTop` on `Iio t`.

## Provenance

The argument for the convergence of left steps, and the use of the points isolated from the right,
are adapted from the file `BrownianMotion/StochasticIntegral/LeftLimitProcess.lean` of the
[brownian-motion](https://github.com/RemyDegenne/brownian-motion) project, by Rémy Degenne, at
commit `3d15729500be9c7306cd6afa050b24e05d0d98f5`.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]

/-- Along finite sets that eventually contain each point of a dense set, the left steps at a time
`t ≠ ⊥` that covers no point converge to `t` strictly from the left. -/
theorem Dense.tendsto_leftStep_nhdsLT [OrderTopology ι] {α : Type*} {l : Filter α}
    {s : α → Finset ι} {D : Set ι} {t : ι} (hD : Dense D) (hs : ∀ d ∈ D, ∀ᶠ n in l, d ∈ s n)
    (ht : t ≠ ⊥) (hcov : ∀ p, ¬ p ⋖ t) :
    Tendsto (fun n ↦ (s n).leftStep t) l (𝓝[<] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩,
    .of_forall fun n ↦ Finset.leftStep_lt ht⟩
  · obtain ⟨c, hac, hct⟩ := (not_covBy_iff ha).1 (hcov a)
    obtain ⟨d, hdD, hd⟩ := hD.exists_mem_open isOpen_Ioo ⟨c, hac, hct⟩
    filter_upwards [hs d hdD] with n hn
    exact Finset.lt_leftStep_iff.2 ⟨d, hn, hd.2, hd.1⟩
  · exact .of_forall fun n ↦ (Finset.leftStep_le _ t).trans_lt ha

/-- If a function is left-continuous at `t`, and takes the same value at `t` and at `p` when `t`
covers `p`, then its values at left steps converge to its value at `t`, as soon as the left steps
are eventually `p` if `t` covers `p`, and converge to `t` strictly from the left if `t ≠ ⊥` covers
no point. The sequence of `TauCeti.exists_seq_finset_tendsto_leftStep` has this property at every
`t`. -/
theorem ContinuousWithinAt.tendsto_comp_leftStep {α E : Type*} [TopologicalSpace E] {l : Filter α}
    {s : α → Finset ι} {f : ι → E} {t : ι} (hf : ContinuousWithinAt f (Iio t) t)
    (hcov : ∀ p, p ⋖ t → f t = f p) (hs : ∀ p, p ⋖ t → ∀ᶠ n in l, (s n).leftStep t = p)
    (hs' : t ≠ ⊥ → (∀ p, ¬ p ⋖ t) → Tendsto (fun n ↦ (s n).leftStep t) l (𝓝[<] t)) :
    Tendsto (fun n ↦ f ((s n).leftStep t)) l (𝓝 (f t)) := by
  rcases eq_or_ne t ⊥ with rfl | ht
  · simpa only [Finset.leftStep_bot] using tendsto_const_nhds
  by_cases h : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := h
    rw [hcov p hp]
    exact tendsto_const_nhds.congr' ((hs p hp).mono fun n hn ↦ congrArg f hn.symm)
  · exact hf.tendsto.comp (hs' ht (not_exists.1 h))

/-- On a densely ordered time index with the order topology and compact intervals, let the left
steps at every time `t` be eventually above each `a < t`. Then the values of a continuous function
at the left steps converge to the function, uniformly on every `[⊥, T]`. -/
theorem Continuous.tendstoUniformlyOn_comp_leftStep [OrderTopology ι] [DenselyOrdered ι]
    [CompactIccSpace ι] {α E : Type*} [UniformSpace E] {l : Filter α} {s : α → Finset ι} {f : ι → E}
    (hf : Continuous f)
    (hs : ∀ t, ∀ a < t, ∀ᶠ n in l, a ≤ (s n).leftStep t) (T : ι) :
    TendstoUniformlyOn (fun n t ↦ f ((s n).leftStep t)) f l (Iic T) := by
  rw [← Icc_bot, ← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc]
  refine (tendstoLocallyUniformly_iff_forall_tendsto.2 fun t ↦ ?_).tendstoLocallyUniformlyOn
  -- It suffices that `(s n).leftStep x` tends to `t` as `x` tends to `t` and `n` along `l`.
  suffices h : Tendsto (fun p : α × ι ↦ (s p.1).leftStep p.2) (l ×ˢ 𝓝 t) (𝓝 t) from
    ((hf.tendsto t).comp tendsto_snd |>.prodMk_nhds ((hf.tendsto t).comp h)).mono_right
      (nhds_le_uniformity (f t))
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨b, hab, hbt⟩ := exists_between ha
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    filter_upwards [(hs b c hcb).prod_mk (lt_mem_nhds hbt)] with p hp
    exact hac.trans_le (hp.1.trans ((s p.1).leftStep_mono hp.2.le))
  · filter_upwards [tendsto_snd.eventually (gt_mem_nhds ha)] with p hp
    exact ((s p.1).leftStep_le p.2).trans_lt hp

omit [TopologicalSpace ι] in
/-- Let `y` be the limit of `f` along `atTop` on `Iio t`, that is the left limit of `f` at `t`, or
the value of `f` at the predecessor of `t` when there is one. If the left steps at `t ≠ ⊥` are
eventually above each `a < t`, then the values of `f` at these left steps converge to `y`. -/
theorem Filter.Tendsto.comp_leftStep {α E : Type*} [TopologicalSpace E] {l : Filter α}
    {s : α → Finset ι} {f : ι → E} {t : ι} {y : E}
    (hf : Tendsto (fun x : Iio t ↦ f x) atTop (𝓝 y)) (ht : t ≠ ⊥)
    (hs : ∀ a < t, ∀ᶠ n in l, a ≤ (s n).leftStep t) :
    Tendsto (fun n ↦ f ((s n).leftStep t)) l (𝓝 y) :=
  hf.comp (tendsto_atTop.2 fun a ↦ hs a a.property :
    Tendsto (fun n ↦ (⟨(s n).leftStep t, Finset.leftStep_lt ht⟩ : Iio t)) l atTop)

namespace TauCeti

variable (ι) in
/-- In a second-countable order topology with a bottom element there is an increasing sequence of
finite sets whose left steps at every time `t` are eventually equal to `p` if `t` covers `p`, and
converge to `t` strictly from the left if `t ≠ ⊥` covers no point. -/
theorem exists_seq_finset_tendsto_leftStep [OrderTopology ι] [SecondCountableTopology ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧
      (∀ p t, p ⋖ t → ∀ᶠ n in atTop, (s n).leftStep t = p) ∧
      ∀ t, t ≠ ⊥ → (∀ p, ¬ p ⋖ t) → Tendsto (fun n ↦ (s n).leftStep t) atTop (𝓝[<] t) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense ι
  obtain ⟨s, hmono, -, hcover⟩ := (hDc.union
    (countable_setOfPred_isolated_right (α := ι))).exists_monotone_finset_exhaustion
  have hmem : ∀ d ∈ D ∪ {x | 𝓝[>] x = ⊥}, ∀ᶠ n in atTop, d ∈ s n := fun d hd ↦
    let ⟨k, hk⟩ := hcover d hd
    (eventually_ge_atTop k).mono fun _ hn ↦ hmono hn hk
  refine ⟨s, hmono, fun p t hpt ↦ ?_,
    fun t ht hcov ↦ hD.tendsto_leftStep_nhdsLT (fun d hd ↦ hmem d (.inl hd)) ht hcov⟩
  filter_upwards [hmem p (.inr (nhdsGT_eq_bot_iff.2 (.inr ⟨t, hpt⟩)))] with n hn
  exact Finset.leftStep_eq_of_covBy hn hpt

variable (ι) in
/-- In a second-countable order topology with a bottom element there is an increasing sequence of
finite sets whose left steps at every time `t` are eventually above each `a < t`. -/
theorem exists_seq_finset_eventually_le_leftStep [OrderTopology ι] [SecondCountableTopology ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ ∀ t, ∀ a < t, ∀ᶠ n in atTop, a ≤ (s n).leftStep t := by
  obtain ⟨s, hs, hcov, hlim⟩ := exists_seq_finset_tendsto_leftStep ι
  refine ⟨s, hs, fun t a ha ↦ ?_⟩
  by_cases h : ∃ p, p ⋖ t
  · obtain ⟨p, hp⟩ := h
    filter_upwards [hcov p t hp] with n hn
    exact hn ▸ hp.le_of_lt ha
  · filter_upwards [(hlim t (bot_le.trans_lt ha).ne' (not_exists.1 h)).eventually
      (Ioo_mem_nhdsLT ha)] with n hn
    exact hn.1.le

omit [TopologicalSpace ι] in
/-- If the left steps of countably many finite sets at every time `t` are eventually above each
`a < t`, then `atTop` is countably generated: the points of these finite sets are cofinal, unless
there is a largest time. -/
theorem isCountablyGenerated_atTop_of_eventually_le_leftStep {α : Type*} [Countable α]
    {l : Filter α} [l.NeBot] {s : α → Finset ι}
    (hs : ∀ t, ∀ a < t, ∀ᶠ n in l, a ≤ (s n).leftStep t) :
    (atTop : Filter ι).IsCountablyGenerated := by
  by_cases h : ∃ x : ι, IsTop x
  · obtain ⟨x, hx⟩ := h
    rw [atTop_eq_pure_of_isTop hx]
    exact isCountablyGenerated_pure x
  · simp only [IsTop, not_exists, not_forall, not_le] at h
    have hgen : (atTop : Filter ι) = generate (Ici '' ⋃ n, ↑(insert ⊥ (s n))) := by
      refine atTop_eq_generate_of_not_bddAbove fun ⟨x, hx⟩ ↦ ?_
      obtain ⟨y, hxy⟩ := h x
      obtain ⟨z, hyz⟩ := h y
      obtain ⟨n, hn⟩ := (hs z y hyz).exists
      exact (hxy.trans_le hn).not_ge
        (hx (mem_iUnion.2 ⟨n, Finset.mem_coe.2 (Finset.leftStep_mem_insert_bot _ _)⟩))
    exact ⟨_, (countable_iUnion fun n ↦ Finset.countable_toSet _).image _, hgen⟩

end TauCeti

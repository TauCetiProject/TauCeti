/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LeftRight

/-!
# Joint continuity of functions monotone in one variable

A function of two variables that is continuous in each variable separately need not be continuous.
With values in an ordered space, it is continuous if it is moreover monotone in a variable ranging
over a linear order in which every point is a limit from both sides: near `(t, x)` the value `f s y`
is squeezed between `f s₁ y` and `f s₂ y` for fixed `s₁ < t < s₂`, and these are continuous in `y`.
Only continuity of `f s` for `s` arbitrarily near `t` on each side is needed.

The second variable may as well tend along any filter: monotone functions that converge pointwise to
a function `g` near `t` converge continuously at `t` if `g` is continuous there. If they converge
pointwise everywhere, then `t` need not be a limit from both sides: it may be an endpoint.

## Main results

* `TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn`,
  `TauCeti.tendsto_uncurry_nhds_prod_of_antitoneOn`: pointwise convergence of monotone functions to
  a function continuous at `t` is continuous convergence at `t`.
* `TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn_of_tendsto`,
  `TauCeti.tendsto_uncurry_nhds_prod_of_antitoneOn_of_tendsto`: the same joint limit assuming
  convergence on a whole neighbourhood of `t`, which also covers endpoints and isolated points.
* `Filter.Eventually.tendsto_prod_nhds_of_monotone`,
  `Filter.Eventually.tendsto_prod_nhds_of_antitone`: the same for functions converging at every
  point, without a condition on `t`.
* `TauCeti.tendsto_comp_nhds_of_monotoneOn`, `TauCeti.tendsto_comp_nhds_of_antitoneOn`:
  composing continuous convergence with a convergent moving point gives a moving-point limit,
  assuming pointwise convergence on a neighbourhood of the limit point `t`; no two-sided
  accumulation of `t` is needed, so `t` may be an endpoint or isolated.
* `TauCeti.continuousAt_uncurry_of_monotoneOn`, `TauCeti.continuousAt_uncurry_of_antitoneOn`:
  separate continuity and monotonicity in the first variable give joint continuity at a point.
-/

public section

open Filter Function OrderDual Set
open scoped Topology

namespace TauCeti

variable {α X β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [TopologicalSpace X] [Preorder β] [TopologicalSpace β] [OrderTopology β]
  {f : α → X → β} {I : Set α} {t : α} {x : X}

/-- **Continuous convergence of monotone functions.** Let `f · y` be monotone on a neighbourhood of
`t`, the same for all `y` far enough along the filter `l`, and let `f s y → g s` as `y` tends along
`l`, for `s` arbitrarily near `t` on each side. If `g` is continuous at `t`, then `f s y → g t` as
`s → t` and `y` tends along `l`, jointly. -/
theorem tendsto_uncurry_nhds_prod_of_monotoneOn {ι : Type*} {l : Filter ι} {f : α → ι → β}
    {g : α → β} (hI : I ∈ 𝓝 t) (hmono : ∀ᶠ y in l, MonotoneOn (f · y) I) (hg : ContinuousAt g t)
    (hlt : ∃ᶠ s in 𝓝[<] t, Tendsto (f s) l (𝓝 (g s)))
    (hgt : ∃ᶠ s in 𝓝[>] t, Tendsto (f s) l (𝓝 (g s))) :
    Tendsto (uncurry f) (𝓝 t ×ˢ l) (𝓝 (g t)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨s, hs, ⟨hsc, hsI⟩, hst⟩ := (hlt.and_eventually ((((tendsto_order.1 hg).1 c hc).and
      hI).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    filter_upwards [prod_mem_prod (inter_mem (Ioi_mem_nhds hst) hI)
      (hmono.and ((tendsto_order.1 hs).1 c hsc))] with p ⟨h₁, h₂, h₃⟩
    exact h₃.trans_le (h₂ hsI h₁.2 (le_of_lt h₁.1))
  · obtain ⟨s, hs, ⟨hsc, hsI⟩, hst⟩ := (hgt.and_eventually ((((tendsto_order.1 hg).2 c hc).and
      hI).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    filter_upwards [prod_mem_prod (inter_mem (Iio_mem_nhds hst) hI)
      (hmono.and ((tendsto_order.1 hs).2 c hsc))] with p ⟨h₁, h₂, h₃⟩
    exact (h₂ h₁.2 hsI (le_of_lt h₁.1)).trans_lt h₃

/-- **Continuous convergence of antitone functions.** Let `f · y` be antitone on a neighbourhood of
`t`, the same for all `y` far enough along the filter `l`, and let `f s y → g s` as `y` tends along
`l`, for `s` arbitrarily near `t` on each side. If `g` is continuous at `t`, then `f s y → g t` as
`s → t` and `y` tends along `l`, jointly. -/
theorem tendsto_uncurry_nhds_prod_of_antitoneOn {ι : Type*} {l : Filter ι} {f : α → ι → β}
    {g : α → β} (hI : I ∈ 𝓝 t) (hanti : ∀ᶠ y in l, AntitoneOn (f · y) I) (hg : ContinuousAt g t)
    (hlt : ∃ᶠ s in 𝓝[<] t, Tendsto (f s) l (𝓝 (g s)))
    (hgt : ∃ᶠ s in 𝓝[>] t, Tendsto (f s) l (𝓝 (g s))) :
    Tendsto (uncurry f) (𝓝 t ×ˢ l) (𝓝 (g t)) := by
  have hd {s : α} (h : Tendsto (f s) l (𝓝 (g s))) :
      Tendsto (fun y => toDual (f s y)) l (𝓝 (toDual (g s))) :=
    (continuous_toDual.tendsto _).comp h
  exact (continuous_ofDual.tendsto _).comp <| tendsto_uncurry_nhds_prod_of_monotoneOn
    (f := fun s y => toDual (f s y)) hI (hanti.mono fun _ h => h.dual_right)
    (continuous_toDual.continuousAt.comp hg) (hlt.mono fun _ => hd) (hgt.mono fun _ => hd)

private theorem exists_mem_Ici_nhds_of_eventually {p : α → Prop} (h : ∀ᶠ s in 𝓝 t, p s) :
    ∃ s, p s ∧ Ici s ∈ 𝓝 t := by
  by_cases hbot : 𝓝[<] t = ⊥
  · exact ⟨t, mem_of_mem_nhds h,
      by simpa [← nhdsLT_sup_nhdsGE, hbot] using self_mem_nhdsWithin⟩
  · let : NeBot (𝓝[<] t) := Filter.neBot_iff.mpr hbot
    obtain ⟨s, hst, hs⟩ := h.exists_lt
    exact ⟨s, hs, Ici_mem_nhds hst⟩
private theorem exists_mem_Iic_nhds_of_eventually {p : α → Prop} (h : ∀ᶠ s in 𝓝 t, p s) :
    ∃ s, p s ∧ Iic s ∈ 𝓝 t := by
  have h' : ∀ᶠ s : αᵒᵈ in 𝓝 (toDual t), p (ofDual s) :=
    (continuous_ofDual.tendsto (toDual t)).eventually h
  obtain ⟨s, hs, hsI⟩ := exists_mem_Ici_nhds_of_eventually (t := toDual t) h'
  refine ⟨ofDual s, hs, ?_⟩
  have hpre : toDual ⁻¹' Ici s ∈ 𝓝 t := (continuous_toDual.tendsto t).eventually hsI
  convert hpre using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
  exact OrderDual.toDual_le_toDual
/-- **Joint limit of eventually monotone functions.** Let `F · y` be monotone on `I ∈ 𝓝 t`
eventually along `l`, `F s y → g s` along `l` for `s` eventually near `t`, and let `g` be
continuous at `t`. Then `F s y → g t` as `s → t` and `y` tends along `l`, jointly. -/
theorem tendsto_uncurry_nhds_prod_of_monotoneOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : α → ι → β} {g : α → β} (hI : I ∈ 𝓝 t) (hmono : ∀ᶠ y in l, MonotoneOn (F · y) I)
    (hg : ContinuousAt g t) (hpoint : ∀ᶠ s in 𝓝 t, Tendsto (F s) l (𝓝 (g s))) :
    Tendsto (uncurry F) (𝓝 t ×ˢ l) (𝓝 (g t)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hEv : ∀ᶠ s in 𝓝 t, s ∈ I ∧ c < g s ∧ Tendsto (F s) l (𝓝 (g s)) := by
      filter_upwards [hI, (tendsto_order.1 hg).1 c hc, hpoint] with s hIs hcs hps
      exact ⟨hIs, hcs, hps⟩
    obtain ⟨s, ⟨hsI, hcs, hps⟩, hsIci⟩ := exists_mem_Ici_nhds_of_eventually hEv
    filter_upwards [prod_mem_prod (inter_mem hI hsIci)
      (hmono.and ((tendsto_order.1 hps).1 c hcs))] with p ⟨⟨hxI, hxs⟩, hmonoj, hFsj⟩
    exact lt_of_lt_of_le hFsj (hmonoj hsI hxI hxs)
  · have hEv : ∀ᶠ s in 𝓝 t, s ∈ I ∧ g s < c ∧ Tendsto (F s) l (𝓝 (g s)) := by
      filter_upwards [hI, (tendsto_order.1 hg).2 c hc, hpoint] with s hIs hcs hps
      exact ⟨hIs, hcs, hps⟩
    obtain ⟨s, ⟨hsI, hcs, hps⟩, hsIic⟩ := exists_mem_Iic_nhds_of_eventually hEv
    filter_upwards [prod_mem_prod (inter_mem hI hsIic)
      (hmono.and ((tendsto_order.1 hps).2 c hcs))] with p ⟨⟨hxI, hxs⟩, hmonoj, hFsj⟩
    exact lt_of_le_of_lt (hmonoj hxI hsI hxs) hFsj

/-- **Joint limit of eventually antitone functions.** Let `F · y` be antitone on `I ∈ 𝓝 t`
eventually along `l`, `F s y → g s` along `l` for `s` eventually near `t`, and let `g` be
continuous at `t`. Then `F s y → g t` as `s → t` and `y` tends along `l`, jointly. -/
theorem tendsto_uncurry_nhds_prod_of_antitoneOn_of_tendsto {ι : Type*} {l : Filter ι}
    {F : α → ι → β} {g : α → β} (hI : I ∈ 𝓝 t) (hanti : ∀ᶠ y in l, AntitoneOn (F · y) I)
    (hg : ContinuousAt g t) (hpoint : ∀ᶠ s in 𝓝 t, Tendsto (F s) l (𝓝 (g s))) :
    Tendsto (uncurry F) (𝓝 t ×ˢ l) (𝓝 (g t)) := by
  exact (continuous_ofDual.tendsto _).comp <|
    tendsto_uncurry_nhds_prod_of_monotoneOn_of_tendsto
      (F := fun s y => toDual (F s y)) hI (hanti.mono fun _ h => h.dual_right)
      (continuous_toDual.continuousAt.comp hg)
      (hpoint.mono fun _ h => (continuous_toDual.tendsto _).comp h)

/-- If monotone functions `F i` converge at every point to a function `g` that is continuous at `t`,
then `F i s → g t` as `i` tends along the filter and `s → t`, jointly. The point `t` may be isolated
on one side or on both. -/
theorem _root_.Filter.Eventually.tendsto_prod_nhds_of_monotone {ι : Type*} {l : Filter ι}
    {F : ι → α → β} {g : α → β} (hmono : ∀ᶠ i in l, Monotone (F i))
    (hF : ∀ s, Tendsto (fun i ↦ F i s) l (𝓝 (g s))) (hg : ContinuousAt g t) :
    Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) := by
  have h := tendsto_uncurry_nhds_prod_of_monotoneOn_of_tendsto
    (F := fun s i ↦ F i s) (g := g) (I := univ) univ_mem
    (hmono.mono fun _ h ↦ h.monotoneOn univ) hg (Eventually.of_forall hF)
  simpa only [uncurry, Function.comp_def, Prod.swap] using
    h.comp (Filter.tendsto_prod_swap (f := l) (g := 𝓝 t))

/-- If antitone functions `F i` converge at every point to a function `g` that is continuous at `t`,
then `F i s → g t` as `i` tends along the filter and `s → t`, jointly. The point `t` may be isolated
on one side or on both. -/
theorem _root_.Filter.Eventually.tendsto_prod_nhds_of_antitone {ι : Type*} {l : Filter ι}
    {F : ι → α → β} {g : α → β} (hanti : ∀ᶠ i in l, Antitone (F i))
    (hF : ∀ s, Tendsto (fun i ↦ F i s) l (𝓝 (g s))) (hg : ContinuousAt g t) :
    Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
  (continuous_ofDual.tendsto _).comp <| Eventually.tendsto_prod_nhds_of_monotone
    (F := fun i s ↦ toDual (F i s)) (hanti.mono fun _ h ↦ h.dual_right)
    (fun s ↦ (continuous_toDual.tendsto _).comp (hF s)) (continuous_toDual.continuousAt.comp hg)

/-- Let `f s y` be monotone in `s` on a neighbourhood of `t`, for all `y` near `x`. If `f` is
continuous in the first variable at `(t, x)`, and in the second variable at `(s, x)` for `s`
arbitrarily near `t` on each side, then `f` is continuous at `(t, x)`. -/
theorem continuousAt_uncurry_of_monotoneOn (hI : I ∈ 𝓝 t)
    (hmono : ∀ᶠ y in 𝓝 x, MonotoneOn (f · y) I) (ht : ContinuousAt (f · x) t)
    (hlt : ∃ᶠ s in 𝓝[<] t, ContinuousAt (f s) x) (hgt : ∃ᶠ s in 𝓝[>] t, ContinuousAt (f s) x) :
    ContinuousAt (uncurry f) (t, x) := by
  rw [ContinuousAt, nhds_prod_eq]
  exact tendsto_uncurry_nhds_prod_of_monotoneOn hI hmono ht hlt hgt

/-- Let `f s y` be antitone in `s` on a neighbourhood of `t`, for all `y` near `x`. If `f` is
continuous in the first variable at `(t, x)`, and in the second variable at `(s, x)` for `s`
arbitrarily near `t` on each side, then `f` is continuous at `(t, x)`. -/
theorem continuousAt_uncurry_of_antitoneOn (hI : I ∈ 𝓝 t)
    (hanti : ∀ᶠ y in 𝓝 x, AntitoneOn (f · y) I) (ht : ContinuousAt (f · x) t)
    (hlt : ∃ᶠ s in 𝓝[<] t, ContinuousAt (f s) x) (hgt : ∃ᶠ s in 𝓝[>] t, ContinuousAt (f s) x) :
    ContinuousAt (uncurry f) (t, x) := by
  rw [ContinuousAt, nhds_prod_eq]
  exact tendsto_uncurry_nhds_prod_of_antitoneOn hI hanti ht hlt hgt

/-- **Moving-point limit of eventually monotone functions.** Let `F · y` be monotone on
`I ∈ 𝓝 t` eventually along `l'`, let `F s y → g s` along `l'` for `s` eventually near `t`, and let
`g` be continuous at `t`. If `x j → t` along `l` and `nidx j` tends to `l'`, then
`F (x j) (nidx j) → g t` along `l`. No two-sided accumulation of `t` is required: `t` may be
approachable from one side only or isolated. -/
theorem tendsto_comp_nhds_of_monotoneOn {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {F : α → κ → β}
  {g : α → β} {x : ι → α} {nidx : ι → κ} (hI : I ∈ 𝓝 t) (hmono : ∀ᶠ y in l', MonotoneOn (F · y) I)
  (hg : ContinuousAt g t) (hpoint : ∀ᶠ s in 𝓝 t, Tendsto (F s) l' (𝓝 (g s))) (hx : Tendsto x l (𝓝
  t)) (hn : Tendsto nidx l l') : Tendsto (fun j => F (x j) (nidx j)) l (𝓝 (g t)) := by
  have h := tendsto_uncurry_nhds_prod_of_monotoneOn_of_tendsto hI hmono hg hpoint
  exact h.comp (hx.prodMk hn)
/-- **Moving-point limit of eventually antitone functions.** Dual of the monotone version: no
two-sided accumulation of `t` is required. -/
theorem tendsto_comp_nhds_of_antitoneOn {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {F : α → κ → β}
  {g : α → β} {x : ι → α} {nidx : ι → κ} (hI : I ∈ 𝓝 t) (hanti : ∀ᶠ y in l', AntitoneOn (F · y) I)
  (hg : ContinuousAt g t) (hpoint : ∀ᶠ s in 𝓝 t, Tendsto (F s) l' (𝓝 (g s))) (hx : Tendsto x l (𝓝
  t)) (hn : Tendsto nidx l l') : Tendsto (fun j => F (x j) (nidx j)) l (𝓝 (g t)) := by
  have h := tendsto_uncurry_nhds_prod_of_antitoneOn_of_tendsto hI hanti hg hpoint
  exact h.comp (hx.prodMk hn)
end TauCeti

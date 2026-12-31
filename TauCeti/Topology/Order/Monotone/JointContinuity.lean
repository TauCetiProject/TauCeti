/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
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
* `Filter.Eventually.tendsto_prod_nhds_of_monotone`,
  `Filter.Eventually.tendsto_prod_nhds_of_antitone`: the same for functions converging at every
  point, without a condition on `t`.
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

/-- If monotone functions `F i` converge at every point to a function `g` that is continuous at `t`,
then `F i s → g t` as `i` tends along the filter and `s → t`, jointly. The point `t` may be isolated
on one side or on both. -/
theorem _root_.Filter.Eventually.tendsto_prod_nhds_of_monotone {ι : Type*} {l : Filter ι}
    {F : ι → α → β} {g : α → β} (hmono : ∀ᶠ i in l, Monotone (F i))
    (hF : ∀ s, Tendsto (fun i ↦ F i s) l (𝓝 (g s))) (hg : ContinuousAt g t) :
    Tendsto (fun p : ι × α ↦ F p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨s, hsc, hs⟩ : ∃ s, c < g s ∧ Ici s ∈ 𝓝 t := by
      rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
      · exact ⟨t, hc, by simpa [← nhdsLT_sup_nhdsGE, hbot] using self_mem_nhdsWithin⟩
      · obtain ⟨s, hst, hsc⟩ := ((tendsto_order.1 hg).1 c hc).exists_lt
        exact ⟨s, hsc, Ici_mem_nhds hst⟩
    filter_upwards [(hmono.and ((tendsto_order.1 (hF s)).1 c hsc)).prod_mk hs] with p hp
    exact hp.1.2.trans_le (hp.1.1 hp.2)
  · obtain ⟨s, hsc, hs⟩ : ∃ s, g s < c ∧ Iic s ∈ 𝓝 t := by
      rcases eq_or_neBot (𝓝[>] t) with hbot | hbot
      · exact ⟨t, hc, by simpa [← nhdsLE_sup_nhdsGT, hbot] using self_mem_nhdsWithin⟩
      · obtain ⟨s, hst, hsc⟩ := ((tendsto_order.1 hg).2 c hc).exists_gt
        exact ⟨s, hsc, Iic_mem_nhds hst⟩
    filter_upwards [(hmono.and ((tendsto_order.1 (hF s)).2 c hsc)).prod_mk hs] with p hp
    exact (hp.1.1 hp.2).trans_lt hp.1.2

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

/-- **Moving-point limit of eventually monotone functions.** Let `f · n` be eventually monotone
on a neighbourhood of `c > 0`, let `f y n → g y` for every `y > 0` as `n → ∞`, and let `g` be
continuous at `c`. If `x j → c` and `nidx j → ∞`, then `f (x j) (nidx j) → g c`. -/
theorem tendsto_at_moving_point_of_eventually_monotoneOn {ι : Type*} {l : Filter ι}
    {f : ℝ → ℕ → ℝ} {g : ℝ → ℝ} {c : ℝ} {x : ι → ℝ} {nidx : ι → ℕ} (hc : 0 < c)
    (hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (fun y => f y n) (Ioo (c / 2) (2 * c)))
    (hpoint : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => f y n) atTop (𝓝 (g y)))
    (hg : ContinuousAt g c) (hx : Tendsto x l (𝓝 c)) (hn : Tendsto nidx l atTop) :
    Tendsto (fun j => f (x j) (nidx j)) l (𝓝 (g c)) := by
  have hI : Ioo (c / 2) (2 * c) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
  have hlt : ∃ᶠ s in 𝓝[<] c, Tendsto (fun n : ℕ => f s n) atTop (𝓝 (g s)) := by
    have hpos : ∀ᶠ s : ℝ in 𝓝[<] c, 0 < s :=
      (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds
    exact (hpos.mono fun s hs => hpoint s hs).frequently
  have hgt : ∃ᶠ s in 𝓝[>] c, Tendsto (fun n : ℕ => f s n) atTop (𝓝 (g s)) := by
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] c, 0 < s :=
      (eventually_gt_nhds hc).filter_mono nhdsWithin_le_nhds
    exact (hpos.mono fun s hs => hpoint s hs).frequently
  have hjoint := tendsto_uncurry_nhds_prod_of_monotoneOn
    (f := fun s : ℝ => fun n : ℕ => f s n) (g := g) (I := Ioo (c / 2) (2 * c))
    hI hmono hg hlt hgt
  have hcomp := hjoint.comp (hx.prodMk hn)
  exact hcomp.congr fun j => rfl

end TauCeti

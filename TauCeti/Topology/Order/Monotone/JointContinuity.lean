/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.Basic

/-!
# Joint continuity of functions monotone in one variable

A function of two variables that is continuous in each variable separately need not be continuous.
With values in a linear order, it is continuous if it is moreover monotone in a variable ranging
over a linear order in which every point is a limit from both sides: near `(t, x)` the value `f s y`
is squeezed between `f s₁ y` and `f s₂ y` for fixed `s₁ < t < s₂`, and these are continuous in `y`.
Only continuity of `f s` for `s` arbitrarily near `t` on each side is needed.

The second variable may as well tend along any filter: monotone functions that converge pointwise to
a function `g` near `t` converge continuously at `t` if `g` is continuous there.

## Main results

* `TauCeti.tendsto_uncurry_nhds_prod_of_monotoneOn`,
  `TauCeti.tendsto_uncurry_nhds_prod_of_antitoneOn`: pointwise convergence of monotone functions to
  a function continuous at `t` is continuous convergence at `t`.
* `TauCeti.continuousAt_uncurry_of_monotoneOn`, `TauCeti.continuousAt_uncurry_of_antitoneOn`:
  separate continuity and monotonicity in the first variable give joint continuity at a point.
-/

public section

open Filter Function OrderDual Set
open scoped Topology

namespace TauCeti

variable {α X β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
  [TopologicalSpace X] [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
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
  · obtain ⟨s, hs, ⟨hsc, hsI⟩, hst⟩ := (hlt.and_eventually (((hg.eventually_const_lt hc).and
      hI).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    filter_upwards [prod_mem_prod (inter_mem (Ioi_mem_nhds hst) hI)
      (hmono.and (hs.eventually_const_lt hsc))] with p ⟨h₁, h₂, h₃⟩
    exact h₃.trans_le (h₂ hsI h₁.2 (le_of_lt h₁.1))
  · obtain ⟨s, hs, ⟨hsc, hsI⟩, hst⟩ := (hgt.and_eventually (((hg.eventually_lt_const hc).and
      hI).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin)).exists
    filter_upwards [prod_mem_prod (inter_mem (Iio_mem_nhds hst) hI)
      (hmono.and (hs.eventually_lt_const hsc))] with p ⟨h₁, h₂, h₃⟩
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

end TauCeti

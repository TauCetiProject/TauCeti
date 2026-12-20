/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Closure

/-!
# Monotone convergence

A function that is monotone and bounded above on a closed half-line `[a, ∞)` tends at infinity to
its supremum over that half-line, and dually for antitone functions bounded below. These are the
half-line forms of Mathlib's `tendsto_atTop_ciSup` and `tendsto_atTop_ciInf`, which ask for
monotonicity on the whole domain. They apply, for instance, to a quantity monotone along a
trajectory that is only defined, or only monotone, in forward time.

Monotone functions `F i` which converge to `f` on a dense set `D` converge, in the sense of
`limsup` and `liminf`, at the continuity points of `f`. The set `D` has to contain the points which
are isolated on the relevant side, since at those points continuity of `f` from that side carries
no information.

## Main results

* `TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici` — a function monotone and bounded above on
  `[a, ∞)` tends to its supremum there.
* `TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici` — a function antitone and bounded below on
  `[a, ∞)` tends to its infimum there.
* `TauCeti.exists_tendsto_of_monotoneOn_Ici_of_sum_le` — each member of a finite family of
  functions monotone on `[a, ∞)` whose sum is bounded above there converges.
* `TauCeti.limsup_le_of_eventually_monotone_of_tendsto_on_dense`,
  `TauCeti.leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense`: if monotone functions
  `F i` converge to `f` on a dense set, then `limsup F i a ≤ f a` if `f` is right-continuous at
  `a`, and `f.leftLim a ≤ liminf F i a`.
* `TauCeti.tendsto_of_eventually_monotone_of_tendsto_on_dense`: if monotone functions `F i` on a
  bounded order converge to `f` on a dense set containing the points isolated from either side,
  then `F i a → f a` at every continuity point `a` of `f`.

## Provenance

`TauCeti.limsup_le_of_eventually_monotone_of_tendsto_on_dense` and its three variants
`TauCeti.le_liminf_of_eventually_monotone_of_tendsto_on_dense`,
`TauCeti.tendsto_of_eventually_monotone_of_tendsto_on_dense` and
`TauCeti.leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Auxiliary/DenseCountable.lean` by Rémy Degenne.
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

end TauCeti

/-! ### Limits of monotone functions converging on a dense set -/

namespace TauCeti

section MonotoneLim

variable {ι α β : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β] {l : Filter ι}
  [l.NeBot] {D : Set α} {F : ι → α → β} {f : α → β}

/-- If monotone functions `F i` converge to `f` on a dense set `D` containing `⊥`, then at a point
`a` which is not isolated from the right, `limsup F i a ≤ c` for every limit `c` of `f` along
`𝓝[>] a`. -/
private lemma limsup_le_of_tendsto_nhdsGT [OrderBot α] (hF : ∀ᶠ i in l, Monotone (F i))
    (hD : Dense D) (hbot : ⊥ ∈ D) {a : α} (ha : (𝓝[>] a).NeBot) {c : β}
    (hfa : Tendsto f (𝓝[>] a) (𝓝 c)) (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    limsup (F · a) l ≤ c := by
  -- the values `F i a` are eventually bounded below, by a lower bound of the `F i ⊥`
  obtain ⟨b, hb⟩ := (hlim ⊥ hbot).isBoundedUnder_ge
  have hcobdd : IsCoboundedUnder (· ≤ ·) l (F · a) := by
    refine isCoboundedUnder_le_of_eventually_le l (x := b) ?_
    filter_upwards [hb, hF] with i hi hFi using hi.trans (hFi bot_le)
  -- `f d` bounds `limsup F i a` from above at the points `d ∈ D` with `a < d`
  refine (isClosed_Ici (a := limsup (F · a) l)).mem_of_frequently_of_tendsto
    (((hD.frequently_mem_nhdsWithin isOpen_Ioi).and_eventually self_mem_nhdsWithin).mono
      fun d hd ↦ ?_) hfa
  rw [mem_Ici, ← (hlim d hd.1).limsup_eq]
  refine limsup_le_limsup ?_ hcobdd (hlim d hd.1).isBoundedUnder_le
  filter_upwards [hF] with i hi using hi (le_of_lt hd.2)

/-- If monotone functions `F i` converge to `f` on a dense set `D`, then `limsup F i a ≤ f a` at
every point `a` where `f` is right-continuous, provided that `D` contains `⊥` and the points
isolated from the right. Without a least element in `D`, the `limsup` may take a junk value. -/
lemma limsup_le_of_eventually_monotone_of_tendsto_on_dense [OrderBot α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hbot : ⊥ ∈ D) {a : α} (hfa : ContinuousWithinAt f (Set.Ioi a) a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    limsup (F · a) l ≤ f a := by
  rcases eq_or_neBot (𝓝[>] a) with ha | ha
  · rw [(hlim a (hiso a ha)).limsup_eq]
  · exact limsup_le_of_tendsto_nhdsGT hF hD hbot ha hfa hlim

/-- This is the dual of `limsup_le_of_eventually_monotone_of_tendsto_on_dense`. -/
lemma le_liminf_of_eventually_monotone_of_tendsto_on_dense [OrderTop α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D)
    (htop : ⊤ ∈ D) {a : α} (hfa : ContinuousWithinAt f (Set.Iio a) a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f a ≤ liminf (F · a) l :=
  limsup_le_of_eventually_monotone_of_tendsto_on_dense (α := αᵒᵈ) (β := βᵒᵈ) (D := D)
    (F := fun i t ↦ F i (OrderDual.ofDual t))
    (hF.mono fun _ h ↦ h.dual) hD hiso htop hfa hlim

/-- If monotone functions `F i` on a bounded order converge to `f` on a dense set `D` containing
the points isolated from the right or from the left (in particular `⊥` and `⊤`), then `F i a`
converges to `f a` at every point `a` where `f` is continuous. -/
lemma tendsto_of_eventually_monotone_of_tendsto_on_dense [BoundedOrder α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso_right : ∀ t, 𝓝[>] t = ⊥ → t ∈ D)
    (hiso_left : ∀ t, 𝓝[<] t = ⊥ → t ∈ D) {a : α} (hfa : ContinuousAt f a)
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    Tendsto (F · a) l (𝓝 (f a)) := by
  have htop : ⊤ ∈ D := hiso_right ⊤ (by rw [isMax_top.Ioi_eq, nhdsWithin_empty])
  have hbot : ⊥ ∈ D := hiso_left ⊥ (by rw [isMin_bot.Iio_eq, nhdsWithin_empty])
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ ?_ ?_
  · exact le_liminf_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_left htop
      hfa.continuousWithinAt hlim
  · exact limsup_le_of_eventually_monotone_of_tendsto_on_dense hF hD hiso_right hbot
      hfa.continuousWithinAt hlim
  · refine (hlim ⊤ htop).isBoundedUnder_le.mono_le ?_
    filter_upwards [hF] with i hi using hi le_top
  · refine (hlim ⊥ hbot).isBoundedUnder_ge.mono_ge ?_
    filter_upwards [hF] with i hi using hi bot_le

/-- If monotone functions `F i` converge to `f` on a dense set `D` containing `⊤` and the points
isolated from the left, and `f` has a limit from the left at `a`, then
`f.leftLim a ≤ liminf F i a`. -/
lemma leftLim_le_liminf_of_eventually_monotone_of_tendsto_on_dense [OrderTop α]
    (hF : ∀ᶠ i in l, Monotone (F i)) (hD : Dense D) (hiso : ∀ t, 𝓝[<] t = ⊥ → t ∈ D)
    (htop : ⊤ ∈ D) {a : α} (hfa : ∃ c, Tendsto f (𝓝[<] a) (𝓝 c))
    (hlim : ∀ t ∈ D, Tendsto (F · t) l (𝓝 (f t))) :
    f.leftLim a ≤ liminf (F · a) l := by
  rcases eq_or_neBot (𝓝[<] a) with ha | ha
  · rw [(hlim a (hiso a ha)).liminf_eq, leftLim_eq_of_eq_bot f ha]
  · have hfa' := tendsto_leftLim_of_tendsto hfa
    exact limsup_le_of_tendsto_nhdsGT (α := αᵒᵈ) (β := βᵒᵈ) (D := D)
      (F := fun i t ↦ F i (OrderDual.ofDual t)) (hF.mono fun _ h ↦ h.dual) hD htop ha hfa' hlim

end MonotoneLim

end TauCeti

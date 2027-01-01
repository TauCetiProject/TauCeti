/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.DerivedSet

/-!
# Accumulation points of sets of coincidences

Let `C ⊆ α × β` be a set of coincidences `f x = g y` of two maps `f : α → γ` and `g : β → γ`. Two
purely topological steps relate accumulation points of `C` to the two maps.

* If `(a, b)` is an accumulation point of `C` and `a` is the only solution of `f x = g b` near
  `a`, then for every neighbourhood `s` of `a`, the values `g y` with `y ≠ b` near `b` frequently
  lie in `f '' s` (`TauCeti.frequently_mem_image_of_accPt`). This is the hypothesis of
  `TauCeti.eq_of_frequently_mem_image` and of factorization results for pseudoholomorphic curves.
* Conversely, if `g = f ∘ φ` near a non-isolated point `b`, with `φ` continuous at `b`, then the
  graph points `(φ y, y)` are coincidences accumulating at `(φ b, b)`; more generally, graph points
  of a map continuous at `b` which lie eventually in a set accumulate at `(φ b, b)`
  (`TauCeti.accPt_prodMk_of_eventually_mem`).

## Main results

* `TauCeti.frequently_mem_image_of_accPt`: at an accumulation point `(a, b)` of coincidences at
  which `a` is an isolated solution of `f x = g b`, the values of `g` near `b` frequently lie in the
  image under `f` of every neighbourhood of `a`.
* `TauCeti.accPt_prodMk_of_eventually_mem`: graph points `(φ y, y)` lying eventually in `C`
  accumulate at `(φ b, b)`.
-/

public section

open Filter Topology

namespace TauCeti

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- **Accumulating coincidences meet the image of every neighbourhood.** Let every point of
`C ⊆ α × β` be a coincidence `f x = g y`, and let `(a, b)` be an accumulation point of `C` such that
`a` is the only solution of `f x = g b` near `a`. Then for every neighbourhood `s` of `a`, the
values `g y` with `y ≠ b` near `b` frequently lie in `f '' s`. -/
theorem frequently_mem_image_of_accPt {f : α → γ} {g : β → γ} {C : Set (α × β)}
    (hC : ∀ q ∈ C, f q.1 = g q.2) {a : α} {b : β} (hacc : AccPt (a, b) (𝓟 C))
    (hfib : ∀ᶠ x in 𝓝 a, f x = g b → x = a) {s : Set α} (hs : s ∈ 𝓝 a) :
    ∃ᶠ y in 𝓝[≠] b, g y ∈ f '' s := by
  have hev : ∀ᶠ q in 𝓝[≠] (a, b), q ∈ C → g q.2 ∈ f '' s ∧ q.2 ∈ ({b}ᶜ : Set β) := by
    filter_upwards [((continuousAt_fst (p := (a, b))).eventually (hfib.and hs)).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqab hqC
    have heq := hC q hqC
    exact ⟨⟨q.1, hq.2, heq⟩, fun hqb ↦ hqab (Prod.ext (hq.1 (hqb ▸ heq)) hqb)⟩
  exact frequently_nhdsWithin_iff.2 ((continuousAt_snd (p := (a, b))).tendsto.frequently
    (((accPt_iff_frequently_nhdsNE.1 hacc).mp hev).filter_mono nhdsWithin_le_nhds))

/-- **Graph points accumulate.** If `φ : β → α` is continuous at a non-isolated point `b` and the
graph points `(φ y, y)` lie in `C` for all `y` near `b`, then `(φ b, b)` is an accumulation point
of `C`. -/
theorem accPt_prodMk_of_eventually_mem {φ : β → α} {b : β} [(𝓝[≠] b).NeBot]
    (hφ : ContinuousAt φ b) {C : Set (α × β)} (hC : ∀ᶠ y in 𝓝 b, (φ y, y) ∈ C) :
    AccPt (φ b, b) (𝓟 C) := by
  have ht : Tendsto (fun y ↦ (φ y, y)) (𝓝[≠] b) (𝓝[≠] (φ b, b)) := tendsto_nhdsWithin_iff.2
    ⟨(hφ.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ h h' ↦ h (congrArg Prod.snd h')⟩
  exact accPt_iff_frequently_nhdsNE.2 (ht.frequently (hC.filter_mono nhdsWithin_le_nhds).frequently)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Oscillation on a preconnected set covered by finitely many open sets

Let a preconnected set `s` be covered by `n` open sets, and suppose that a map `f` into a
pseudometric space varies by at most `ε` on the trace on `s` of each of them. Then `f` varies by at
most `n ε` on all of `s` (`IsPreconnected.dist_le_card_mul`). The open sets form a chain from any
point of `s` to any other: starting from the sets containing the first point, preconnectedness
forces some unused set of the cover to meet the part of `s` already reached, and the bound grows by
`ε` with each set added, at most `n` times.

In a pseudometric space, a map that varies by at most `ε` between points of `s` at distance less
than `δ` therefore varies by at most `n ε` on `s` whenever `s` is covered by `n` balls of radius
`δ / 2` (`IsPreconnected.dist_le_card_mul_of_dist_lt`). This turns a local modulus of continuity
into a global bound with an explicit constant: the number of balls in the cover times the local
bound. Applied to Sobolev functions, it gives the Poincaré–Wirtinger inequality at `p = ∞` with
an explicit constant in terms of segment-chain data and a finite ball cover.
-/

public section

open Set Metric
open scoped Finset

namespace IsPreconnected

variable {X Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {ε : ℝ}

/-- **Oscillation along a finite open cover.** If a preconnected set `s` is covered by the open
sets `U i`, `i ∈ t`, and `f` varies by at most `ε` on each `s ∩ U i`, then `f` varies by at most
`#t * ε` on `s`. -/
theorem dist_le_card_mul [TopologicalSpace X] {ι : Type*} {s : Set X} (hs : IsPreconnected s)
    {t : Finset ι} {U : ι → Set X} (hU : ∀ i ∈ t, IsOpen (U i)) (hsU : s ⊆ ⋃ i ∈ t, U i)
    (hf : ∀ i ∈ t, ∀ y ∈ s ∩ U i, ∀ z ∈ s ∩ U i, dist (f y) (f z) ≤ ε) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : dist (f x) (f y) ≤ #t * ε := by
  classical
  obtain ⟨i₀, hi₀, hxi₀⟩ := mem_iUnion₂.1 (hsU hx)
  have hε : 0 ≤ ε := by simpa using hf i₀ hi₀ x ⟨hx, hxi₀⟩ x ⟨hx, hxi₀⟩
  -- A subfamily `S` is good when its union contains `x` and, on `s`, stays within `#S * ε` of
  -- `f x`. The singleton `{i₀}` is good; take a good subfamily of maximal cardinality.
  let P : Finset ι → Prop := fun S ↦
    x ∈ ⋃ i ∈ S, U i ∧ ∀ z ∈ s ∩ ⋃ i ∈ S, U i, dist (f x) (f z) ≤ #S * ε
  have h₀ : {i₀} ∈ {S ∈ t.powerset | P S} := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
      Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.card_singleton, Nat.cast_one,
      one_mul, P]
    exact ⟨hi₀, hxi₀, fun z hz ↦ hf i₀ hi₀ x ⟨hx, hxi₀⟩ z hz⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_maximalFor Finset.card _ ⟨_, h₀⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSt, hxS, hPS⟩ := hS
  -- The good subfamily `S` covers `s`: otherwise a set of `t \ S` meets its union on `s`, and
  -- adding that set to `S` gives a larger good subfamily.
  have hcover : s ⊆ ⋃ i ∈ S, U i := by
    by_contra hns
    obtain ⟨z₀, hz₀, hz₀S⟩ := not_subset.1 hns
    have hsplit : s ⊆ (⋃ i ∈ S, U i) ∪ ⋃ j ∈ t \ S, U j := fun z hz ↦ by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hsU hz)
      by_cases hiS : i ∈ S
      · exact Or.inl (mem_iUnion₂.2 ⟨i, hiS, hzi⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hiS⟩, hzi⟩)
    have hz₀' : z₀ ∈ ⋃ j ∈ t \ S, U j := (hsplit hz₀).resolve_left hz₀S
    obtain ⟨w, hws, hwS, hwT⟩ := hs _ _ (isOpen_biUnion fun i hi ↦ hU i (hSt hi))
      (isOpen_biUnion fun j hj ↦ hU j (Finset.mem_sdiff.1 hj).1) hsplit ⟨x, hx, hxS⟩
      ⟨z₀, hz₀, hz₀'⟩
    obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hwT
    obtain ⟨hjt, hjS⟩ := Finset.mem_sdiff.1 hj
    have hcard : #(insert j S) = #S + 1 := Finset.card_insert_of_notMem hjS
    have hgood : insert j S ∈ {S ∈ t.powerset | P S} := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.insert_subset_iff,
        Finset.set_biUnion_insert, hcard, Nat.cast_add, Nat.cast_one, P]
      refine ⟨⟨hjt, hSt⟩, Or.inr hxS, fun z ⟨hz, hzU⟩ ↦ ?_⟩
      rcases hzU with hzj | hzS
      · calc dist (f x) (f z) ≤ dist (f x) (f w) + dist (f w) (f z) := dist_triangle _ _ _
          _ ≤ #S * ε + ε := add_le_add (hPS w ⟨hws, hwS⟩) (hf j hjt w ⟨hws, hwj⟩ z ⟨hz, hzj⟩)
          _ = (#S + 1) * ε := by ring
      · exact (hPS z ⟨hz, hzS⟩).trans (by nlinarith)
    have := hmax hgood (by omega)
    omega
  calc dist (f x) (f y) ≤ #S * ε := hPS y ⟨hy, hcover hy⟩
    _ ≤ #t * ε := by gcongr

/-- **Oscillation from a local bound.** If `f` varies by at most `ε` between points of a
preconnected set `s` at distance less than `δ`, and `s` is covered by the balls of radius `δ / 2`
about the points of `t`, then `f` varies by at most `#t * ε` on `s`. -/
theorem dist_le_card_mul_of_dist_lt [PseudoMetricSpace X] {s : Set X} (hs : IsPreconnected s)
    {δ : ℝ} (hf : ∀ y ∈ s, ∀ z ∈ s, dist y z < δ → dist (f y) (f z) ≤ ε) {t : Finset X}
    (ht : s ⊆ ⋃ c ∈ t, ball c (δ / 2)) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ #t * ε :=
  hs.dist_le_card_mul (fun _ _ ↦ isOpen_ball) ht
    (fun c _ y hy z hz ↦ hf y hy.1 z hz.1 <| (dist_triangle_right y z c).trans_lt <| by
      linarith [mem_ball.1 hy.2, mem_ball.1 hz.2]) hx hy

end IsPreconnected

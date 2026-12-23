/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag

/-!
# Generalized inverses of monotone functions

The left-continuous generalized inverse of a monotone function `f` sends a level `a` to the infimum
`sInf {s | a ≤ f s}` of the points at which `f` has reached `a`. If `f` is right-continuous, reaches
`a`, and the set of points where it has done so is bounded below, then this infimum is at most `t`
exactly when `a ≤ f t` (`Monotone.csInf_setOf_le_le_iff`).

Convergence of monotone functions at the points of a dense set passes to the points at which they
reach a level that the limit crosses strictly (`TauCeti.tendsto_csInf_setOf_le`). For nondecreasing
càdlàg clocks converging at the continuity times of the limit, this gives the convergence of the
times at which they reach such a level.
-/

public section

open Filter Set
open scoped Topology

/-- **Galois property of the generalized inverse.** If a monotone right-continuous function `f`
reaches the level `a`, and the set of points where it has done so is bounded below, then the infimum
of that set is at most `t` exactly when `a ≤ f t`. -/
theorem Monotone.csInf_setOf_le_le_iff {X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [Preorder Y] [TopologicalSpace Y] [ClosedIciTopology Y]
    {f : X → Y} (hf : Monotone f) {a : Y} (hr : IsRightContinuous f)
    (hne : {s | a ≤ f s}.Nonempty) (hb : BddBelow {s | a ≤ f s}) {t : X} :
    sInf {s | a ≤ f s} ≤ t ↔ a ≤ f t := by
  refine ⟨fun h ↦ le_trans ?_ (hf h), fun h ↦ csInf_le hb h⟩
  exact isClosed_Ici.closure_subset <| (isRightContinuous_iff_continuousWithinAt_Ici.1 hr _ |>.mono
    fun s hs ↦ csInf_le hb hs).mem_closure (csInf_mem_closure hne hb) fun _ hs ↦ hs

namespace TauCeti

/-- **Convergence of generalized inverses.** Let monotone functions `f i` converge to `g` at the
points of a dense set, where `g` is below the level `a` before `u` and above it after `u`. If the
`f i` eventually reach `a`, then the infima of the points where they have reached `a` converge to
`u`. If `u` is not a greatest element, the `f i` eventually reach `a` automatically. -/
theorem tendsto_csInf_setOf_le {ι X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {l : Filter ι} {f : ι → X → Y} {g : X → Y} {a : Y} {u : X}
    {S : Set X} (hS : Dense S) (hfg : ∀ t ∈ S, Tendsto (fun i ↦ f i t) l (𝓝 (g t)))
    (hf : ∀ᶠ i in l, Monotone (f i))
    (hlt : ∀ s < u, g s < a) (hgt : ∀ s, u < s → a < g s)
    (hne : ∀ᶠ i in l, {s | a ≤ f i s}.Nonempty) :
    Tendsto (fun i ↦ sInf {s | a ≤ f i s}) l (𝓝 u) := by
  -- Points before `u` are eventually lower bounds of the sets of points where the level is reached.
  have hlb (c : X) (hcS : c ∈ S) (hc : c < u) : ∀ᶠ i in l, c ∈ lowerBounds {s | a ≤ f i s} := by
    filter_upwards [hf, (hfg c hcS).eventually_lt_const (hlt c hc)] with i hi hic s hs
    exact (hi.reflect_lt (hic.trans_le hs)).le
  have hb : ∀ᶠ i in l, BddBelow {s | a ≤ f i s} := by
    by_cases hu : ∃ c, c < u
    · obtain ⟨b, hb⟩ := hu
      obtain ⟨c, hcS, -, hc⟩ := hS.exists_between hb
      exact (hlb c hcS hc).mono fun i hi ↦ ⟨c, hi⟩
    · exact .of_forall fun i ↦ ⟨u, fun s _ ↦ not_lt.1 fun hs ↦ hu ⟨s, hs⟩⟩
  refine tendsto_order.2 ⟨fun b hbu ↦ ?_, fun b hub ↦ ?_⟩
  · obtain ⟨c, hcS, hbc, hcu⟩ := hS.exists_between hbu
    filter_upwards [hlb c hcS hcu, hne] with i hi hnei
    exact hbc.trans_le (le_csInf hnei hi)
  · obtain ⟨c, hcS, huc, hcb⟩ := hS.exists_between hub
    filter_upwards [hb, (hfg c hcS).eventually_const_lt (hgt c huc)] with i hi hc
    exact (csInf_le hi hc.le).trans_lt hcb

end TauCeti

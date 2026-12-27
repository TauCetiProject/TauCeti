/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag

/-!
# Generalized inverses of monotone functions

The generalized inverse of a monotone function `f` sends a level `a` to the infimum
`sInf {s | a ≤ f s}` of an upper level set of `f`. If `f` is right-continuous and this set is
nonempty and bounded below, then the infimum is at most `t` exactly when `a ≤ f t`
(`Monotone.csInf_setOf_le_le_iff`); in particular the infimum then belongs to the set.

Convergence of monotone functions at the points of a dense set passes to the infima of their upper
level sets, for a level that the limit crosses strictly (`Dense.tendsto_csInf_setOf_le`). This
applies to nondecreasing càdlàg clocks converging at the continuity times of the limit. If order
isomorphisms converge pointwise to an order isomorphism, then so do their inverses
(`OrderIso.tendsto_symm_apply`).
-/

public section

open Filter Set
open scoped Topology

/-- **Galois property of the generalized inverse.** Let `f` be monotone and right-continuous. If the
upper level set `{s | a ≤ f s}` is nonempty and bounded below, then its infimum is at most `t`
exactly when `a ≤ f t`. -/
theorem Monotone.csInf_setOf_le_le_iff {X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [Preorder Y] [TopologicalSpace Y] [ClosedIciTopology Y]
    {f : X → Y} (hf : Monotone f) {a : Y} (hr : IsRightContinuous f)
    (hne : {s | a ≤ f s}.Nonempty) (hb : BddBelow {s | a ≤ f s}) {t : X} :
    sInf {s | a ≤ f s} ≤ t ↔ a ≤ f t := by
  refine ⟨fun h ↦ le_trans ?_ (hf h), fun h ↦ csInf_le hb h⟩
  exact isClosed_Ici.closure_subset <| (isRightContinuous_iff_continuousWithinAt_Ici.1 hr _ |>.mono
    fun s hs ↦ csInf_le hb hs).mem_closure (csInf_mem_closure hne hb) fun _ hs ↦ hs

/-- **Convergence of generalized inverses.** Let monotone functions `f i` converge to `g` at the
points of a dense set `S`, where on `S` the function `g` is below the level `a` before `u` and above
it after `u`. Then the infima of the upper level sets `{s | a ≤ f i s}` converge to `u`. If `u` is a
greatest element, these sets are assumed to be eventually nonempty; otherwise this is automatic. -/
theorem Dense.tendsto_csInf_setOf_le {ι X Y : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [LinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] {l : Filter ι} {f : ι → X → Y} {g : X → Y} {a : Y} {u : X}
    {S : Set X} (hS : Dense S) (hfg : ∀ t ∈ S, Tendsto (fun i ↦ f i t) l (𝓝 (g t)))
    (hf : ∀ᶠ i in l, Monotone (f i))
    (hlt : ∀ s ∈ S, s < u → g s < a) (hgt : ∀ s ∈ S, u < s → a < g s)
    (hne : IsMax u → ∀ᶠ i in l, {s | a ≤ f i s}.Nonempty) :
    Tendsto (fun i ↦ sInf {s | a ≤ f i s}) l (𝓝 u) := by
  -- Points before `u` are eventually lower bounds of the upper level sets.
  have hlb (c : X) (hcS : c ∈ S) (hc : c < u) : ∀ᶠ i in l, c ∈ lowerBounds {s | a ≤ f i s} := by
    filter_upwards [hf, (hfg c hcS).eventually_lt_const (hlt c hcS hc)] with i hi hic s hs
    exact (hi.reflect_lt (hic.trans_le hs)).le
  have hb : ∀ᶠ i in l, BddBelow {s | a ≤ f i s} := by
    by_cases hu : ∃ c, c < u
    · obtain ⟨b, hb⟩ := hu
      obtain ⟨c, hcS, -, hc⟩ := hS.exists_between hb
      exact (hlb c hcS hc).mono fun i hi ↦ ⟨c, hi⟩
    · exact .of_forall fun i ↦ ⟨u, fun s _ ↦ not_lt.1 fun hs ↦ hu ⟨s, hs⟩⟩
  have hne' : ∀ᶠ i in l, {s | a ≤ f i s}.Nonempty := by
    by_cases hu : IsMax u
    · exact hne hu
    · obtain ⟨b, hub⟩ := not_isMax_iff.1 hu
      obtain ⟨c, hcS, huc, -⟩ := hS.exists_between hub
      exact ((hfg c hcS).eventually_const_lt (hgt c hcS huc)).mono fun i hi ↦ ⟨c, hi.le⟩
  refine tendsto_order.2 ⟨fun b hbu ↦ ?_, fun b hub ↦ ?_⟩
  · obtain ⟨c, hcS, hbc, hcu⟩ := hS.exists_between hbu
    filter_upwards [hlb c hcS hcu, hne'] with i hi hnei
    exact hbc.trans_le (le_csInf hnei hi)
  · obtain ⟨c, hcS, huc, hcb⟩ := hS.exists_between hub
    filter_upwards [hb, (hfg c hcS).eventually_const_lt (hgt c hcS huc)] with i hi hc
    exact (csInf_le hi hc.le).trans_lt hcb

/-- If order isomorphisms converge pointwise to an order isomorphism, then so do their inverses. -/
theorem OrderIso.tendsto_symm_apply {ι X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [LinearOrder Y] [TopologicalSpace Y] [OrderClosedTopology Y] {l : Filter ι}
    {e : ι → X ≃o Y} {e₀ : X ≃o Y} (he : ∀ t, Tendsto (fun i ↦ e i t) l (𝓝 (e₀ t))) (t : Y) :
    Tendsto (fun i ↦ (e i).symm t) l (𝓝 (e₀.symm t)) :=
  tendsto_order.2
    ⟨fun _ ha ↦ ((he _).eventually_lt_const (e₀.lt_symm_apply.1 ha)).mono
        fun i ↦ (e i).lt_symm_apply.2,
      fun _ hb ↦ ((he _).eventually_const_lt (e₀.symm_apply_lt.1 hb)).mono
        fun i ↦ (e i).symm_apply_lt.2⟩

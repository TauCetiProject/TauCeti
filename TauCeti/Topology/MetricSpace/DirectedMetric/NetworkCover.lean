/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Defs
public import TauCeti.Topology.MetricSpace.DirectedMetric.Network
import Mathlib.Analysis.Real.Cardinality

/-!
# Graph covers of directed geodesic networks

When every path between the endpoints is geodesic, a family covering the network
must realize every spatial value at each interior time. This bound is sharp even
if the covering paths must themselves be geodesics. Paths here need no continuity.

For elapsed time on the real line this rules out a finite network graph in the
sense of Dauvergne, *The 27 geodesic networks in the directed landscape*, §1.
Even countably many edges would miss a point, since each edge occupies at most
one position at any given time.
-/

public section

open Set

namespace TauCeti

variable {X ι : Type*} {e : X × ℝ → X × ℝ → EReal} {x y : X} {s t : ℝ}

/-- At each interior time, any family of graphs covering the full network
takes every spatial value. The covering paths themselves can be arbitrary. -/
theorem surjective_eval_of_directedGeodesicNetwork_subset
    (h : ∀ γ : ℝ → X, γ s = x → γ t = y → IsDirectedGeodesic e γ s t)
    {γ : ι → ℝ → X}
    (hcover : directedGeodesicNetwork e (x, s) (y, t) ⊆ ⋃ i, {z | γ i z.2 = z.1})
    {r : ℝ} (hr : r ∈ Ioo s t) : Function.Surjective (fun i ↦ γ i r) := by
  rw [directedGeodesicNetwork_eq_of_forall x y (hr.1.trans hr.2) h] at hcover
  intro a
  exact mem_iUnion.mp (hcover (show (a, r) ∈ _ from
    Or.inr (Or.inr ⟨mem_univ _, hr⟩)))

/-- If every joining path is geodesic, the network is a union of geodesic graphs
indexed by `ι` exactly when `ι` admits a surjection onto the spatial type. -/
theorem directedGeodesicNetwork_eq_iUnion_iff (ι : Type*) (hst : s < t)
    (h : ∀ γ : ℝ → X, γ s = x → γ t = y → IsDirectedGeodesic e γ s t) :
    (∃ γ : ι → ℝ → X, (∀ i, γ i s = x ∧ γ i t = y ∧ IsDirectedGeodesic e (γ i) s t) ∧
      directedGeodesicNetwork e (x, s) (y, t) =
        ⋃ i, {z | z.2 ∈ Icc s t ∧ γ i z.2 = z.1}) ↔
      ∃ f : ι → X, Function.Surjective f := by
  constructor
  · rintro ⟨γ, -, heq⟩
    obtain ⟨r, hr⟩ := exists_between hst
    refine ⟨_, surjective_eval_of_directedGeodesicNetwork_subset h (γ := γ) ?_ hr⟩
    rw [heq]
    exact iUnion_mono fun _ _ hz ↦ hz.2
  rintro ⟨f, hf⟩
  let γ (i : ι) (r : ℝ) := if r = s then x else if r = t then y else f i
  have hg (i : ι) : γ i s = x ∧ γ i t = y ∧ IsDirectedGeodesic e (γ i) s t := by
    have hs : γ i s = x := by simp [γ]
    have ht : γ i t = y := by simp [γ, hst.ne']
    exact ⟨hs, ht, h _ hs ht⟩
  refine ⟨γ, hg, Subset.antisymm ?_ ?_⟩
  · rw [directedGeodesicNetwork_eq_of_forall x y hst h]
    obtain ⟨j, -⟩ := hf x
    rintro z (rfl | rfl | ⟨-, hs, ht⟩)
    · exact mem_iUnion.mpr ⟨j, left_mem_Icc.mpr hst.le, (hg j).1⟩
    · exact mem_iUnion.mpr ⟨j, right_mem_Icc.mpr hst.le, (hg j).2.1⟩
    obtain ⟨i, hi⟩ := hf z.1
    exact mem_iUnion.mpr ⟨i, ⟨hs.le, ht.le⟩, by simp [γ, hs.ne', ht.ne, hi]⟩
  · refine iUnion_subset fun i z hz ↦ mem_directedGeodesicNetwork_iff.mpr ?_
    exact ⟨hz.1, γ i, (hg i).1, (hg i).2.1, (hg i).2.2, hz.2⟩

/-- No countable family of path graphs covers the elapsed-time network on the real line,
even if each path is allowed to extend beyond the two endpoint times. -/
theorem directedGeodesicNetwork_elapsedTime_not_subset_iUnion [Countable ι]
    (x y : ℝ) (hst : s < t) (γ : ι → ℝ → ℝ) :
    ¬ directedGeodesicNetwork (fun p q : ℝ × ℝ ↦ ↑(q.2 - p.2)) (x, s) (y, t) ⊆
      ⋃ i, {z | γ i z.2 = z.1} := by
  intro hc
  obtain ⟨r, hr⟩ := exists_between hst
  have hs := surjective_eval_of_directedGeodesicNetwork_subset
    (γ := γ) (fun δ _ _ ↦ isDirectedGeodesic_sub Prod.snd δ hst) hc hr
  exact not_countable_univ (hs.range_eq ▸ countable_range (fun i ↦ γ i r))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Algebra.BigOperators.Fin

/-!
# Directed geodesic networks

For a cost given by a difference of potentials, partition sums telescope along every path.
In one spatial dimension the resulting network fills the open time strip, since continuous
paths can interpolate any intermediate point.

## References

* D. Dauvergne, *The 27 geodesic networks in the directed landscape*, §1.
-/

public section

open Set

namespace TauCeti

/-- The union of the space-time graphs of continuous directed geodesics from `p` to `q`,
including their endpoints. Only the restriction to the time interval matters. -/
@[expose] def directedGeodesicNetwork {X : Type*} [TopologicalSpace X] (e : X × ℝ → X × ℝ → EReal)
    (p q : X × ℝ) : Set (X × ℝ) :=
  {z | z.2 ∈ Icc p.2 q.2 ∧ ∃ γ : ℝ → X, ContinuousOn γ (Icc p.2 q.2) ∧
    IsDirectedGeodesic e γ p.2 q.2 ∧ γ p.2 = p.1 ∧ γ q.2 = q.1 ∧ γ z.2 = z.1}

/-- Potential differences give a negative directed metric on extending to space-time. -/
theorem isNegativeDirectedMetric_potential {X : Type*} (f : X × ℝ → ℝ) :
    IsNegativeDirectedMetric (spaceTimeExtension fun p q ↦ f q - f p) := by
  apply isNegativeDirectedMetric_spaceTimeExtension
  intro p q r _ _
  exact (sub_add_sub_cancel' _ _ _).le

/-- For a potential difference every path is a geodesic, even without continuity. -/
theorem isDirectedGeodesic_potential {X : Type*} (f : X × ℝ → ℝ)
    (γ : ℝ → X) {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic (spaceTimeExtension fun p q ↦ f q - f p) γ s t := by
  rw [isDirectedGeodesic_iff]
  refine le_antisymm (directedPathLength_le _ _ hst) (le_directedPathLength_iff.mpr ?_)
  intro n τ hτ hs ht
  let g := fun i ↦ f (γ (τ i), τ i)
  have step (i : Fin (n + 1)) :
      spaceTimeExtension (fun p q ↦ f q - f p) (γ (τ i.castSucc), τ i.castSucc)
        (γ (τ i.succ), τ i.succ) = ((g i.succ - g i.castSucc : ℝ) : EReal) :=
    spaceTimeExtension_of_lt (hτ Fin.castSucc_lt_succ)
  simp only [step, ← EReal.coe_finsetSum, Fin.sum_univ_succ_sub_castSucc]
  rw [spaceTimeExtension_of_lt (show (γ s, s).2 < (γ t, t).2 from hst)]
  simp [g, hs, ht]

/-- The network for any potential difference (in particular elapsed time, with `f = Prod.snd`)
contains every point strictly between the endpoint times and just the prescribed endpoints
at the two boundary times. -/
theorem directedGeodesicNetwork_potential (f : ℝ × ℝ → ℝ) {x y s t : ℝ} (hst : s < t) :
    directedGeodesicNetwork (spaceTimeExtension fun p q ↦ f q - f p) (x, s) (y, t) =
      insert (x, s) (insert (y, t) (univ ×ˢ Ioo s t)) := by
  ext ⟨z, r⟩
  constructor
  · rintro ⟨⟨hs : s ≤ r, ht : r ≤ t⟩, γ, _, _, hx : γ s = x, hy : γ t = y, hz : γ r = z⟩
    rcases hs.eq_or_lt with rfl | h
    · exact Or.inl (Prod.ext (hz.symm.trans hx) rfl)
    rcases ht.eq_or_lt with rfl | k
    · exact Or.inr (Or.inl (Prod.ext (hz.symm.trans hy) rfl))
    exact Or.inr (Or.inr ⟨mem_univ _, h, k⟩)
  · intro hz
    let γ := fun u : ℝ ↦ z + max (r - u) 0 / (r - s) * (x - z) +
      max (u - r) 0 / (t - r) * (y - z)
    have hc : Continuous γ := by unfold γ; fun_prop
    have hr : s ≤ r ∧ r ≤ t := by
      rcases hz with h | h | ⟨_, h, k⟩
      · simp_all [hst.le]
      · simp_all [hst.le]
      exact ⟨h.le, k.le⟩
    refine ⟨hr, γ, hc.continuousOn, isDirectedGeodesic_potential f γ hst, ?_, ?_, ?_⟩
    · rcases hr.1.eq_or_lt with h | h
      · have : z = x := by simpa [← h, hst.ne] using hz
        simp [γ, h, this]
      simp [γ, max_eq_left (sub_nonneg.mpr h.le), max_eq_right (sub_nonpos.mpr h.le),
        (sub_pos.mpr h).ne']
    · rcases hr.2.eq_or_lt with h | h
      · have : z = y := by simpa [h, hst.ne'] using hz
        simp [γ, h, this]
      simp [γ, max_eq_left (sub_nonneg.mpr h.le), max_eq_right (sub_nonpos.mpr h.le),
        (sub_pos.mpr h).ne']
    · simp [γ]

end TauCeti

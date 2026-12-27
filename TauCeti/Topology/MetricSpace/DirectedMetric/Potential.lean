/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Network
import Mathlib.Data.EReal.BigOperators
import TauCeti.Algebra.BigOperators.Fin

/-!
# Geodesics for differences of potentials

When the forward cost is the increment of a real potential, every partition sum
telescopes. Every path is therefore a geodesic, and the network fills the open
time strip together with the prescribed endpoints. Taking the potential to be
the time coordinate gives the elapsed-time example.
-/

public section

open Set

namespace TauCeti

variable {X : Type*} (u : X × ℝ → ℝ)

/-- Forward potential increments give a negative directed metric after extension. -/
theorem isNegativeDirectedMetric_spaceTimeExtension_sub :
    IsNegativeDirectedMetric (spaceTimeExtension fun p q ↦ u q - u p) := by
  apply isNegativeDirectedMetric_spaceTimeExtension
  intro p q r _ _
  rw [add_comm, sub_add_sub_cancel]

/-- All paths are geodesics for potential increments, even discontinuous ones. -/
theorem isDirectedGeodesic_spaceTimeExtension_sub (γ : ℝ → X) {s t : ℝ} (hst : s < t) :
    IsDirectedGeodesic (spaceTimeExtension fun p q ↦ u q - u p) γ s t := by
  apply (isDirectedGeodesic_iff_forall_sum_eq
    (isNegativeDirectedMetric_spaceTimeExtension_sub u).triangle hst).mpr
  intro n τ hτ hs ht
  let v (i : Fin (n + 2)) := u (γ (τ i), τ i)
  rw [spaceTimeExtension_of_lt (p := (γ s, s)) (q := (γ t, t)) hst]
  calc
    _ = ∑ i : Fin (n + 1), ((v i.succ - v i.castSucc : ℝ) : EReal) :=
      Finset.sum_congr rfl fun i _ ↦ spaceTimeExtension_of_lt (hτ Fin.castSucc_lt_succ)
    _ = _ := by
      rw [← EReal.coe_finsetSum, Fin.sum_univ_succ_sub_castSucc]
      simp only [v, hs, ht]

/-- For potential increments, every spatial point occurs at every intermediate time.
Only the prescribed endpoints occur on the boundary of the strip. -/
theorem directedGeodesicNetwork_spaceTimeExtension_sub {p q : X × ℝ} (h : p.2 < q.2) :
    directedGeodesicNetwork (spaceTimeExtension fun a b ↦ u b - u a) p q =
      {z | z = p ∨ z = q ∨ z.2 ∈ Ioo p.2 q.2} := by
  ext z
  rw [mem_directedGeodesicNetwork_iff]
  constructor
  · rintro ⟨⟨hl, hr⟩, γ, hp, hq, -, hz⟩
    obtain he | hl := hl.eq_or_lt
    · exact Or.inl (Prod.ext (hz.symm.trans (he ▸ hp)) he.symm)
    obtain he | hr := hr.eq_or_lt
    · exact Or.inr (Or.inl (Prod.ext (hz.symm.trans (he.symm ▸ hq)) he))
    exact Or.inr (Or.inr ⟨hl, hr⟩)
  · intro hz
    let γ (r : ℝ) := if r = p.2 then p.1 else if r = q.2 then q.1 else z.1
    have hp : γ p.2 = p.1 := by simp [γ]
    have hq : γ q.2 = q.1 := by simp [γ, h.ne']
    refine ⟨?_, γ, hp, hq, isDirectedGeodesic_spaceTimeExtension_sub u γ h, ?_⟩
    · rcases hz with rfl | rfl | hmid
      · exact left_mem_Icc.mpr h.le
      · exact right_mem_Icc.mpr h.le
      · exact Ioo_subset_Icc_self hmid
    · rcases hz with rfl | rfl | hmid
      · exact hp
      · exact hq
      · simp [γ, hmid.1.ne', hmid.2.ne]

end TauCeti

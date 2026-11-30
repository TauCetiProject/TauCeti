/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Topology.MetricSpace.Holder

/-!
# Locally Lipschitz functions with compact support

Compact support turns local Lipschitz estimates into a global estimate.
-/

public section

open Metric Set
open scoped NNReal Topology

/-- A locally Lipschitz function with compact support is Lipschitz. -/
theorem LocallyLipschitz.exists_lipschitzWith_of_hasCompactSupport
    {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [Zero E] {f : X → E}
    (hf : LocallyLipschitz f) (hs : HasCompactSupport f) : ∃ K, LipschitzWith K f := by
  classical
  have hlocal (x : X) : ∃ r > 0, ∃ K, LipschitzOnWith K f (ball x r) := by
    obtain ⟨K, U, hU, hK⟩ := hf x
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    exact ⟨r, hr, K, hK.mono hrU⟩
  choose r hr K hK using hlocal
  have hcover : tsupport f ⊆ ⋃ x, ball x (r x) :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩
  obtain ⟨s, hscover⟩ := hs.isCompact.elim_finite_subcover
    (fun x ↦ ball x (r x)) (fun _ ↦ isOpen_ball) hcover
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : {x // x ∈ s} ↦ ball (i : X) (r i))
    hs.isCompact (fun _ ↦ isOpen_ball) (by simpa only [iUnion_subtype] using hscover)
  obtain ⟨C, hC⟩ := isBounded_range_iff.mp (hs.isCompact_range hf.continuous).isBounded
  have hclose (x y : X) (hx : x ∈ tsupport f) (hxy : dist x y < δ) :
      dist (f x) (f y) ≤ (s.sup K : ℝ≥0) * dist x y := by
    obtain ⟨i, hi⟩ := hball x hx
    exact ((hK i).dist_le_mul x (hi (mem_ball_self hδ)) y
      (hi (mem_ball.mpr ((dist_comm y x).trans_lt hxy)))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.le_sup i.property) dist_nonneg)
  have hholder := HolderOnWith.of_dist_lt_of_dist_le (f := f) (s := univ)
    (K := s.sup K) (D := C.toNNReal) (δ := ⟨δ, hδ.le⟩) (r := 1)
    (by exact hδ) ?_ (fun x _ y _ ↦ (hC x y).trans (Real.le_coe_toNNReal C))
  · exact ⟨_, holderWith_one.mp (holderOnWith_univ.mp hholder)⟩
  · intro x _ y _ hxy
    simp only [NNReal.coe_one, Real.rpow_one]
    by_cases hx : x ∈ tsupport f
    · exact hclose x y hx hxy
    · by_cases hy : y ∈ tsupport f
      · simpa only [dist_comm y x, dist_comm (f y) (f x)] using
          hclose y x hy ((dist_comm y x).trans_lt hxy)
      · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy, dist_self]
        positivity

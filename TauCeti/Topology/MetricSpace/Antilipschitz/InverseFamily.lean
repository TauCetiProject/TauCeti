/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuity of inverses of a family of antilipschitz maps

A uniform inverse Lipschitz bound in the parameter gives joint continuity of the inverse
on a product in the image. Only the base dependence at each fixed parameter needs to be
continuous.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti

/-- A lower bound on increments of a real function gives an inverse Lipschitz bound on
an arbitrary subset of the line. -/
theorem antilipschitzWith_domRestrict_of_sub_le_mul_sub {I : Set ℝ} {v : ℝ → ℝ} {K : ℝ≥0}
    (h : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → t - s ≤ K * (v t - v s)) :
    AntilipschitzWith K (I.domRestrict v) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro s t
  simp only [Subtype.dist_eq, domRestrict_apply, Real.dist_eq]
  rcases le_total (t : ℝ) s with hts | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact (h t t.property s s.property hts).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) K.coe_nonneg)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), abs_sub_comm (v s)]
    exact (h s s.property t t.property hst).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) K.coe_nonneg)

/-- If the maps `t ↦ v t x` are uniformly antilipschitz and each `x ↦ v t x` is continuous,
any family of right inverses on a common set of values is jointly continuous there. -/
theorem continuousOn_inverseFamily_of_antilipschitzWith
    {X A Y : Type*} [TopologicalSpace X] [PseudoMetricSpace A] [PseudoMetricSpace Y]
    {S : Set X} {I : Set A} {H : Set Y} {v : A → X → Y} {T : X × Y → A} {K : ℝ≥0}
    (hc : ∀ t ∈ I, ContinuousOn (v t) S)
    (hsep : ∀ x ∈ S, AntilipschitzWith K (I.domRestrict (fun t ↦ v t x)))
    (hT : ∀ z ∈ S ×ˢ H, T z ∈ I ∧ v (T z) z.1 = z.2) : ContinuousOn T (S ×ˢ H) := by
  intro z hz
  have hmap : MapsTo (Prod.fst : X × Y → X) (S ×ˢ H) S := fun _ hw ↦ hw.1
  have hleaf : ContinuousWithinAt (fun w : X × Y ↦ v (T z) w.1) (S ×ˢ H) z :=
    ((hc _ (hT z hz).1).comp continuousOn_fst hmap) z hz
  have hlim : Tendsto (fun w : X × Y ↦ (K : ℝ) * dist w.2 (v (T z) w.1))
      (𝓝[S ×ˢ H] z) (𝓝 0) := by
    have h := (continuous_snd.continuousWithinAt.dist hleaf).const_mul (K : ℝ)
    simpa only [(hT z hz).2, dist_self, mul_zero] using h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with w hw
  have h := (hsep w.1 hw.1).le_mul_dist ⟨_, (hT w hw).1⟩ ⟨_, (hT z hz).1⟩
  simpa only [Subtype.dist_eq, domRestrict_apply, (hT w hw).2] using h

end TauCeti

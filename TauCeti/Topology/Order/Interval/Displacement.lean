/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field

/-!
# Sampling intervals away from their endpoints

Dilations sufficiently close to one from above sample a symmetric open interval through its
half-open version, excluding both endpoint signs. Applying this to finitely many coordinates
and endpoints permits sampling symmetric frequency cubes away from their boundaries.
-/

open Filter Set
open scoped Topology

public section

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [TopologicalSpace 𝕜] [OrderTopology 𝕜]

/-- Dilations sufficiently close to one from above sample a symmetric open interval through
its half-open version, avoiding both endpoints. -/
theorem eventually_mul_mem_Ico_iff_abs_lt (x a : 𝕜) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (1 : 𝕜),
      (-a ≤ t * x ∧ t * x < a ↔ |x| < a) ∧ t * x ≠ -a ∧ t * x ≠ a := by
  by_cases hx : |x| < a
  · have hcont : Continuous (fun t : 𝕜 ↦ |t * x|) := by fun_prop
    have hnear : ∀ᶠ t in 𝓝[>] (1 : 𝕜), |t * x| < a :=
      ((hcont.continuousAt (x := 1)).eventually
        (gt_mem_nhds (by simpa using hx))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear] with t ht
    have ht' := abs_lt.mp ht
    exact ⟨iff_of_true ⟨ht'.1.le, ht'.2⟩ hx, ht'.1.ne', ht'.2.ne⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hgt : a < |t * x| := by
      rw [abs_mul, abs_of_pos ht0]
      exact (le_of_not_gt hx).trans_lt (lt_mul_of_one_lt_left (ha.trans_le
        (le_of_not_gt hx)) ht)
    have hnot : ¬ (-a ≤ t * x ∧ t * x < a) := by
      intro h
      exact (not_le_of_gt hgt) (abs_le.mpr ⟨h.1, h.2.le⟩)
    refine ⟨iff_of_false hnot hx, ?_, ?_⟩
    · intro heq
      simp [heq, abs_of_pos ha] at hgt
    · intro heq
      simp [heq, abs_of_pos ha] at hgt

end TauCeti

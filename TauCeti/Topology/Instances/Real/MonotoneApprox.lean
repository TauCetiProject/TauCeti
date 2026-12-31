/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.MetricSpace.Infsep

/-!
# Monotone approximation of finitely many real points

A finite subset of the closure of `E ⊆ ℝ` admits a monotone map into `E` that moves each point
by an arbitrarily small amount. Applying this map to interval endpoints preserves the
nonoverlap of a finite family of intervals.
-/

public section

namespace TauCeti

variable {E : Set ℝ}

/-- The points of a finite subset `S` of the closure of `E` can be moved by less than `η` into
`E` by a map that is monotone on `S`. -/
theorem exists_monotoneOn_approx_of_subset_closure {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ closure E)
    {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, (∀ x ∈ S, φ x ∈ E ∧ |φ x - x| < η) ∧ MonotoneOn φ S := by
  obtain ⟨ρ, hρ, hsep⟩ := S.finite_toSet.exists_pos_forall_eq_of_dist_lt (Set.injOn_id _)
  let η' := min η (ρ / 2)
  have hη' : 0 < η' := lt_min hη (half_pos hρ)
  choose! φ hφE hφ using fun x (hx : x ∈ closure E) => Metric.mem_closure_iff.1 hx η' hη'
  refine ⟨φ, fun x hx => ⟨hφE x (hS hx), ?_⟩, fun x hx y hy hxy => ?_⟩
  · rw [← Real.dist_eq, dist_comm]
    exact (hφ x (hS hx)).trans_le (min_le_left _ _)
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h₁ := hφ x (hS hx)
  have h₂ := hφ y (hS hy)
  rw [Real.dist_eq, abs_sub_lt_iff] at h₁ h₂
  by_contra! hrev
  apply hlt.ne (hsep x hx y hy ?_)
  rw [id_eq, id_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)]
  linarith [show η' ≤ ρ / 2 from min_le_right _ _]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
import Mathlib.Data.EReal.BigOperators

/-!
# Squared elapsed time

Squaring forward time differences gives a negative directed metric on the line.
On space-time its pullback along the time coordinate assigns positive value to
every forward pair, but subdivision drives the length of every path to zero.
-/

public section

namespace TauCeti

/-- Squared elapsed time, with backwards travel assigned minus infinity. -/
noncomputable def squaredTime (s t : ℝ) : EReal :=
  if s ≤ t then ↑((t - s) ^ 2) else ⊥

/-- The square is superadditive on nonnegative increments. -/
theorem isNegativeDirectedMetric_squaredTime : IsNegativeDirectedMetric squaredTime where
  self s := by simp [squaredTime]
  ne_top s t := by
    unfold squaredTime
    split
    · exact EReal.coe_ne_top _
    · exact bot_ne_top
  triangle s r t := by
    by_cases h : s ≤ r
    · by_cases k : r ≤ t
      · simp only [squaredTime, ite_eq_left h, ite_eq_left k, ite_eq_left (h.trans k),
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
      · simp [squaredTime, k]
    · simp [squaredTime, h]

variable {X : Type*}

/-- Equal subdivisions into n + 1 pieces bound the length by the endpoint cost
divided by n + 1, regardless of the spatial coordinate. -/
theorem directedPathLength_squaredTime_le (γ : ℝ → X) {s t : ℝ} (hst : s < t) (n : ℕ) :
    directedPathLength (fun p q => squaredTime p.2 q.2) γ s t ≤
      ↑((t - s) ^ 2 / ((n : ℝ) + 1) : ℝ) := by
  let d := (t - s) / ((n : ℝ) + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hst) (by positivity)
  let τ (i : Fin (n + 2)) := s + i.val * d
  have hm : StrictMono τ := fun i j hij =>
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) _
  have ht : τ (Fin.last (n + 1)) = t := by
    simp only [τ, Fin.val_last, Nat.cast_add, Nat.cast_one, d]
    field_simp
    ring
  refine (directedPathLength_le_sum (γ := γ) hm (by simp [τ]) ht).trans ?_
  have step (i : Fin (n + 1)) : squaredTime (τ i.castSucc) (τ i.succ) = ↑(d ^ 2) := by
    rw [squaredTime, ite_eq_left (hm (Fin.castSucc_lt_succ (i := i))).le]
    simp only [τ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring_nf
  simp only [step]
  rw [← EReal.coe_finsetSum, EReal.coe_le_coe_iff, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  unfold d
  exact le_of_eq (by field_simp)

/-- Every path has zero length for squared elapsed time on a forward interval. -/
theorem directedPathLength_squaredTime (γ : ℝ → X) {s t : ℝ} (hst : s < t) :
    directedPathLength (fun p q => squaredTime p.2 q.2) γ s t = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨ε, hε, he⟩ := EReal.exists_between_coe_real h
    have hp : 0 < ε := by exact_mod_cast hε
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) ^ 2 / ε)
    have hlt : (t - s) ^ 2 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hp).mp (hn.trans (lt_add_one _))
    exact (he.trans_le (directedPathLength_squaredTime_le γ hst n)).not_ge
      (EReal.coe_le_coe_iff.mpr hlt.le)
  · refine le_directedPathLength_iff.mpr fun n τ hm _ _ => Finset.sum_nonneg fun i _ => ?_
    rw [squaredTime, ite_eq_left (hm (Fin.castSucc_lt_succ (i := i))).le]
    exact EReal.coe_nonneg.mpr (sq_nonneg _)

/-- No path realizes the endpoint value. For non-increasing endpoints the length
is positive infinity because there are no admissible partitions. -/
theorem not_isDirectedGeodesic_squaredTime (γ : ℝ → X) (s t : ℝ) :
    ¬ IsDirectedGeodesic (fun p q => squaredTime p.2 q.2) γ s t := by
  rw [isDirectedGeodesic_iff]
  by_cases hst : s < t
  · rw [directedPathLength_squaredTime γ hst, squaredTime, ite_eq_left hst.le]
    exact (EReal.coe_pos.mpr (pow_pos (sub_pos.mpr hst) 2)).ne
  · intro h
    apply isNegativeDirectedMetric_squaredTime.ne_top s t
    rw [← h]
    apply top_unique
    refine le_directedPathLength_iff.mpr fun n τ hm hs ht => ?_
    have hlt := hm (show (0 : Fin (n + 2)) < Fin.last (n + 1) from Nat.succ_pos n)
    rw [hs, ht] at hlt
    exact (hst hlt).elim

end TauCeti

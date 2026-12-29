/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.DirectedMetric.Geodesic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Order.Interval.Set.RealGrid

/-!
# Dirichlet length and kinetic energy

Two applications of the mean value theorem express the error on each chord as its
duration times a squared difference of velocities. Uniform continuity controls the
total error even as the number of chords grows.
-/

public section

open Set MeasureTheory Filter Topology

namespace TauCeti

variable {s t : ℝ} {γ v : ℝ → ℝ}

private theorem chord_error {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn γ (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt γ (v x) x)
    (hF : ContinuousOn F (Icc a b)) (hF' : ∀ x ∈ Ioo a b, HasDerivAt F (v x ^ 2) x) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b,
      dirichletMetric (γ a, a) (γ b, b) =
        ((-(F b - F a) + (v x - v y) ^ 2 * (b - a) : ℝ) : EReal) := by
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope γ v hab hc hd
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope (fun z ↦ F z - 2 * v y * γ z)
    (fun z ↦ v z ^ 2 - 2 * v y * v z) hab (hF.sub (continuousOn_const.mul hc))
    (fun z hz ↦ (hF' z hz).sub ((hd z hz).const_mul _))
  refine ⟨x, hx, y, hy, ?_⟩
  rw [dirichletMetric_of_lt hab, EReal.coe_eq_coe_iff]
  have hn := sub_ne_zero.mpr hab.ne'
  replace ex := (eq_div_iff hn).mp ex
  dsimp only
  rw [ey] at ex ⊢
  field_simp at ex ⊢
  linear_combination -ex

/-- A partition sum for the Dirichlet metric exceeds the negative energy by a sum of
squared velocity differences weighted by the lengths of the partition intervals. -/
theorem exists_sum_dirichletMetric_eq_integral_add
    (hc : ContinuousOn γ (Icc s t)) (hd : ∀ x ∈ Ioo s t, HasDerivAt γ (v x) x)
    (hv : ContinuousOn v (Icc s t)) {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : StrictMono τ) (hs : τ 0 = s) (ht : τ (Fin.last n) = t) :
    ∃ x y : Fin n → ℝ, (∀ i, x i ∈ Ioo (τ i.castSucc) (τ i.succ)) ∧
      (∀ i, y i ∈ Ioo (τ i.castSucc) (τ i.succ)) ∧
      (∑ i : Fin n, dirichletMetric (γ (τ i.castSucc), τ i.castSucc)
        (γ (τ i.succ), τ i.succ)) =
        ((-(∫ r in s..t, v r ^ 2) +
          ∑ i : Fin n, (v (x i) - v (y i)) ^ 2 * (τ i.succ - τ i.castSucc) : ℝ) : EReal) := by
  let F (z : ℝ) := ∫ r in s..z, v r ^ 2
  have hst : s ≤ t := hs ▸ ht ▸ hτ.monotone (Fin.zero_le (Fin.last n))
  have hv₂ : ContinuousOn (fun r ↦ v r ^ 2) (Icc s t) := hv.pow 2
  have hF : ContinuousOn F (Icc s t) := by
    have hi := hv₂.integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le hst] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval hi
  have hF' (z : ℝ) (hz : z ∈ Ioo s t) : HasDerivAt F (v z ^ 2) z := by
    have hz' := Icc_mem_nhds hz.1 hz.2
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hv₂.mono (Icc_subset_Icc le_rfl hz.2.le)).intervalIntegrable_of_Icc hz.1.le
    · rw [← nhdsWithin_eq_nhds.mpr hz']
      exact hv₂.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z
    · exact hv₂.continuousAt hz'
  have step (i : Fin n) : ∃ x ∈ Ioo (τ i.castSucc) (τ i.succ),
      ∃ y ∈ Ioo (τ i.castSucc) (τ i.succ),
        dirichletMetric (γ (τ i.castSucc), τ i.castSucc) (γ (τ i.succ), τ i.succ) =
          ((-(F (τ i.succ) - F (τ i.castSucc)) +
            (v x - v y) ^ 2 * (τ i.succ - τ i.castSucc) : ℝ) : EReal) := by
    have ha : s ≤ τ i.castSucc := hs ▸ hτ.monotone (Fin.zero_le _)
    have hb : τ i.succ ≤ t := ht ▸ hτ.monotone (Fin.le_last _)
    exact chord_error (v := v) (hτ i.castSucc_lt_succ) (hc.mono (Icc_subset_Icc ha hb))
      (fun z hz ↦ hd z (Ioo_subset_Ioo ha hb hz)) (hF.mono (Icc_subset_Icc ha hb))
      (fun z hz ↦ hF' z (Ioo_subset_Ioo ha hb hz))
  choose x hx y hy he using step
  refine ⟨x, y, hx, hy, ?_⟩
  simp only [he, ← EReal.coe_finsetSum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_succ_sub_castSucc (fun i ↦ F (τ i)), hs, ht]
  simp [F]

/-- The directed length of a continuously differentiable real path for the Dirichlet
metric is minus its kinetic energy. Only interior derivatives are required. -/
theorem directedPathLength_dirichletMetric_eq_neg_integral (hst : s < t)
    (hc : ContinuousOn γ (Icc s t)) (hd : ∀ x ∈ Ioo s t, HasDerivAt γ (v x) x)
    (hv : ContinuousOn v (Icc s t)) :
    directedPathLength dirichletMetric γ s t = ↑(-(∫ r in s..t, v r ^ 2)) := by
  apply le_antisymm
  · let E := -(∫ r in s..t, v r ^ 2)
    have lim : Tendsto (fun ε : ℝ ↦ ((E + ε ^ 2 * (t - s) : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 (E : EReal)) := by
      rw [EReal.tendsto_coe]
      have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := E)).add ((hid.pow 2).mul_const (t - s))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hv) ε hε
    obtain ⟨n, τ, hτ, hs, ht, hm⟩ := Real.exists_strictMono_subdivision_mesh_lt hst hδ
    obtain ⟨x, y, hx, hy, he⟩ := exists_sum_dirichletMetric_eq_integral_add hc hd hv hτ hs ht
    refine (directedPathLength_le_sum hτ hs ht).trans ?_
    rw [he, EReal.coe_le_coe_iff]
    apply add_le_add_right
    have tel := Fin.sum_univ_succ_sub_castSucc τ
    rw [hs, ht] at tel
    rw [← tel, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (hτ i.castSucc_lt_succ).le)
    have sub : Ioo (τ i.castSucc) (τ i.succ) ⊆ Icc s t :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc (hs ▸ hτ.monotone (Fin.zero_le _))
        (ht ▸ hτ.monotone (Fin.le_last _)))
    have hxy : dist (x i) (y i) < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2, hm i]
    have h := hu _ (sub (hx i)) _ (sub (hy i)) hxy
    rw [Real.dist_eq] at h
    exact sq_le_sq.mpr (h.le.trans (le_abs_self _))
  · refine le_directedPathLength_iff.mpr fun n τ hτ hs ht ↦ ?_
    obtain ⟨x, y, _, _, he⟩ := exists_sum_dirichletMetric_eq_integral_add hc hd hv hτ hs ht
    rw [he, EReal.coe_le_coe_iff]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hτ i.castSucc_lt_succ).le))

end TauCeti

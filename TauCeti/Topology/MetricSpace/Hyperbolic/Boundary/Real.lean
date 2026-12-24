/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Isometry
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Gromov boundary of the real line

A sequence of real numbers converges at infinity if and only if it tends to `+∞` or to `-∞`, so the
Gromov boundary of the real line has exactly two points.
-/

public section

open Filter Topology

namespace Metric

/-- Two real sequences are equivalent at infinity if both tend to `+∞`. -/
theorem equivalentAtInfinity_real_of_tendsto_atTop {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hy : Tendsto y atTop atTop) : EquivalentAtInfinity x y :=
  (equivalentAtInfinity_iff 0).2 <| tendsto_atTop_mono
    (fun n ↦ by grind [gromovProduct_real_zero (x n) (y n)]) (tendsto_inf_atTop _ hx hy)

/-- Two real sequences are equivalent at infinity if both tend to `-∞`. -/
theorem equivalentAtInfinity_real_of_tendsto_atBot {x y : ℕ → ℝ} (hx : Tendsto x atTop atBot)
    (hy : Tendsto y atTop atBot) : EquivalentAtInfinity x y :=
  (IsometryEquiv.neg ℝ).isometry.equivalentAtInfinity_comp_iff.1
    (equivalentAtInfinity_real_of_tendsto_atTop (tendsto_neg_atBot_atTop.comp hx)
      (tendsto_neg_atBot_atTop.comp hy))

/-- A sequence of real numbers converges at infinity if and only if it tends to `+∞` or to `-∞`. -/
theorem convergesAtInfinity_real_iff {x : ℕ → ℝ} :
    ConvergesAtInfinity x ↔ Tendsto x atTop atTop ∨ Tendsto x atTop atBot := by
  have htop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : ConvergesAtInfinity x := by
    refine (convergesAtInfinity_iff 0).2 (tendsto_atTop_mono
      (fun n ↦ by grind [gromovProduct_real_zero (x n.1) (x n.2)])
      (tendsto_inf_atTop _ (hx.comp (tendsto_fst.mono_left prod_atTop_atTop_eq.ge))
        (hx.comp (tendsto_snd.mono_left prod_atTop_atTop_eq.ge))))
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- From some index `N` on, all terms have the same sign.
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 ((hx.tendsto 0).eventually_gt_atTop 0)
    have hdist := hx.tendsto_dist 0
    simp only [gromovProduct_real_zero] at hN
    rcases le_total (x N) 0 with h0 | h0
    · refine .inr (tendsto_neg_atTop_iff.1 (hdist.congr' ?_))
      filter_upwards [eventually_ge_atTop N] with n hn
      grind [hN N n le_rfl hn, Real.dist_eq]
    · refine .inl (hdist.congr' ?_)
      filter_upwards [eventually_ge_atTop N] with n hn
      grind [hN N n le_rfl hn, Real.dist_eq]
  · rintro (hx | hx)
    · exact htop hx
    · exact (IsometryEquiv.neg ℝ).isometry.convergesAtInfinity_comp_iff.1
        (htop (tendsto_neg_atBot_atTop.comp hx))

/-- The Gromov boundary of the real line has exactly two points: the class of the sequences that
tend to `+∞` and the class of those that tend to `-∞`. -/
theorem natCard_gromovBoundary_real : Nat.card (GromovBoundary ℝ) = 2 := by
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  refine Nat.card_eq_two_iff.2 ⟨.mk _ (convergesAtInfinity_real_iff.2 (.inl htop)),
    .mk _ (convergesAtInfinity_real_iff.2 (.inr hbot)), fun h ↦ ?_, ?_⟩
  · -- The Gromov products `(n | -n)_0` vanish.
    have h := ((GromovBoundary.mk_eq_mk_iff isHyperbolicWith_real.isGromovHyperbolic).1 h).tendsto 0
    simp [gromovProduct_real_zero, not_tendsto_const_atTop] at h
  · refine Set.eq_univ_of_forall fun ξ ↦ ?_
    cases ξ with | mk x hx
    rcases convergesAtInfinity_real_iff.1 hx with hx' | hx'
    · exact .inl (GromovBoundary.mk_eq_mk
        (equivalentAtInfinity_real_of_tendsto_atTop hx' htop))
    · exact .inr (GromovBoundary.mk_eq_mk
        (equivalentAtInfinity_real_of_tendsto_atBot hx' hbot))

end Metric

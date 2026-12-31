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
Gromov boundary of the real line has exactly two points, the classes of `n ↦ n` and of `n ↦ -n`.

A geodesic ray `ρ : ℝ≥0 → X` carries the real result to `X`: it converges at infinity along every
sequence of times that tends to infinity, and any two such sequences of times give sequences that
are equivalent at infinity.
-/

public section

open Filter Topology
open scoped NNReal

namespace Metric

/-- Two real sequences are equivalent at infinity if both tend to `+∞`. -/
theorem equivalentAtInfinity_real_of_tendsto_atTop {x y : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hy : Tendsto y atTop atTop) : EquivalentAtInfinity x y :=
  (equivalentAtInfinity_iff 0).2 (tendsto_gromovProduct_real_of_tendsto_atTop 0 hx hy)

/-- Two real sequences are equivalent at infinity if both tend to `-∞`. -/
theorem equivalentAtInfinity_real_of_tendsto_atBot {x y : ℕ → ℝ} (hx : Tendsto x atTop atBot)
    (hy : Tendsto y atTop atBot) : EquivalentAtInfinity x y :=
  (isometry_neg (G := ℝ)).equivalentAtInfinity_comp_iff.1
    (equivalentAtInfinity_real_of_tendsto_atTop (tendsto_neg_atBot_atTop.comp hx)
      (tendsto_neg_atBot_atTop.comp hy))

/-- A sequence of real numbers converges at infinity if and only if it tends to `+∞` or to `-∞`. -/
theorem convergesAtInfinity_real_iff {x : ℕ → ℝ} :
    ConvergesAtInfinity x ↔ Tendsto x atTop atTop ∨ Tendsto x atTop atBot := by
  have htop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : ConvergesAtInfinity x :=
    (convergesAtInfinity_iff 0).2 (tendsto_gromovProduct_real_of_tendsto_atTop 0
      (hx.comp (tendsto_fst.mono_left prod_atTop_atTop_eq.ge))
      (hx.comp (tendsto_snd.mono_left prod_atTop_atTop_eq.ge)))
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- From some index `N` on, all terms have the same sign.
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 ((hx.tendsto 0).eventually_gt_atTop 0)
    have hdist := hx.tendsto_dist 0
    simp only [gromovProduct_real] at hN
    rcases le_total (x N) 0 with h0 | h0
    · refine .inr (tendsto_neg_atTop_iff.1 (hdist.congr' ?_))
      filter_upwards [eventually_ge_atTop N] with n hn
      grind [hN N n le_rfl hn, Real.dist_eq]
    · refine .inl (hdist.congr' ?_)
      filter_upwards [eventually_ge_atTop N] with n hn
      grind [hN N n le_rfl hn, Real.dist_eq]
  · rintro (hx | hx)
    · exact htop hx
    · exact (isometry_neg (G := ℝ)).convergesAtInfinity_comp_iff.1
        (htop (tendsto_neg_atBot_atTop.comp hx))

/-! ### Geodesic rays -/

section Ray

variable {X : Type*} [PseudoMetricSpace X] {ρ : ℝ≥0 → X} {u v : ℕ → ℝ≥0}

/-- A geodesic ray converges at infinity along every sequence of times that tends to infinity. -/
theorem _root_.Isometry.convergesAtInfinity_comp_of_tendsto_atTop (hρ : Isometry ρ)
    (hu : Tendsto u atTop atTop) : ConvergesAtInfinity (ρ ∘ u) :=
  hρ.convergesAtInfinity_comp_iff.2 <| NNReal.isometry_coe.convergesAtInfinity_comp_iff.1 <|
    convergesAtInfinity_real_iff.2 (.inl (NNReal.tendsto_coe_atTop.2 hu))

/-- A geodesic ray defines a sequence `n ↦ ρ n` that converges at infinity. -/
theorem _root_.Isometry.convergesAtInfinity_nnreal_natCast (hρ : Isometry ρ) :
    ConvergesAtInfinity fun n : ℕ ↦ ρ n :=
  hρ.convergesAtInfinity_comp_of_tendsto_atTop tendsto_natCast_atTop_atTop

/-- The sequences along a geodesic ray at any two sequences of times that tend to infinity are
equivalent at infinity. -/
theorem _root_.Isometry.equivalentAtInfinity_comp_of_tendsto_atTop (hρ : Isometry ρ)
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    EquivalentAtInfinity (ρ ∘ u) (ρ ∘ v) :=
  hρ.equivalentAtInfinity_comp_iff.2 <| NNReal.isometry_coe.equivalentAtInfinity_comp_iff.1 <|
    equivalentAtInfinity_real_of_tendsto_atTop (NNReal.tendsto_coe_atTop.2 hu)
      (NNReal.tendsto_coe_atTop.2 hv)

end Ray

/-! ### The two boundary points -/

/-- A real sequence defines the same point of the Gromov boundary as `n ↦ n` if and only if it tends
to `+∞`. -/
theorem GromovBoundary.mk_eq_mk_natCast_iff {x : ℕ → ℝ} {hx : ConvergesAtInfinity x}
    {hn : ConvergesAtInfinity fun n : ℕ ↦ (n : ℝ)} :
    mk x hx = mk (fun n : ℕ ↦ (n : ℝ)) hn ↔ Tendsto x atTop atTop := by
  refine ⟨fun h ↦ ?_, fun h ↦
    mk_eq_mk (equivalentAtInfinity_real_of_tendsto_atTop h tendsto_natCast_atTop_atTop)⟩
  have h := ((mk_eq_mk_iff isHyperbolicWith_real.isGromovHyperbolic).1 h).tendsto 0
  -- A positive Gromov product `(x n | n)_0` is at most `x n`.
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  grind [gromovProduct_real, Nat.cast_nonneg (α := ℝ) n]

/-- A real sequence defines the same point of the Gromov boundary as `n ↦ -n` if and only if it
tends to `-∞`. -/
theorem GromovBoundary.mk_eq_mk_neg_natCast_iff {x : ℕ → ℝ} {hx : ConvergesAtInfinity x}
    {hn : ConvergesAtInfinity fun n : ℕ ↦ -(n : ℝ)} :
    mk x hx = mk (fun n : ℕ ↦ -(n : ℝ)) hn ↔ Tendsto x atTop atBot := by
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  refine ⟨fun h ↦ (convergesAtInfinity_real_iff.1 hx).resolve_left fun hx' ↦ ?_, fun h ↦
    mk_eq_mk (equivalentAtInfinity_real_of_tendsto_atBot h hbot)⟩
  have hn' := convergesAtInfinity_real_iff.2 (.inl tendsto_natCast_atTop_atTop)
  exact hbot.not_tendsto disjoint_atBot_atTop
    ((mk_eq_mk_natCast_iff (hn := hn')).1 (h.symm.trans (mk_eq_mk_natCast_iff.2 hx')))

/-- The Gromov boundary of the real line has exactly two points. The sequences that define them are
described by `Metric.GromovBoundary.mk_eq_mk_natCast_iff` and
`Metric.GromovBoundary.mk_eq_mk_neg_natCast_iff`. -/
theorem natCard_gromovBoundary_real : Nat.card (GromovBoundary ℝ) = 2 := by
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  refine Nat.card_eq_two_iff.2 ⟨.mk _ (convergesAtInfinity_real_iff.2 (.inl htop)),
    .mk _ (convergesAtInfinity_real_iff.2 (.inr hbot)), fun h ↦ ?_, ?_⟩
  · exact htop.not_tendsto disjoint_atTop_atBot (GromovBoundary.mk_eq_mk_neg_natCast_iff.1 h)
  · refine Set.eq_univ_of_forall fun ξ ↦ ?_
    cases ξ with | mk x hx
    exact (convergesAtInfinity_real_iff.1 hx).imp GromovBoundary.mk_eq_mk_natCast_iff.2
      GromovBoundary.mk_eq_mk_neg_natCast_iff.2

end Metric

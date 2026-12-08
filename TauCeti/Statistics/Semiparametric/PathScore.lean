/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.RNDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Path scores

A path of measures `Q : ℝ → Measure X` through `P = Q 0`, all dominated by a measure `ν`, is
*differentiable in quadratic mean* at `0` from the right with *score* `g : X → ℝ` when
`t⁻¹ ‖√q_t - √q_0 - (t / 2) g √q_0‖_{L²(ν)} → 0` as `t ↓ 0`,
where `q_t` is the real-valued density of `Q t` with respect to `ν`
(van der Vaart, (25.13)). The norm is `MeasureTheory.eLpNorm`, with values in `ℝ≥0∞`, so that a
remainder that is not square integrable, or not almost everywhere strongly measurable, has
infinite norm. The limit is one-sided, and the values of `Q t` for `t < 0` play no role.

For a path of finite measures a path score is square integrable for `Q 0`, and it has mean zero
when the total mass of `Q t` is constant for small `t > 0`: the classes of `√q_t` in `L²(ν)` have
right derivative `(1 / 2) g √q_0` at `0`, and the derivative of their squared norm, the total
mass, is `⟪√q_0, g √q_0⟫ = ∫ g ∂(Q 0)`. The score is unique up to `Q 0`-null sets and does not
depend on the dominating measure. No measurability of the score is assumed anywhere: it follows
from the definition.

## Main definitions

* `MeasureTheory.Measure.pathScoreRemainder ν Q g t`: the remainder
  `√q_t - √q_0 - (t / 2) g √q_0`.
* `MeasureTheory.Measure.HasPathScore ν Q g`: the path `Q` has score `g` relative to `ν`.

## Main results

* `MeasureTheory.Measure.HasPathScore.memLp`,
  `MeasureTheory.Measure.HasPathScore.integral_eq_zero`,
  `MeasureTheory.Measure.HasPathScore.memLp_integral_eq_zero`: a path score is in `L²(Q 0)` and
  has mean zero (van der Vaart, Lemma 25.14, first assertion).
* `MeasureTheory.Measure.HasPathScore.hasDerivWithinAt_toLp_sqrt_toReal_rnDeriv`: the classes of
  the root densities have right derivative `(1 / 2) g √q_0` in `L²(ν)`.
* `MeasureTheory.Measure.HasPathScore.ae_eq`: two path scores of one path agree
  `Q 0`-almost everywhere.
* `MeasureTheory.Measure.hasPathScore_iff_of_absolutelyContinuous_of_forall`,
  `MeasureTheory.Measure.hasPathScore_iff_of_absolutelyContinuous`: the path scores do not depend
  on the dominating measure.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  (25.13), p. 362, and Lemma 25.14, p. 363.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Measure

variable {X : Type*} {mX : MeasurableSpace X} {ν ν' : Measure X} {Q : ℝ → Measure X}
  {g g' : X → ℝ}

/-- The remainder `√q_t - √q_0 - (t / 2) g √q_0` of the root density of `Q t` with respect to
`ν` at its first-order expansion with score `g`. -/
noncomputable def pathScoreRemainder (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) (t : ℝ)
    (x : X) : ℝ :=
  √((Q t).rnDeriv ν x).toReal - √((Q 0).rnDeriv ν x).toReal -
    t / 2 * g x * √((Q 0).rnDeriv ν x).toReal

theorem pathScoreRemainder_apply (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) (t : ℝ)
    (x : X) :
    pathScoreRemainder ν Q g t x = √((Q t).rnDeriv ν x).toReal - √((Q 0).rnDeriv ν x).toReal -
      t / 2 * g x * √((Q 0).rnDeriv ν x).toReal :=
  (rfl)

/-- The path `t ↦ Q t` is differentiable in quadratic mean at `0` from the right with score `g`,
relative to the measure `ν` dominating every `Q t`: the remainder
`√q_t - √q_0 - (t / 2) g √q_0` is `o(t)` in `L²(ν)` as `t ↓ 0`. The remainder is measured by
`MeasureTheory.eLpNorm`, so a remainder that is not square integrable is never small. -/
def HasPathScore (ν : Measure X) (Q : ℝ → Measure X) (g : X → ℝ) : Prop :=
  (∀ t, Q t ≪ ν) ∧
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathScoreRemainder ν Q g t) 2 ν)
      (𝓝[>] 0) (𝓝 0)

theorem hasPathScore_iff :
    HasPathScore ν Q g ↔ (∀ t, Q t ≪ ν) ∧
      Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (fun x ↦
        √((Q t).rnDeriv ν x).toReal - √((Q 0).rnDeriv ν x).toReal -
          t / 2 * g x * √((Q 0).rnDeriv ν x).toReal) 2 ν) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

namespace HasPathScore

/-- Every measure of a path with a score relative to `ν` is absolutely continuous with respect
to `ν`. -/
theorem absolutelyContinuous (h : HasPathScore ν Q g) (t : ℝ) : Q t ≪ ν :=
  h.1 t

/-- The remainder of a path with a score is `o(t)` in `L²(ν)` as `t ↓ 0`. -/
theorem tendsto_eLpNorm_pathScoreRemainder (h : HasPathScore ν Q g) :
    Tendsto (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathScoreRemainder ν Q g t) 2 ν)
      (𝓝[>] 0) (𝓝 0) :=
  h.2

/-- The remainder of a path with a score is square integrable for all small `t > 0`. -/
theorem eventually_memLp_pathScoreRemainder (h : HasPathScore ν Q g) :
    ∀ᶠ t in 𝓝[>] 0, MemLp (pathScoreRemainder ν Q g t) 2 ν := by
  filter_upwards [h.tendsto_eLpNorm_pathScoreRemainder.eventually_lt_const zero_lt_one,
    self_mem_nhdsWithin] with t ht ht0
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  rw [htop, ENNReal.mul_top (by simpa using ht0)] at ht
  exact not_top_lt ht

/-- For a path of finite measures with score `g`, the function `√q_0 * g` is in `L²(ν)`. -/
theorem memLp_sqrt_toReal_rnDeriv_mul [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g) :
    MemLp (fun x ↦ √((Q 0).rnDeriv ν x).toReal * g x) 2 ν := by
  obtain ⟨t, hR, ht⟩ := (h.eventually_memLp_pathScoreRemainder.and self_mem_nhdsWithin).exists
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hdiff : MemLp (fun x ↦ 2 / t * (((fun x ↦ √((Q t).rnDeriv ν x).toReal) -
      fun x ↦ √((Q 0).rnDeriv ν x).toReal) - pathScoreRemainder ν Q g t) x) 2 ν :=
    MemLp.const_mul (((memLp_two_sqrt_toReal_rnDeriv (Q t) ν).sub
      (memLp_two_sqrt_toReal_rnDeriv (Q 0) ν)).sub hR) (2 / t)
  refine MemLp.ae_eq (.of_forall fun x ↦ ?_) hdiff
  simp only [Pi.sub_apply, pathScoreRemainder_apply]
  field_simp
  ring

/-- **A path score is square integrable.** For a path of finite measures, a score is in
`L²(Q 0)` (van der Vaart, Lemma 25.14). -/
theorem memLp [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g) :
    MemLp g 2 (Q 0) :=
  (memLp_two_sqrt_toReal_rnDeriv_smul_iff (h.absolutelyContinuous 0)).mp
    h.memLp_sqrt_toReal_rnDeriv_mul

/-- **The root densities are differentiable in `L²`.** For a path of finite measures with score
`g`, the classes of the root densities `√q_t` in `L²(ν)` have right derivative `(1 / 2) g √q_0`
at `0`. -/
theorem hasDerivWithinAt_toLp_sqrt_toReal_rnDeriv [∀ t, IsFiniteMeasure (Q t)]
    (h : HasPathScore ν Q g) :
    HasDerivWithinAt (fun t ↦ (memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _)
      ((2 : ℝ)⁻¹ • h.memLp_sqrt_toReal_rnDeriv_mul.toLp _) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto]
  refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    h.tendsto_eLpNorm_pathScoreRemainder).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr (le_of_lt ht)
  have hfun : ((fun x ↦ √((Q t).rnDeriv ν x).toReal) - fun x ↦ √((Q 0).rnDeriv ν x).toReal) -
      t • (2 : ℝ)⁻¹ • (fun x ↦ √((Q 0).rnDeriv ν x).toReal * g x) =
        pathScoreRemainder ν Q g t := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pathScoreRemainder_apply]
    ring
  rw [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht0, sub_zero,
    Real.norm_of_nonneg (le_of_lt ht), ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul,
    ← MemLp.toLp_sub, ← MemLp.toLp_sub, Lp.norm_toLp, hfun]

/-- **A path score has mean zero.** For a path of finite measures whose total mass is constant
for small `t > 0`, a score has integral `0` for `Q 0` (van der Vaart, Lemma 25.14). -/
theorem integral_eq_zero [SigmaFinite ν] [∀ t, IsFiniteMeasure (Q t)] (h : HasPathScore ν Q g)
    (hmass : ∀ᶠ t in 𝓝[>] 0, Q t univ = Q 0 univ) : ∫ x, g x ∂Q 0 = 0 := by
  have hsq (t : ℝ) : ‖(memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _‖ ^ 2 = (Q t).real univ :=
    norm_sq_toLp_sqrt_toReal_rnDeriv (h.absolutelyContinuous t)
  -- The squared norm of the root density is the total mass, which is constant near `0`.
  have hconst : HasDerivWithinAt
      (fun t ↦ ‖(memLp_two_sqrt_toReal_rnDeriv (Q t) ν).toLp _‖ ^ 2) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) ((Q 0).real univ)).congr_of_eventuallyEq
      (hmass.mono fun t ht ↦ (hsq t).trans (by rw [measureReal_def, ht, measureReal_def])) (hsq 0)
  have hzero := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _
    h.hasDerivWithinAt_toLp_sqrt_toReal_rnDeriv.norm_sq.Ioi_of_Ici hconst
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul,
    L2.inner_def] at hzero
  refine Eq.trans ?_ hzero
  rw [← integral_rnDeriv_smul (h.absolutelyContinuous 0)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_sqrt_toReal_rnDeriv (Q 0) ν).coeFn_toLp,
    h.memLp_sqrt_toReal_rnDeriv_mul.coeFn_toLp] with x h₁ h₂
  simp only [h₁, h₂, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_right_comm, Real.mul_self_sqrt ENNReal.toReal_nonneg]

/-- **A path score is square integrable with mean zero** (van der Vaart, Lemma 25.14, first
assertion): a score of a path of probability measures is in `L²(Q 0)` and has integral `0` for
`Q 0`. -/
theorem memLp_integral_eq_zero [SigmaFinite ν] [∀ t, IsProbabilityMeasure (Q t)]
    (h : HasPathScore ν Q g) : MemLp g 2 (Q 0) ∧ ∫ x, g x ∂Q 0 = 0 :=
  ⟨h.memLp, h.integral_eq_zero (.of_forall fun t ↦ by rw [measure_univ, measure_univ])⟩

/-- **Uniqueness of the path score.** Two scores of one path agree `Q 0`-almost everywhere. -/
theorem ae_eq [SigmaFinite ν] [SigmaFinite (Q 0)] (h : HasPathScore ν Q g)
    (h' : HasPathScore ν Q g') : g =ᵐ[Q 0] g' := by
  -- The two remainders differ by `(t / 2) (g' - g) √q_0`.
  have hbound : ∀ᶠ t in 𝓝[>] 0,
      ENNReal.ofReal 2⁻¹ * eLpNorm (fun x ↦ √((Q 0).rnDeriv ν x).toReal • (g' x - g x)) 2 ν ≤
        ENNReal.ofReal t⁻¹ * eLpNorm (pathScoreRemainder ν Q g t) 2 ν +
          ENNReal.ofReal t⁻¹ * eLpNorm (pathScoreRemainder ν Q g' t) 2 ν := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hfun : (fun x ↦ √((Q 0).rnDeriv ν x).toReal • (g' x - g x)) =
        (2 / t) • (pathScoreRemainder ν Q g t - pathScoreRemainder ν Q g' t) := by
      funext x
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pathScoreRemainder_apply]
      field_simp
      ring
    have hc : ENNReal.ofReal 2⁻¹ * ‖2 / t‖ₑ = ENNReal.ofReal t⁻¹ := by
      rw [Real.eNorm_eq_ofReal (div_nonneg zero_le_two (le_of_lt ht)),
        ← ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc,
        inv_mul_cancel₀ (two_ne_zero' ℝ), one_div]
    rw [hfun, eLpNorm_const_smul, ← mul_assoc, hc, ← mul_add]
    gcongr
    exact eLpNorm_sub_le one_le_two
  have hlim := h.tendsto_eLpNorm_pathScoreRemainder.add h'.tendsto_eLpNorm_pathScoreRemainder
  rw [add_zero] at hlim
  have hzero := le_antisymm (ge_of_tendsto hlim hbound) zero_le
  have hD : eLpNorm (fun x ↦ g' x - g x) 2 (Q 0) = 0 := by
    rw [← eLpNorm_two_sqrt_toReal_rnDeriv_smul (h.absolutelyContinuous 0)]
    exact (mul_eq_zero.mp hzero).resolve_left (by simp)
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hD] with x hx
  exact (sub_eq_zero.mp hx).symm

end HasPathScore

/-! ### Change of the dominating measure -/

section Dominating

variable [SigmaFinite ν] [SigmaFinite ν'] [∀ t, SigmaFinite (Q t)]

/-- If every `Q t` is dominated by `ν`, the remainder relative to another measure `ν'` is
`√(dν/dν')` times the remainder relative to `ν`, almost everywhere for `ν'`. -/
theorem pathScoreRemainder_ae_eq_sqrt_toReal_rnDeriv_smul (hQ : ∀ t, Q t ≪ ν) (g : X → ℝ)
    (t : ℝ) :
    pathScoreRemainder ν' Q g t =ᵐ[ν']
      fun x ↦ √(ν.rnDeriv ν' x).toReal • pathScoreRemainder ν Q g t x := by
  filter_upwards [sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv (κ := ν') (hQ t),
    sqrt_toReal_rnDeriv_mul_sqrt_toReal_rnDeriv (κ := ν') (hQ 0)] with x ht h0
  rw [pathScoreRemainder_apply, pathScoreRemainder_apply, ← ht, ← h0, smul_eq_mul]
  ring

/-- If `ν ≪ ν'` and every `Q t` is dominated by `ν`, the remainders relative to `ν` and to `ν'`
have the same `L²` norm. -/
theorem eLpNorm_pathScoreRemainder_of_absolutelyContinuous (hν : ν ≪ ν') (hQ : ∀ t, Q t ≪ ν)
    (g : X → ℝ) (t : ℝ) :
    eLpNorm (pathScoreRemainder ν' Q g t) 2 ν' = eLpNorm (pathScoreRemainder ν Q g t) 2 ν := by
  rw [eLpNorm_congr_ae (pathScoreRemainder_ae_eq_sqrt_toReal_rnDeriv_smul hQ g t),
    eLpNorm_two_sqrt_toReal_rnDeriv_smul hν]

/-- If `ν ≪ ν'` and every `Q t` is dominated by `ν`, the path scores relative to `ν` and to `ν'`
coincide. -/
theorem hasPathScore_iff_of_absolutelyContinuous_of_forall (hν : ν ≪ ν') (hQ : ∀ t, Q t ≪ ν) :
    HasPathScore ν Q g ↔ HasPathScore ν' Q g := by
  have hnorm := eLpNorm_pathScoreRemainder_of_absolutelyContinuous hν hQ g
  refine ⟨fun h ↦ ⟨fun t ↦ (hQ t).trans hν, ?_⟩, fun h ↦ ⟨hQ, ?_⟩⟩
  · simpa only [hnorm] using h.tendsto_eLpNorm_pathScoreRemainder
  · simpa only [hnorm] using h.tendsto_eLpNorm_pathScoreRemainder

/-- **Independence of the dominating measure.** If every `Q t` is absolutely continuous with
respect to both `ν` and `ν'`, the path scores relative to `ν` and to `ν'` coincide: both are the
path scores relative to `ν + ν'`. -/
theorem hasPathScore_iff_of_absolutelyContinuous (hQ : ∀ t, Q t ≪ ν) (hQ' : ∀ t, Q t ≪ ν') :
    HasPathScore ν Q g ↔ HasPathScore ν' Q g := by
  rw [hasPathScore_iff_of_absolutelyContinuous_of_forall (AbsolutelyContinuous.rfl.add_right ν') hQ,
    hasPathScore_iff_of_absolutelyContinuous_of_forall (AbsolutelyContinuous.rfl.add_right' ν) hQ']

end Dominating

end MeasureTheory.Measure

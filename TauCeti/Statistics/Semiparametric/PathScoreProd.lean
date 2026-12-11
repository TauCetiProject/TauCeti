/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Scores of product paths

If `t ↦ Q₁ t` and `t ↦ Q₂ t` are paths of finite measures with path scores `g₁` and `g₂`
relative to σ-finite reference measures `ν₁` and `ν₂`, then the product path
`t ↦ Q₁ t ⊗ Q₂ t` has path score `(x, y) ↦ g₁ x + g₂ y` relative to `ν₁ ⊗ ν₂`
(van der Vaart, §25.3). Neither score need be measurable.

With `a_t = √(dQ₁ t/dν₁)` and `b_t = √(dQ₂ t/dν₂)`, the square-root density of `Q₁ t ⊗ Q₂ t` is
`a_t ⊗ b_t`, and the remainder of the product path splits as

  `r₁(t) ⊗ b_t + (t / 2) (g₁ a_0) ⊗ (b_t - b_0) + a_0 ⊗ r₂(t)`,

with `r₁`, `r₂` the remainders of the two paths. The `L²` seminorm of a tensor product is the
product of the seminorms, `‖b_t‖ ≤ ‖b_0‖ + ‖b_t - b_0‖` and `‖b_t - b_0‖ → 0`, so the normalized
remainder tends to `0`.

## Main results

* `MeasureTheory.Measure.HasPathScore.prod`: the product of two paths with path scores `g₁`, `g₂`
  has path score `(x, y) ↦ g₁ x + g₂ y` relative to the product reference measure.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  pp. 362–364.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

namespace HasPathScore

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν₁ : Measure X} {ν₂ : Measure Y}
  {Q₁ : ℝ → Measure X} {Q₂ : ℝ → Measure Y} {g₁ : X → ℝ} {g₂ : Y → ℝ}

/-- The remainder of the product path, as a sum of three tensor products, almost everywhere for
the product reference measure. -/
private theorem pathRemainder_prod_ae_eq [SigmaFinite ν₁] [SigmaFinite ν₂]
    [∀ t, SFinite (Q₁ t)] [∀ t, SFinite (Q₂ t)]
    (h₁ : HasPathScore ν₁ Q₁ g₁) (h₂ : HasPathScore ν₂ Q₂ g₂) (t : ℝ) :
    pathRemainder (ν₁.prod ν₂) (fun t ↦ (Q₁ t).prod (Q₂ t)) (fun z ↦ g₁ z.1 + g₂ z.2) t
      =ᵐ[ν₁.prod ν₂] (fun z ↦ pathRemainder ν₁ Q₁ g₁ t z.1 • √((Q₂ t).rnDeriv ν₂ z.2).toReal) +
        (t / 2) • (fun z ↦ (g₁ z.1 * √((Q₁ 0).rnDeriv ν₁ z.1).toReal) •
          (√((Q₂ t).rnDeriv ν₂ z.2).toReal - √((Q₂ 0).rnDeriv ν₂ z.2).toReal)) +
        fun z ↦ √((Q₁ 0).rnDeriv ν₁ z.1).toReal • pathRemainder ν₂ Q₂ g₂ t z.2 := by
  -- The density of `Q₁ s ⊗ Q₂ s` is the product of the densities.
  have hrn (s : ℝ) : ((Q₁ s).prod (Q₂ s)).rnDeriv (ν₁.prod ν₂) =ᵐ[ν₁.prod ν₂]
      fun z ↦ (Q₁ s).rnDeriv ν₁ z.1 * (Q₂ s).rnDeriv ν₂ z.2 := by
    rw [prod_eq_withDensity_mul_rnDeriv (h₁.absolutelyContinuous s) (h₂.absolutelyContinuous s)]
    exact rnDeriv_withDensity _ (((Q₁ s).measurable_rnDeriv ν₁).comp measurable_fst |>.mul
      (((Q₂ s).measurable_rnDeriv ν₂).comp measurable_snd))
  filter_upwards [hrn t, hrn 0] with z ht h0
  simp only [pathRemainder_apply, ht, h0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, Real.sqrt_mul ENNReal.toReal_nonneg]
  ring

/-- The `L²` seminorm of the remainder of the product path is at most
`‖r₁(t)‖ ‖b_t‖ + |t / 2| ‖g₁ a_0‖ ‖b_t - b_0‖ + ‖a_0‖ ‖r₂(t)‖`. -/
private theorem eLpNorm_pathRemainder_prod_le [SigmaFinite ν₁] [SigmaFinite ν₂]
    [∀ t, SFinite (Q₁ t)] [∀ t, SFinite (Q₂ t)]
    (h₁ : HasPathScore ν₁ Q₁ g₁) (h₂ : HasPathScore ν₂ Q₂ g₂) (t : ℝ) :
    eLpNorm (pathRemainder (ν₁.prod ν₂) (fun t ↦ (Q₁ t).prod (Q₂ t)) (fun z ↦ g₁ z.1 + g₂ z.2) t)
        2 (ν₁.prod ν₂) ≤
      eLpNorm (pathRemainder ν₁ Q₁ g₁ t) 2 ν₁ *
          eLpNorm (fun y ↦ √((Q₂ t).rnDeriv ν₂ y).toReal) 2 ν₂ +
        ‖t / 2‖ₑ * (eLpNorm (fun x ↦ g₁ x * √((Q₁ 0).rnDeriv ν₁ x).toReal) 2 ν₁ *
          eLpNorm (fun y ↦ √((Q₂ t).rnDeriv ν₂ y).toReal - √((Q₂ 0).rnDeriv ν₂ y).toReal) 2 ν₂) +
        eLpNorm (fun x ↦ √((Q₁ 0).rnDeriv ν₁ x).toReal) 2 ν₁ *
          eLpNorm (pathRemainder ν₂ Q₂ g₂ t) 2 ν₂ := by
  have hb (s : ℝ) : AEStronglyMeasurable (fun y ↦ √((Q₂ s).rnDeriv ν₂ y).toReal) ν₂ :=
    ((Q₂ s).measurable_rnDeriv ν₂).ennreal_toReal.sqrt.aestronglyMeasurable
  rw [eLpNorm_congr_ae (pathRemainder_prod_ae_eq h₁ h₂ t)]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans
    (add_le_add (TauCeti.eLpNorm_prod_smul h₁.aestronglyMeasurable_pathRemainder (hb t)).le
      ?_)) (TauCeti.eLpNorm_prod_smul
        ((Q₁ 0).measurable_rnDeriv ν₁).ennreal_toReal.sqrt.aestronglyMeasurable
        h₂.aestronglyMeasurable_pathRemainder).le)
  rw [eLpNorm_const_smul]
  exact mul_le_mul' le_rfl
    (TauCeti.eLpNorm_prod_smul h₁.aestronglyMeasurable_mul_sqrt ((hb t).sub (hb 0))).le

/-- **Scores of product paths.** If the paths `Q₁` and `Q₂` of finite measures have path scores
`g₁` and `g₂` relative to σ-finite reference measures `ν₁` and `ν₂`, then the product path
`t ↦ Q₁ t ⊗ Q₂ t` has path score `(x, y) ↦ g₁ x + g₂ y` relative to `ν₁ ⊗ ν₂`. -/
theorem prod [SigmaFinite ν₁] [SigmaFinite ν₂] [∀ t, IsFiniteMeasure (Q₁ t)]
    [∀ t, IsFiniteMeasure (Q₂ t)] (h₁ : HasPathScore ν₁ Q₁ g₁) (h₂ : HasPathScore ν₂ Q₂ g₂) :
    HasPathScore (ν₁.prod ν₂) (fun t ↦ (Q₁ t).prod (Q₂ t)) (fun z ↦ g₁ z.1 + g₂ z.2) := by
  refine ⟨fun t ↦ (h₁.absolutelyContinuous t).prod (h₂.absolutelyContinuous t), ?_⟩
  -- Write `A = ‖a_0‖`, `B = ‖b_0‖`, `G = ‖g₁ a_0‖`, `D t = ‖b_t - b_0‖` and `r₁ t`, `r₂ t` for
  -- the normalized remainders of the two paths.
  obtain ⟨A, hA, hAt⟩ : ∃ A, A = eLpNorm (fun x ↦ √((Q₁ 0).rnDeriv ν₁ x).toReal) 2 ν₁ ∧ A ≠ ∞ :=
    ⟨_, rfl, (memLp_two_sqrt_toReal_rnDeriv (Q₁ 0) ν₁).eLpNorm_lt_top.ne⟩
  obtain ⟨B, hB, hBt⟩ : ∃ B, B = eLpNorm (fun y ↦ √((Q₂ 0).rnDeriv ν₂ y).toReal) 2 ν₂ ∧ B ≠ ∞ :=
    ⟨_, rfl, (memLp_two_sqrt_toReal_rnDeriv (Q₂ 0) ν₂).eLpNorm_lt_top.ne⟩
  obtain ⟨G, hG, hGt⟩ : ∃ G,
      G = eLpNorm (fun x ↦ g₁ x * √((Q₁ 0).rnDeriv ν₁ x).toReal) 2 ν₁ ∧ G ≠ ∞ :=
    ⟨_, rfl, h₁.memLp_mul_sqrt.eLpNorm_lt_top.ne⟩
  set D := fun t : ℝ ↦
    eLpNorm (fun y ↦ √((Q₂ t).rnDeriv ν₂ y).toReal - √((Q₂ 0).rnDeriv ν₂ y).toReal) 2 ν₂
  set r₁ := fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder ν₁ Q₁ g₁ t) 2 ν₁
  set r₂ := fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder ν₂ Q₂ g₂ t) 2 ν₂
  have hle : ∀ t > (0 : ℝ), ENNReal.ofReal t⁻¹ * eLpNorm (pathRemainder (ν₁.prod ν₂)
      (fun t ↦ (Q₁ t).prod (Q₂ t)) (fun z ↦ g₁ z.1 + g₂ z.2) t) 2 (ν₁.prod ν₂) ≤
      r₁ t * (B + D t) + 2⁻¹ * G * D t + A * r₂ t := by
    intro t ht
    -- `‖b_t‖ ≤ ‖b_0‖ + ‖b_t - b_0‖`
    have hbt : eLpNorm (fun y ↦ √((Q₂ t).rnDeriv ν₂ y).toReal) 2 ν₂ ≤ B + D t := by
      rw [hB]
      refine le_of_eq_of_le (congrArg (eLpNorm · 2 ν₂) ?_) (eLpNorm_add_le one_le_two)
      funext y
      simp only [Pi.add_apply, add_sub_cancel]
    have hc : ENNReal.ofReal t⁻¹ * ‖t / 2‖ₑ = 2⁻¹ := by
      rw [Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity),
        show t⁻¹ * (t / 2) = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    refine (mul_le_mul' le_rfl (eLpNorm_pathRemainder_prod_le h₁ h₂ t)).trans ?_
    rw [← hA, ← hG, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hc, mul_left_comm _ A, ← mul_assoc]
    gcongr
  have hD := h₂.tendsto_eLpNorm_sqrt_sub
  have hlim := ((ENNReal.Tendsto.mul h₁.tendsto (Or.inr (ENNReal.add_ne_top.2
    ⟨hBt, ENNReal.zero_ne_top⟩)) (tendsto_const_nhds.add hD) (Or.inr ENNReal.zero_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := 2⁻¹ * G) hD
      (Or.inr (ENNReal.mul_ne_top (by simp) hGt)))).add
    (ENNReal.Tendsto.const_mul h₂.tendsto (Or.inr hAt))
  simp only [mul_zero, zero_mul, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) (eventually_nhdsWithin_of_forall hle)

end HasPathScore

end MeasureTheory.Measure

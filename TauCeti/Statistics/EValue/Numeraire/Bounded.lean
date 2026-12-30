/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Statistics.EValue.Class
public import TauCeti.Statistics.EValue.Utility.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Komlos
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Numeraires for a bounded utility

Let `U` be a utility of an e-value which is bounded above, `P` a finite measure, and `𝓔` a class of
functions with values in `[0, ∞]`, for example the e-variables for a set of measures of mass at most
`1`. This file proves that some `X ∈ 𝓔` maximizes the expected utility `∫ U(X) dP`, and that every
maximizer satisfies the first-order condition of optimality: for all `Y ∈ 𝓔`, the integral of
`U'(X) (Y - X)` with respect to `P` is at most `0`, and is not `-∞`. So `X` is a *numeraire* of `𝓔`
for `U` and `P`. No measure dominates the null hypothesis, and the expected utility of `Y` may be
`-∞`.

A utility is nondecreasing, so it is bounded above by a real number if and only if `U ∞ ≠ ⊤`. This
is the form of the hypothesis in this file. The bounded logarithms `TauCeti.EVarUtility.boundedLog`
satisfy it.

For the proofs, the utility is replaced with its loss `U ∞ - U x`, which has values in `[0, ∞]`. The
first-order condition is the limit of the tangent inequality at the mixtures of `X` and `Y`, as the
weight of `Y` tends to `0`.

## Main results

* `TauCeti.IsEVarClass.exists_isMaxOn_erealIntegral`: a class has an element of greatest expected
  utility.
* `TauCeti.EVarUtility.lintegral_deriv_mul_self_ne_top_of_isMaxOn`,
  `TauCeti.EVarUtility.lintegral_deriv_mul_le_of_isMaxOn`: if `X` maximizes the expected utility in
  a convex set which contains `1`, then `∫⁻ U'(X) Y ≤ ∫⁻ U'(X) X < ∞` for every `Y` in the set.
* `TauCeti.EVarUtility.erealIntegral_deriv_mul_sub_ne_bot_of_isMaxOn`,
  `TauCeti.EVarUtility.erealIntegral_deriv_mul_sub_nonpos_of_isMaxOn`: the same condition, for the
  extended integral of `U'(X) (Y - X)`, which is at most `0` and is not `-∞`.
* `TauCeti.IsEVarClass.exists_forall_erealIntegral_deriv_mul_sub`: a class has an element which
  satisfies the first-order condition.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043, Lemmas 2.9 and 2.10.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {U : EVarUtility} {P : Measure 𝓧}
  {X Y : 𝓧 → ℝ≥0∞} {𝓔 : Set (𝓧 → ℝ≥0∞)}

namespace EVarUtility

/-! ### The loss of a bounded utility -/

/-- The loss of a utility at `x`, for a utility which is finite at `∞`: the difference between its
greatest value `U ∞` and `U x`. -/
private noncomputable def loss (U : EVarUtility) (x : ℝ≥0∞) : ℝ≥0∞ := (U ∞ - U x).toENNReal

/-- The greatest value of a utility which is finite at `∞` is a real number. -/
private theorem exists_coe_eq_top (hU : U ∞ ≠ ⊤) : ∃ c : ℝ, U ∞ = c :=
  ⟨_, (EReal.coe_toReal hU (U.ne_bot ENNReal.top_ne_zero)).symm⟩

private theorem coe_loss (hU : U ∞ ≠ ⊤) (x : ℝ≥0∞) : (U.loss x : EReal) = U ∞ - U x :=
  EReal.coe_toENNReal ((EReal.sub_nonneg (.inl hU) (.inl (U.ne_bot ENNReal.top_ne_zero))).2
    (OrderHomClass.mono U le_top))

private theorem loss_top (hU : U ∞ ≠ ⊤) : U.loss ∞ = 0 := by
  rw [loss, EReal.sub_self hU (U.ne_bot ENNReal.top_ne_zero), EReal.toENNReal_zero]

private theorem antitone_loss (U : EVarUtility) : Antitone U.loss := fun _ _ h ↦
  EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (OrderHomClass.mono U h))

private theorem continuous_loss (hU : U ∞ ≠ ⊤) : Continuous U.loss := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  unfold loss
  rw [hc]
  exact EReal.continuous_toENNReal.comp ((EReal.continuous_coe_sub c).comp (map_continuous U))

private theorem loss_ne_top (hU : U ∞ ≠ ⊤) {x : ℝ≥0∞} (hx : x ≠ 0) : U.loss x ≠ ∞ := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  rw [loss, EReal.toENNReal_ne_top_iff, hc, sub_eq_add_neg]
  exact EReal.add_ne_top (EReal.coe_ne_top c) (by simpa using U.ne_bot hx)

/-- A utility which is finite at `∞` is its greatest value minus its loss. -/
private theorem apply_eq_sub_loss (hU : U ∞ ≠ ⊤) (x : ℝ≥0∞) : U x = U ∞ - U.loss x := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  rw [coe_loss hU, hc, sub_eq_add_neg, EReal.neg_coe_sub, add_comm, EReal.sub_add_cancel]

/-- The loss is convex. -/
private theorem loss_add_le (hU : U ∞ ≠ ⊤) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = 1)
    (x y : ℝ≥0∞) : U.loss (a * x + b * y) ≤ a * U.loss x + b * U.loss y := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have h := U.concaveOn.2 (mem_univ x) (mem_univ y) (zero_le (a := a)) (zero_le (a := b))
    (by exact_mod_cast hab)
  have hab' : (a : ℝ) + b = 1 := by exact_mod_cast hab
  rw [EReal.nnreal_smul_def, EReal.nnreal_smul_def, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul, apply_eq_sub_loss hU x, apply_eq_sub_loss hU y,
    apply_eq_sub_loss hU (a * x + b * y), hc] at h
  generalize U.loss (a * x + b * y) = w at h ⊢
  rcases eq_or_ne (U.loss x) ∞ with hx | hx
  · simp [hx, ENNReal.mul_top ha]
  rcases eq_or_ne (U.loss y) ∞ with hy | hy
  · simp [hy, ENNReal.mul_top hb]
  lift U.loss x to ℝ≥0 using hx with u
  lift U.loss y to ℝ≥0 using hy with v
  have hw : w ≠ ∞ := by
    rintro rfl
    rw [EReal.coe_ennreal_top, EReal.sub_top, le_bot_iff] at h
    norm_cast at h
  lift w to ℝ≥0 using hw
  norm_cast at h ⊢
  simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  rw [← NNReal.coe_le_coe]
  push_cast
  linear_combination h - c * hab'

/-- The tangent inequality for the loss at a mixture `w = a x + b y`, in `[0, ∞]`. The two
differences are truncated, so one of the terms with the derivative is `0`. -/
private theorem loss_add_mul_deriv_le (hU : U ∞ ≠ ⊤) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b = 1) (x y : ℝ≥0∞) :
    U.loss (a * x + b * y) + b * ((U.deriv (a * x + b * y)).toENNReal * (y - x)) ≤
      U.loss x + b * ((U.deriv (a * x + b * y)).toENNReal * (x - y)) := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  rcases eq_or_ne (a * x + b * y) ∞ with htop | htop
  · simp [htop, loss_top hU, U.deriv_top_eq_zero hU]
  rcases eq_or_ne (a * x + b * y) 0 with h0 | h0
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by simpa [ha, hb] using h0
    simp
  have hx : x ≠ ∞ := by rintro rfl; simp [ENNReal.mul_top ha] at htop
  have hy : y ≠ ∞ := by rintro rfl; simp [ENNReal.mul_top hb] at htop
  rcases eq_or_ne (U.loss x) ∞ with hlx | hlx
  · simp [hlx]
  have h := U.le_add_deriv_mul_sub_of_ne h0 htop (x := x)
  rw [apply_eq_sub_loss hU x, apply_eq_sub_loss hU (a * x + b * y), hc,
    ← EReal.coe_toENNReal (U.deriv_nonneg (a * x + b * y))] at h
  have hd : (U.deriv (a * x + b * y)).toENNReal ≠ ∞ :=
    EReal.toENNReal_ne_top_iff.2 (U.deriv_ne_top h0)
  have hlw := loss_ne_top hU h0
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  generalize (U.deriv (a * x + b * y)).toENNReal = d at h hd ⊢
  generalize U.loss (a * x + b * y) = lw at h hlw ⊢
  generalize U.loss x = lx at h hlx ⊢
  lift d to ℝ≥0 using hd
  lift lw to ℝ≥0 using hlw
  lift lx to ℝ≥0 using hlx
  have hab' : (a : ℝ) = 1 - b := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hab
  norm_cast at h ⊢
  simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  push_cast [hab'] at h
  rw [← NNReal.coe_le_coe]
  rcases le_total x y with hxy | hxy <;> push_cast [tsub_eq_zero_of_le hxy, NNReal.coe_sub hxy] <;>
    linear_combination h

/-! ### The expected loss -/

private theorem aemeasurable_loss (hU : U ∞ ≠ ⊤) (hX : AEMeasurable X P) :
    AEMeasurable (fun ω ↦ U.loss (X ω)) P :=
  (continuous_loss hU).measurable.comp_aemeasurable hX

/-- The expected utility is the greatest possible value minus the expected loss. -/
private theorem erealIntegral_eq_sub_lintegral_loss [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (hX : AEMeasurable X P) :
    erealIntegral P (fun ω ↦ U (X ω)) =
      (P.real univ : EReal) * U ∞ - (∫⁻ ω, U.loss (X ω) ∂P : ℝ≥0∞) := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  -- The positive part of `U` is at most `c⁺`, and `U⁺ + loss + c⁻ = U⁻ + c⁺`.
  have hpos : ∫⁻ ω, (U (X ω)).toENNReal ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal c * P univ) (by finiteness) ?_
    rw [← lintegral_const]
    refine lintegral_mono fun ω ↦ ?_
    simpa [hc] using EReal.toENNReal_le_toENNReal (OrderHomClass.mono U (le_top (a := X ω)))
  have h (ω : 𝓧) : (U (X ω)).toENNReal + U.loss (X ω) + ENNReal.ofReal (-c) =
      (-U (X ω)).toENNReal + ENNReal.ofReal c := by
    rw [apply_eq_sub_loss hU, hc]
    generalize U.loss (X ω) = v
    induction v with
    | top => simp
    | coe v =>
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        EReal.real_coe_toENNReal, ← ENNReal.ofReal_coe_nnreal]
      simp only [ENNReal.ofReal]
      norm_cast
      rw [← NNReal.coe_inj]
      push_cast [Real.coe_toNNReal', Real.toNNReal_coe]
      linarith [max_zero_sub_eq_self c, max_zero_sub_eq_self (c - v)]
  have hint := lintegral_congr (μ := P) h
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
    lintegral_add_right' _ (aemeasurable_loss hU hX), lintegral_const, lintegral_const] at hint
  rw [erealIntegral_def, hc]
  generalize ∫⁻ ω, (U (X ω)).toENNReal ∂P = p at hint hpos ⊢
  generalize ∫⁻ ω, (-U (X ω)).toENNReal ∂P = n at hint ⊢
  generalize ∫⁻ ω, U.loss (X ω) ∂P = l at hint ⊢
  have hP := measure_ne_top P univ
  have hiff : l = ∞ ↔ n = ∞ := by
    have := congrArg (· = ∞) hint
    simpa [ENNReal.mul_eq_top, hP, hpos] using this
  rcases eq_or_ne l ∞ with hl | hl
  · simp [hl, hiff.1 hl]
  have hn : n ≠ ∞ := hiff.not.1 hl
  have hreal := congrArg ENNReal.toReal hint
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add hpos hl,
    ENNReal.toReal_add hn (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ← Measure.real] at hreal
  rw [← EReal.coe_ennreal_toReal hpos, ← EReal.coe_ennreal_toReal hn, ← EReal.coe_ennreal_toReal hl]
  norm_cast
  linear_combination hreal + P.real univ * max_zero_sub_eq_self c

/-- The expected loss of `X` is at most that of `Y` if and only if the expected utility of `Y` is at
most that of `X`. -/
private theorem lintegral_loss_le_iff [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) :
    ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, U.loss (Y ω) ∂P ↔
      erealIntegral P (fun ω ↦ U (Y ω)) ≤ erealIntegral P (fun ω ↦ U (X ω)) := by
  obtain ⟨c, hc⟩ := exists_coe_eq_top hU
  rw [erealIntegral_eq_sub_lintegral_loss hU hX, erealIntegral_eq_sub_lintegral_loss hU hY, hc,
    ← EReal.coe_mul, ← EReal.coe_ennreal_le_coe_ennreal_iff]
  generalize P.real univ * c = r
  generalize ((∫⁻ ω, U.loss (X ω) ∂P : ℝ≥0∞) : EReal) = x
  generalize ((∫⁻ ω, U.loss (Y ω) ∂P : ℝ≥0∞) : EReal) = y
  induction x <;> induction y <;> simp [← EReal.coe_sub, -tsub_le_iff_right, sub_le_sub_iff_left]

/-- The expected loss of a function which is bounded below by a positive constant is finite. -/
private theorem lintegral_loss_ne_top [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) (hX : ∀ ω, δ ≤ X ω) : ∫⁻ ω, U.loss (X ω) ∂P ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := U.loss δ * P univ)
    (ENNReal.mul_ne_top (loss_ne_top hU hδ) (measure_ne_top P univ)) ?_
  rw [← lintegral_const]
  exact lintegral_mono fun ω ↦ U.antitone_loss (hX ω)

/-! ### Minimizers of the expected loss satisfy the first-order condition -/

/-- Weights `a n` and `b n` for mixtures of two functions which converge to the first one. -/
private theorem exists_weights : ∃ a b : ℕ → ℝ≥0∞, (∀ n, 2⁻¹ ≤ a n) ∧ (∀ n, b n ≠ 0) ∧
    (∀ n, a n + b n = 1) ∧ Tendsto a atTop (𝓝 1) ∧ Tendsto b atTop (𝓝 0) := by
  have hb : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).comp (tendsto_add_atTop_nat 1)
  have hle (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 2⁻¹ :=
    pow_le_of_le_one zero_le (by simp) n.succ_ne_zero
  refine ⟨fun n ↦ 1 - 2⁻¹ ^ (n + 1), fun n ↦ 2⁻¹ ^ (n + 1), fun n ↦ ?_, fun n ↦ by simp,
    fun n ↦ tsub_add_cancel_of_le ((hle n).trans (by simp)), ?_, hb⟩
  · exact ENNReal.one_sub_inv_two.symm.trans_le (tsub_le_tsub_left (hle n) 1)
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hb (.inl ENNReal.one_ne_top)

/-- If an element `X` of a convex set minimizes the expected loss, then the derivative of the
utility vanishes at `X` almost everywhere where an element `Y` of finite expected loss is
infinite. -/
private theorem ae_deriv_eq_zero_of_eq_top (hU : U ∞ ≠ ⊤) (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hmin : ∀ Z ∈ 𝓔, ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, U.loss (Z ω) ∂P)
    (hYl : ∫⁻ ω, U.loss (Y ω) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Y ω = ∞ → U.deriv (X ω) = 0 := by
  classical
  obtain ⟨a, b, ha, hb, hab, -, hb_lim⟩ := exists_weights
  have ha0 (n : ℕ) : a n ≠ 0 := (lt_of_lt_of_le (by simp) (ha n)).ne'
  -- A mixture of `X` and `Y` has no loss where `Y` is infinite.
  let f (ω : 𝓧) : ℝ≥0∞ := if Y ω = ∞ then 0 else U.loss (X ω)
  have hle (n : ℕ) :
      ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, f ω ∂P + b n * ∫⁻ ω, U.loss (Y ω) ∂P := by
    refine (hmin _ (h𝓔 hX hY zero_le zero_le (hab n))).trans ?_
    rw [← lintegral_const_mul'' _ (aemeasurable_loss hU hY_meas),
      ← lintegral_add_right' _ ((aemeasurable_loss hU hY_meas).const_mul _)]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : Y ω = ∞
    · simp [f, hω, ENNReal.mul_top (hb n), loss_top hU]
    · refine (loss_add_le hU (ha0 n) (hb n) (hab n) _ _).trans ?_
      simp only [f, hω, ite_false]
      gcongr
      exact mul_le_of_le_one_left' (hab n ▸ le_self_add)
  have hlim : Tendsto (fun n ↦ ∫⁻ ω, f ω ∂P + b n * ∫⁻ ω, U.loss (Y ω) ∂P) atTop
      (𝓝 (∫⁻ ω, f ω ∂P)) := by
    simpa using tendsto_const_nhds.add (ENNReal.Tendsto.mul_const hb_lim (.inr hYl))
  have hfX : f ≤ fun ω ↦ U.loss (X ω) := fun ω ↦ by
    by_cases hω : Y ω = ∞ <;> simp [f, hω]
  have hf := ae_eq_of_ae_le_of_lintegral_le (ae_of_all P hfX)
    (ne_top_of_le_ne_top hYl ((lintegral_mono hfX).trans (hmin Y hY)))
    (aemeasurable_loss hU hX_meas) (ge_of_tendsto' hlim hle)
  filter_upwards [hf] with ω hω hY_top
  rcases eq_or_ne (X ω) ∞ with hX_top | hX_top
  · rw [hX_top, U.deriv_top_eq_zero hU]
  · refine U.deriv_eq_zero_of_apply_eq_top hX_top ?_
    have h0 : U.loss (X ω) = 0 := by simpa [f, hY_top] using hω.symm
    rw [apply_eq_sub_loss hU, h0, EReal.coe_ennreal_zero, sub_zero]

/-- The integral of the tangent inequality at a mixture of a minimizer `X` of the expected loss and
of another element `Y`. -/
private theorem lintegral_deriv_mixture_mul_tsub_le (hU : U ∞ ≠ ⊤) (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hmin : ∀ Z ∈ 𝓔, ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, U.loss (Z ω) ∂P)
    (hXl : ∫⁻ ω, U.loss (X ω) ∂P ≠ ∞) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b = 1) :
    ∫⁻ ω, (U.deriv (a * X ω + b * Y ω)).toENNReal * (Y ω - X ω) ∂P ≤
      ∫⁻ ω, (U.deriv (a * X ω + b * Y ω)).toENNReal * (X ω - Y ω) ∂P := by
  have hb_top : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hmeas : AEMeasurable
      (fun ω ↦ b * ((U.deriv (a * X ω + b * Y ω)).toENNReal * (Y ω - X ω))) P :=
    ((U.continuous_deriv.measurable.comp_aemeasurable
      ((hX_meas.const_mul a).add (hY_meas.const_mul b))).ereal_toENNReal.mul
        (hY_meas.sub hX_meas)).const_mul b
  have h := lintegral_mono (μ := P) fun ω ↦ loss_add_mul_deriv_le hU ha hb hab (X ω) (Y ω)
  rw [lintegral_add_right' _ hmeas, lintegral_add_left' (aemeasurable_loss hU hX_meas),
    lintegral_const_mul' _ _ hb_top, lintegral_const_mul' _ _ hb_top] at h
  have h' := (add_le_add_left (hmin _ (h𝓔 hX hY zero_le zero_le hab)) _).trans h
  exact (ENNReal.mul_le_mul_iff_right hb hb_top).1 ((ENNReal.add_le_add_iff_left hXl).1 h')

/-- At a mixture of `x` and `y` where `x` has weight at least `1 / 2`, the first-order term is
bounded by the loss at `y`. -/
private theorem deriv_mixture_mul_tsub_le (hU : U ∞ ≠ ⊤) {a b : ℝ≥0∞} (ha : 2⁻¹ ≤ a) (hb : b ≠ 0)
    (hab : a + b = 1) (x y : ℝ≥0∞) :
    (U.deriv (a * x + b * y)).toENNReal * (x - y) ≤ 2 * U.loss y := by
  rcases le_total x y with h | h
  · simp [tsub_eq_zero_of_le h]
  have ht := loss_add_mul_deriv_le hU hb (lt_of_lt_of_le (by simp) ha).ne'
    ((add_comm _ _).trans hab) y x
  rw [tsub_eq_zero_of_le h, mul_zero, mul_zero, add_zero, add_comm (b * y)] at ht
  rw [← ENNReal.inv_mul_le_iff (by simp) (by simp)]
  exact (mul_le_mul_left ha _).trans (le_add_self.trans ht)

/-- The derivative at mixtures of `x` and `y` in which the weight of `y` tends to `0`. -/
private theorem tendsto_deriv_mixture_mul {a b : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 1))
    (hb : Tendsto b atTop (𝓝 0)) {x y c : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) (hc : c ≠ ∞) :
    Tendsto (fun n ↦ (U.deriv (a n * x + b n * y)).toENNReal * c) atTop
      (𝓝 ((U.deriv x).toENNReal * c)) := by
  have h := (ENNReal.Tendsto.mul_const ha (.inr hx)).add (ENNReal.Tendsto.mul_const hb (.inr hy))
  rw [one_mul, zero_mul, add_zero] at h
  exact ENNReal.Tendsto.mul_const
    (((EReal.continuous_toENNReal.comp U.continuous_deriv).tendsto x).comp h) (.inr hc)

/-- The first-order condition for a minimizer `X` of the expected loss, tested against an element
`Y` of finite expected loss: the limit of the tangent inequality at the mixtures of `X` and `Y`, as
the weight of `Y` tends to `0`. -/
private theorem lintegral_deriv_mul_tsub_le (hU : U ∞ ≠ ⊤) (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hX_meas : AEMeasurable X P) (hY_meas : AEMeasurable Y P)
    (hmin : ∀ Z ∈ 𝓔, ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, U.loss (Z ω) ∂P)
    (hYl : ∫⁻ ω, U.loss (Y ω) ∂P ≠ ∞) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * (Y ω - X ω) ∂P ≤
        ∫⁻ ω, (U.deriv (X ω)).toENNReal * (X ω - Y ω) ∂P ∧
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * (X ω - Y ω) ∂P ≠ ∞ := by
  obtain ⟨a, b, ha, hb, hab, ha_lim, hb_lim⟩ := exists_weights
  have ha0 (n : ℕ) : a n ≠ 0 := (lt_of_lt_of_le (by simp) (ha n)).ne'
  let D (n : ℕ) (ω : 𝓧) : ℝ≥0∞ := (U.deriv (a n * X ω + b n * Y ω)).toENNReal
  have hD (n : ℕ) : AEMeasurable (D n) P := (U.continuous_deriv.measurable.comp_aemeasurable
    ((hX_meas.const_mul _).add (hY_meas.const_mul _))).ereal_toENNReal
  have hbound (n : ℕ) (ω : 𝓧) : D n ω * (X ω - Y ω) ≤ 2 * U.loss (Y ω) :=
    deriv_mixture_mul_tsub_le hU (ha n) (hb n) (hab n) (X ω) (Y ω)
  have hfin : ∫⁻ ω, 2 * U.loss (Y ω) ∂P ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (by simp)]
    finiteness
  have hlim (ω : 𝓧) : Tendsto (fun n ↦ D n ω * (X ω - Y ω)) atTop
      (𝓝 ((U.deriv (X ω)).toENNReal * (X ω - Y ω))) := by
    rcases le_or_gt (X ω) (Y ω) with h | h
    · simp [tsub_eq_zero_of_le h]
    rcases eq_or_ne (X ω) ∞ with hXω | hXω
    · simp [D, hXω, ENNReal.mul_top (ha0 _), U.deriv_top_eq_zero hU]
    · exact tendsto_deriv_mixture_mul ha_lim hb_lim hXω h.ne_top (by finiteness)
  have hint := tendsto_lintegral_of_dominated_convergence' (fun ω ↦ 2 * U.loss (Y ω))
    (fun n ↦ (hD n).mul (hX_meas.sub hY_meas)) (fun n ↦ ae_of_all _ (hbound n)) hfin
    (ae_of_all _ hlim)
  refine ⟨?_, ne_top_of_le_ne_top hfin
    (lintegral_mono fun ω ↦ le_of_tendsto' (hlim ω) fun n ↦ hbound n ω)⟩
  calc ∫⁻ ω, (U.deriv (X ω)).toENNReal * (Y ω - X ω) ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ D n ω * (Y ω - X ω)) atTop ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_deriv_eq_zero_of_eq_top hU h𝓔 hX hY hX_meas hY_meas hmin hYl] with ω hω
        rcases le_or_gt (Y ω) (X ω) with h | h
        · simp [tsub_eq_zero_of_le h]
        rcases eq_or_ne (Y ω) ∞ with hYω | hYω
        · simp [hω hYω]
        · exact (tendsto_deriv_mixture_mul ha_lim hb_lim h.ne_top hYω (by finiteness)).liminf_eq.ge
    _ ≤ liminf (fun n ↦ ∫⁻ ω, D n ω * (Y ω - X ω) ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ (hD n).mul (hY_meas.sub hX_meas)
    _ ≤ liminf (fun n ↦ ∫⁻ ω, D n ω * (X ω - Y ω) ∂P) atTop :=
        liminf_le_liminf <| .of_forall fun n ↦ lintegral_deriv_mixture_mul_tsub_le hU h𝓔 hX hY
          hX_meas hY_meas hmin (ne_top_of_le_ne_top hYl (hmin Y hY)) (ha0 n) (hb n) (hab n)
    _ = ∫⁻ ω, (U.deriv (X ω)).toENNReal * (X ω - Y ω) ∂P := hint.liminf_eq

/-- The derivative at `x` is bounded by the first-order term tested against `1`, up to a
constant. -/
private theorem toENNReal_deriv_le (U : EVarUtility) (x : ℝ≥0∞) :
    (U.deriv x).toENNReal ≤ 2 * ((U.deriv x).toENNReal * (1 - x)) + (U.deriv 2⁻¹).toENNReal := by
  rcases le_total x 2⁻¹ with hx | hx
  · refine le_add_right ?_
    have h : (1 : ℝ≥0∞) ≤ 2 * (1 - x) := by
      rw [← ENNReal.inv_le_iff_le_mul (by simp) (by simp), ← ENNReal.one_sub_inv_two]
      exact tsub_le_tsub_left hx 1
    calc (U.deriv x).toENNReal = (U.deriv x).toENNReal * 1 := (mul_one _).symm
      _ ≤ (U.deriv x).toENNReal * (2 * (1 - x)) := by gcongr
      _ = 2 * ((U.deriv x).toENNReal * (1 - x)) := by ring
  · exact le_add_left (EReal.toENNReal_le_toENNReal (U.antitone_deriv hx))

/-! ### Maximizers of the expected utility -/

/-- An element which maximizes the expected utility minimizes the expected loss. -/
private theorem lintegral_loss_le_of_isMaxOn [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (h𝓔 : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) (hX : X ∈ 𝓔)
    (hmax : IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X) :
    ∀ Y ∈ 𝓔, ∫⁻ ω, U.loss (X ω) ∂P ≤ ∫⁻ ω, U.loss (Y ω) ∂P := fun _ hY ↦
  (lintegral_loss_le_iff hU (h𝓔 hX) (h𝓔 hY)).2 (isMaxOn_iff.1 hmax _ hY)

/-- Let `X` maximize the expected utility in a convex set which contains `1`, for a utility which is
finite at `∞` and a finite measure. Then `U'(X) X` has finite integral. -/
theorem lintegral_deriv_mul_self_ne_top_of_isMaxOn [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_one : 1 ∈ 𝓔) (h_meas : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (hX : X ∈ 𝓔)
    (hmax : IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P ≠ ∞ := by
  have hD : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal) P :=
    (U.continuous_deriv.measurable.comp_aemeasurable (h_meas hX)).ereal_toENNReal
  obtain ⟨hle, hfin⟩ := lintegral_deriv_mul_tsub_le hU h𝓔 hX h_one (h_meas hX) (h_meas h_one)
    (lintegral_loss_le_of_isMaxOn hU h_meas hX hmax)
    (lintegral_loss_ne_top hU one_ne_zero fun _ ↦ le_rfl)
  simp only [Pi.one_apply] at hle hfin
  have hfin' := ne_top_of_le_ne_top hfin hle
  have hU_half : (U.deriv 2⁻¹).toENNReal ≠ ∞ :=
    EReal.toENNReal_ne_top_iff.2 (U.deriv_ne_top (by simp))
  refine ne_top_of_le_ne_top (b := ∫⁻ ω, (U.deriv (X ω)).toENNReal * (X ω - 1) ∂P +
    (2 * ∫⁻ ω, (U.deriv (X ω)).toENNReal * (1 - X ω) ∂P + (U.deriv 2⁻¹).toENNReal * P univ))
    (by finiteness) ?_
  have hmeas : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal * (X ω - 1)) P :=
    hD.mul ((h_meas hX).sub aemeasurable_const)
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const, ← lintegral_add_right _
    measurable_const, ← lintegral_add_left' hmeas]
  refine lintegral_mono fun ω ↦ ?_
  calc (U.deriv (X ω)).toENNReal * X ω
      ≤ (U.deriv (X ω)).toENNReal * (X ω - 1 + 1) := by
        gcongr
        exact le_tsub_add
    _ = (U.deriv (X ω)).toENNReal * (X ω - 1) + (U.deriv (X ω)).toENNReal := by
        rw [mul_add, mul_one]
    _ ≤ _ := by
        gcongr
        exact U.toENNReal_deriv_le (X ω)

/-- The integrals of `U'(X) Y` and `U'(X) X` differ by the two parts of the first-order term. -/
private theorem lintegral_deriv_mul_add (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P + ∫⁻ ω, (U.deriv (X ω)).toENNReal * (X ω - Y ω) ∂P =
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P +
        ∫⁻ ω, (U.deriv (X ω)).toENNReal * (Y ω - X ω) ∂P := by
  have hD : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal) P :=
    (U.continuous_deriv.measurable.comp_aemeasurable hX).ereal_toENNReal
  have h₁ : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal * Y ω) P := hD.mul hY
  have h₂ : AEMeasurable (fun ω ↦ (U.deriv (X ω)).toENNReal * X ω) P := hD.mul hX
  rw [← lintegral_add_left' h₁, ← lintegral_add_left' h₂]
  refine lintegral_congr fun ω ↦ ?_
  rw [← mul_add, ← mul_add, add_comm (Y ω), add_comm (X ω), tsub_add_eq_max, tsub_add_eq_max,
    max_comm]

/-- Let `X` maximize the expected utility in a convex set which contains `1`, for a utility which is
finite at `∞` and a finite measure. Then the integral of `U'(X) Y`, for `Y` in the set, is greatest
for `Y = X`. The expected utility of `Y` may be `-∞`. -/
theorem lintegral_deriv_mul_le_of_isMaxOn [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_one : 1 ∈ 𝓔) (h_meas : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (hX : X ∈ 𝓔)
    (hmax : IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X) (hY : Y ∈ 𝓔) :
    ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
  -- the case of a finite expected loss
  have key {Z : 𝓧 → ℝ≥0∞} (hZ : Z ∈ 𝓔) (hZl : ∫⁻ ω, U.loss (Z ω) ∂P ≠ ∞) :
      ∫⁻ ω, (U.deriv (X ω)).toENNReal * Z ω ∂P ≤ ∫⁻ ω, (U.deriv (X ω)).toENNReal * X ω ∂P := by
    obtain ⟨hle, hfin⟩ := lintegral_deriv_mul_tsub_le hU h𝓔 hX hZ (h_meas hX) (h_meas hZ)
      (lintegral_loss_le_of_isMaxOn hU h_meas hX hmax) hZl
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    rw [lintegral_deriv_mul_add (h_meas hX) (h_meas hZ)]
    gcongr
  -- in general, replace `Y` with its mixtures with `1`, which are bounded below
  obtain ⟨a, b, -, hb, hab, ha_lim, -⟩ := exists_weights
  refine le_of_tendsto' (f := fun n ↦ a n * ∫⁻ ω, (U.deriv (X ω)).toENNReal * Y ω ∂P)
    (by simpa using ENNReal.Tendsto.mul_const ha_lim (.inl one_ne_zero)) fun n ↦ ?_
  have ha_top : a n ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab n ▸ le_self_add)
  refine le_trans ?_ (key (h𝓔 hY h_one zero_le zero_le (hab n))
    (lintegral_loss_ne_top hU (hb n) fun ω ↦ by simp))
  rw [← lintegral_const_mul' _ _ ha_top]
  refine lintegral_mono fun ω ↦ ?_
  rw [mul_left_comm]
  gcongr
  simp

/-- The positive and negative parts of the first-order term, computed in `[0, ∞]`. -/
private theorem toENNReal_deriv_mul_sub (hU : U ∞ ≠ ⊤) (x y : ℝ≥0∞) :
    (U.deriv x * ((y : EReal) - x)).toENNReal = (U.deriv x).toENNReal * (y - x) ∧
      (-(U.deriv x * ((y : EReal) - x))).toENNReal = (U.deriv x).toENNReal * (x - y) := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [U.deriv_top_eq_zero hU]
  · rw [← mul_neg, EReal.neg_sub (.inl (by simp)) (.inr (by simpa using hx)), add_comm,
      ← sub_eq_add_neg, EReal.toENNReal_mul (U.deriv_nonneg x),
      EReal.toENNReal_mul (U.deriv_nonneg x), EReal.toENNReal_sub (EReal.coe_ennreal_nonneg x),
      EReal.toENNReal_sub (EReal.coe_ennreal_nonneg y)]
    simp

/-- Let `X` maximize the expected utility in a convex set which contains `1`, for a utility which is
finite at `∞` and a finite measure. Then the integral of the first-order term `U'(X) (Y - X)` is not
`-∞`. This holds for every function `Y`, also outside the set. -/
theorem erealIntegral_deriv_mul_sub_ne_bot_of_isMaxOn [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_one : 1 ∈ 𝓔) (h_meas : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (hX : X ∈ 𝓔)
    (hmax : IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X)
    (Y : 𝓧 → ℝ≥0∞) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≠ ⊥ := by
  simp_rw [Ne, erealIntegral_eq_bot_iff, (toENNReal_deriv_mul_sub hU _ _).2]
  refine ne_top_of_le_ne_top
    (lintegral_deriv_mul_self_ne_top_of_isMaxOn hU h𝓔 h_one h_meas hX hmax) ?_
  gcongr
  exact tsub_le_self

/-- **The first-order condition for a bounded utility.** Let `X` maximize the expected utility in a
convex set which contains `1`, for a utility which is finite at `∞` and a finite measure. Then the
integral of `U'(X) (Y - X)` is at most `0`, for every `Y` in the set. -/
theorem erealIntegral_deriv_mul_sub_nonpos_of_isMaxOn [IsFiniteMeasure P] (hU : U ∞ ≠ ⊤)
    (h𝓔 : Convex ℝ≥0∞ 𝓔) (h_one : 1 ∈ 𝓔) (h_meas : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P)
    (hX : X ∈ 𝓔)
    (hmax : IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X) (hY : Y ∈ 𝓔) :
    erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≤ 0 := by
  simp_rw [erealIntegral_def, EReal.sub_nonpos, EReal.coe_ennreal_le_coe_ennreal_iff,
    (toENNReal_deriv_mul_sub hU _ _).1, (toENNReal_deriv_mul_sub hU _ _).2]
  refine (ENNReal.add_le_add_iff_left
    (lintegral_deriv_mul_self_ne_top_of_isMaxOn hU h𝓔 h_one h_meas hX hmax)).1 ?_
  rw [← lintegral_deriv_mul_add (h_meas hX) (h_meas hY)]
  exact add_le_add_left (lintegral_deriv_mul_le_of_isMaxOn hU h𝓔 h_one h_meas hX hmax hY) _

/-- The functions of a convex set whose expected loss is at most `c` form a convex set. -/
private theorem convex_setOf_lintegral_loss_le (hU : U ∞ ≠ ⊤) (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_meas : ∀ ⦃Y⦄, Y ∈ 𝓔 → AEMeasurable Y P) (c : ℝ≥0∞) :
    Convex ℝ≥0∞ {Y ∈ 𝓔 | ∫⁻ ω, U.loss (Y ω) ∂P ≤ c} := by
  refine convex_iff_forall_pos.2 fun Y hY Z hZ a b ha hb hab ↦
    ⟨h𝓔 hY.1 hZ.1 ha.le hb.le hab, ?_⟩
  have hYm := aemeasurable_loss hU (h_meas hY.1)
  have hZm := aemeasurable_loss hU (h_meas hZ.1)
  calc ∫⁻ ω, U.loss ((a • Y + b • Z) ω) ∂P
      ≤ ∫⁻ ω, a * U.loss (Y ω) + b * U.loss (Z ω) ∂P :=
        lintegral_mono fun ω ↦ loss_add_le hU ha.ne' hb.ne' hab _ _
    _ = a * ∫⁻ ω, U.loss (Y ω) ∂P + b * ∫⁻ ω, U.loss (Z ω) ∂P := by
        rw [lintegral_add_left' (hYm.const_mul a), lintegral_const_mul'' _ hYm,
          lintegral_const_mul'' _ hZm]
    _ ≤ a * c + b * c := by
        gcongr
        exacts [hY.2, hZ.2]
    _ = c := by rw [← add_mul, hab, one_mul]

end EVarUtility

/-! ### Existence -/

namespace IsEVarClass

/-- **Existence of a maximizer.** For a utility which is finite at `∞` and a finite measure, a class
has an element of greatest expected utility. -/
theorem exists_isMaxOn_erealIntegral (h𝓔 : IsEVarClass 𝓔) (hU : U ∞ ≠ ⊤) (P : Measure 𝓧)
    [IsFiniteMeasure P] :
    ∃ X ∈ 𝓔, IsMaxOn (fun Y : 𝓧 → ℝ≥0∞ ↦ erealIntegral P fun ω ↦ U (Y ω)) 𝓔 X := by
  have h_meas ⦃Y : 𝓧 → ℝ≥0∞⦄ (hY : Y ∈ 𝓔) : AEMeasurable Y P := (h𝓔.measurable hY).aemeasurable
  set m := ⨅ Y ∈ 𝓔, ∫⁻ ω, U.loss (Y ω) ∂P with hm
  have hm_top : m ≠ ∞ := ne_top_of_le_ne_top
    (EVarUtility.lintegral_loss_ne_top hU one_ne_zero fun _ ↦ le_rfl) (iInf₂_le 1 h𝓔.one_mem)
  -- By the Komlós lemma, a minimizing sequence for the expected loss converges almost everywhere.
  let K (n : ℕ) : Set (𝓧 → ℝ≥0∞) := {Y ∈ 𝓔 | ∫⁻ ω, U.loss (Y ω) ∂P ≤ m + (n : ℝ≥0∞)⁻¹}
  have hK_anti : Antitone K := fun n n' hn Y hY ↦ ⟨hY.1, hY.2.trans (by gcongr)⟩
  have hK_ne (n : ℕ) : (K n).Nonempty := by
    have hlt : m < m + (n : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right hm_top (by simp)
    obtain ⟨Y, hY, hYm⟩ : ∃ Y ∈ 𝓔, ∫⁻ ω, U.loss (Y ω) ∂P < m + (n : ℝ≥0∞)⁻¹ := by
      simpa only [hm, iInf_lt_iff, exists_prop] using hlt
    exact ⟨Y, hY, hYm.le⟩
  obtain ⟨Y, Z, hYK, -, hlim⟩ := hK_anti.exists_forall_mem_ae_tendsto_of_convex (P := P)
    (fun n ↦ EVarUtility.convex_setOf_lintegral_loss_le hU h𝓔.convex h_meas _) hK_ne
    fun Y hY ↦ h_meas hY.1
  have hX := h𝓔.liminf_mem Y fun n ↦ (hYK n).1
  refine ⟨_, hX, isMaxOn_iff.2 fun W hW ↦
    (EVarUtility.lintegral_loss_le_iff hU (h_meas hX) (h_meas hW)).1 ?_⟩
  -- By Fatou's lemma, the lower limit of the sequence is a minimizer.
  calc ∫⁻ ω, U.loss (liminf (Y · ω) atTop) ∂P
      ≤ ∫⁻ ω, liminf (fun n ↦ U.loss (Y n ω)) atTop ∂P := by
        refine lintegral_mono_ae (hlim.mono fun ω hω ↦ ?_)
        rw [hω.liminf_eq]
        exact (((EVarUtility.continuous_loss hU).tendsto _).comp hω).liminf_eq.ge
    _ ≤ liminf (fun n ↦ ∫⁻ ω, U.loss (Y n ω) ∂P) atTop :=
        lintegral_liminf_le' fun n ↦ EVarUtility.aemeasurable_loss hU (h_meas (hYK n).1)
    _ ≤ liminf (fun n : ℕ ↦ m + (n : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ (hYK n).2)
    _ = m := by
        simpa using (tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero).liminf_eq
    _ ≤ ∫⁻ ω, U.loss (W ω) ∂P := iInf₂_le W hW

/-- **Existence of a numeraire for a bounded utility** (Larsson–Ramdas–Ruf). For a utility `U` which
is finite at `∞` and a finite measure `P`, a class `𝓔` has an element `X` which satisfies the
first-order condition for the maximality of the expected utility: for every `Y ∈ 𝓔`, the integral of
`U'(X) (Y - X)` is at most `0`, and it is not `-∞`. The hypothesis on `U` says that `U` is bounded
above by a real number. The value `-∞` is excluded since it is also the value of the integral when
both parts of the function have infinite integral. -/
theorem exists_forall_erealIntegral_deriv_mul_sub (h𝓔 : IsEVarClass 𝓔) (hU : U ∞ ≠ ⊤)
    (P : Measure 𝓧) [IsFiniteMeasure P] :
    ∃ X ∈ 𝓔, ∀ Y ∈ 𝓔,
      erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≠ ⊥ ∧
      erealIntegral P (fun ω ↦ U.deriv (X ω) * ((Y ω : EReal) - X ω)) ≤ 0 := by
  obtain ⟨X, hX, hmax⟩ := h𝓔.exists_isMaxOn_erealIntegral hU P
  have h_meas ⦃Y : 𝓧 → ℝ≥0∞⦄ (hY : Y ∈ 𝓔) : AEMeasurable Y P := (h𝓔.measurable hY).aemeasurable
  exact ⟨X, hX, fun Y hY ↦
    ⟨U.erealIntegral_deriv_mul_sub_ne_bot_of_isMaxOn hU h𝓔.convex h𝓔.one_mem h_meas hX hmax Y,
      U.erealIntegral_deriv_mul_sub_nonpos_of_isMaxOn hU h𝓔.convex h𝓔.one_mem h_meas hX hmax hY⟩⟩

end IsEVarClass

end TauCeti

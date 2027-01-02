/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Privacy.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
-- Proof-only: zero-or-probability products and product densities under `Measure.pi`.
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Differential privacy: the Laplace and exponential mechanisms

The **Laplace mechanism** `TauCeti.laplaceMechanism f b` releases a vector query `f D : ι → ℝ`
with independent Laplace noise of scale `b` added to each coordinate: its output law is the product
of the Laplace laws `Lap(f D j, b)`. The **exponential mechanism**
`TauCeti.exponentialMechanism u ε Δu` releases an element `r` of a nonempty finite set `R` with
probability proportional to `exp (ε u(D, r) / (2 Δu))` for a utility `u`.

## Main results

* `TauCeti.laplaceMechanism_le_smul`: the output laws of the Laplace mechanism at two data sets
  differ by at most the factor `exp ((∑ j, |f D j - f D' j|) / b)`.
* `TauCeti.isDifferentiallyPrivate_laplaceMechanism`: for `ε ≥ 0` and a query whose `ℓ¹`
  sensitivity over neighbouring data sets is at most `Δ`, the Laplace mechanism with scale `Δ / ε`
  is `ε`-differentially private (Dwork–Roth, *The algorithmic foundations of differential
  privacy*, 2014, Thm 3.6, p. 32); for `ε = 0` or `Δ ≤ 0` the scale is not positive and the
  statement is trivial. The general form
  `TauCeti.isDifferentiallyPrivate_laplaceMechanism_of_le` asks
  `(∑ j, |f D j - f D' j|) / b ≤ ε`.
* `TauCeti.isDifferentiallyPrivate_laplaceMeasure_of_le`: adding Laplace noise of scale `b` to a
  real query `f` is `ε`-differentially private if `|f D - f D'| / b ≤ ε` for neighbouring data
  sets.
* `TauCeti.isLocallyPrivate_laplaceMeasure`: adding Laplace noise of scale `b > 0` to
  `f : X → ℝ` gives `ε`-local privacy if `|f x - f x'| / b ≤ ε` for all inputs `x` and `x'`.
* `TauCeti.isDifferentiallyPrivate_exponentialMechanism`: for `ε ≥ 0` and a utility of
  sensitivity at most `Δu` in each output, the exponential mechanism is `ε`-differentially private
  (Dwork–Roth, Thm 3.10, p. 38).
* `TauCeti.measureReal_exponentialMechanism_le`: for `ε, Δu > 0` and `η > 0`, the released
  utility falls `(2 Δu / ε) (log |R| + log (1 / η))` below the utility of a given output with
  probability at most `η` (Dwork–Roth, Thm 3.11, p. 39).
* `TauCeti.exponentialMechanism_spec`: the conjunction of the last two.

The pointwise comparison of shifted Laplace densities follows
`CKSD.laplacePDF_le_exp_mul` and `CKSD.isDifferentiallyPrivate_of_eq_laplaceMeasure` in lean-CKSD
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Learning/Privacy/Mechanisms.lean`, which
treats a one-dimensional query.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {α X : Type*} {n : ℕ}

/-! ### The Laplace mechanism -/

section Laplace

variable {ι : Type*} [Fintype ι]

/-- The Laplace mechanism: independent Laplace noise of scale `b` added to each coordinate of a
vector query `f D`. For `b ≤ 0` the Laplace laws are zero measures, and so is the mechanism when
`ι` is nonempty. -/
def laplaceMechanism (f : α → ι → ℝ) (b : ℝ) (D : α) : Measure (ι → ℝ) :=
  Measure.pi fun j ↦ Probability.laplaceMeasure (f D j) b

/-- The defining formula of the Laplace mechanism. -/
theorem laplaceMechanism_def (f : α → ι → ℝ) (b : ℝ) (D : α) :
    laplaceMechanism f b D = Measure.pi fun j ↦ Probability.laplaceMeasure (f D j) b :=
  (rfl)

/-- The Laplace mechanism releases either zero measures or probability measures. -/
instance isZeroOrProbabilityMeasure_laplaceMechanism (f : α → ι → ℝ) (b : ℝ) (D : α) :
    IsZeroOrProbabilityMeasure (laplaceMechanism f b D) := by
  rw [laplaceMechanism_def]
  infer_instance

/-- For a positive scale the Laplace mechanism releases probability measures. -/
theorem isProbabilityMeasure_laplaceMechanism (f : α → ι → ℝ) {b : ℝ} (hb : 0 < b) (D : α) :
    IsProbabilityMeasure (laplaceMechanism f b D) := by
  have := fun j ↦ Probability.isProbabilityMeasure_laplaceMeasure hb (f D j)
  rw [laplaceMechanism_def]
  infer_instance

/-- The Laplace mechanism has the product of the coordinate Laplace densities as its density
with respect to Lebesgue measure. -/
theorem laplaceMechanism_eq_withDensity (f : α → ι → ℝ) (b : ℝ) (D : α) :
    laplaceMechanism f b D =
      volume.withDensity fun y ↦ ∏ j, Probability.laplacePDF (f D j) b (y j) := by
  have (j : ι) : SigmaFinite ((volume : Measure ℝ).withDensity
      (Probability.laplacePDF (f D j) b)) := by
    rw [← Probability.laplaceMeasure_eq_withDensity]
    infer_instance
  simp_rw [laplaceMechanism_def, Probability.laplaceMeasure_eq_withDensity]
  rw [pi_withDensity (fun _ : ι ↦ (volume : Measure ℝ))
    (f := fun j ↦ Probability.laplacePDF (f D j) b) fun j ↦ Probability.measurable_laplacePDF _ _,
    volume_pi]

/-- The output laws of the Laplace mechanism at two data sets `D` and `D'` differ by at most the
factor `exp ((∑ j, |f D j - f D' j|) / b)`. -/
theorem laplaceMechanism_le_smul (f : α → ι → ℝ) (b : ℝ) (D D' : α) :
    laplaceMechanism f b D ≤
      ENNReal.ofReal (Real.exp ((∑ j, |f D j - f D' j|) / b)) • laplaceMechanism f b D' := by
  rw [laplaceMechanism_def, laplaceMechanism_def]
  calc Measure.pi (fun j ↦ Probability.laplaceMeasure (f D j) b)
      ≤ Measure.pi fun j ↦ (Real.exp (|f D j - f D' j| / b)).toNNReal •
          Probability.laplaceMeasure (f D' j) b :=
        Measure.pi_mono fun j ↦ Probability.laplaceMeasure_le_smul (f D j) (f D' j) b
    _ = ENNReal.ofReal (Real.exp ((∑ j, |f D j - f D' j|) / b)) •
          Measure.pi fun j ↦ Probability.laplaceMeasure (f D' j) b := by
        rw [Measure.pi_smul, ← Real.toNNReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
          ← Real.exp_sum, ← Finset.sum_div, ENNReal.smul_def, ENNReal.ofReal]

/-- **Laplace mechanism**, general form. The Laplace mechanism with scale `b` is
`ε`-differentially private as soon as `(∑ j, |f D j - f D' j|) / b ≤ ε` for neighbouring data
sets; for `b ≤ 0` and `ε ≥ 0` this condition always holds. -/
theorem isDifferentiallyPrivate_laplaceMechanism_of_le [DecidableEq X]
    (f : (Fin n → X) → ι → ℝ) {b ε : ℝ}
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → (∑ j, |f D j - f D' j|) / b ≤ ε) :
    IsDifferentiallyPrivate (laplaceMechanism f b) ε 0 := by
  refine (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance) le_rfl).2
    fun D D' hD A _ ↦ ?_
  rw [ENNReal.ofReal_zero, add_zero]
  refine (laplaceMechanism_le_smul f b D D' A).trans ?_
  rw [smul_apply, smul_eq_mul]
  gcongr
  exact hsens D D' hD

/-- **Laplace mechanism** (Dwork–Roth, Thm 3.6). For `ε ≥ 0` and a query whose `ℓ¹` sensitivity
over neighbouring data sets is at most `Δ`, the Laplace mechanism with scale `Δ / ε` is
`ε`-differentially private. For `ε = 0` or `Δ ≤ 0` the scale is not positive, the mechanism is the
zero measure when `ι` is nonempty, and the statement is trivial. -/
theorem isDifferentiallyPrivate_laplaceMechanism [DecidableEq X] (f : (Fin n → X) → ι → ℝ)
    (Δ ε : ℝ) (hε : 0 ≤ ε)
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → ∑ j, |f D j - f D' j| ≤ Δ) :
    IsDifferentiallyPrivate (laplaceMechanism f (Δ / ε)) ε 0 := by
  refine isDifferentiallyPrivate_laplaceMechanism_of_le f fun D D' hD ↦ ?_
  have hS : 0 ≤ ∑ j, |f D j - f D' j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases le_or_gt (Δ / ε) 0 with hb | hb
  · exact (div_nonpos_of_nonneg_of_nonpos hS hb).trans hε
  have hε' : 0 < ε := hε.lt_of_ne fun h ↦ by simp [← h] at hb
  rw [div_le_iff₀ hb, mul_div_cancel₀ _ hε'.ne']
  exact hsens D D' hD

/-- **The Laplace mechanism for a real query.** Adding Laplace noise of scale `b` to a query `f`
gives `ε`-differential privacy when `|f D - f D'| / b ≤ ε` for neighbouring data sets. For `b ≤ 0`,
the measures are zero, so the privacy inequality holds trivially. -/
theorem isDifferentiallyPrivate_laplaceMeasure_of_le [DecidableEq X] (f : (Fin n → X) → ℝ)
    {b ε : ℝ} (hsens : ∀ D D', hammingDist D D' ≤ 1 → |f D - f D'| / b ≤ ε) :
    IsDifferentiallyPrivate (fun D ↦ Probability.laplaceMeasure (f D) b) ε 0 := by
  refine (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance) le_rfl).2
    fun D D' hD A _ ↦ ?_
  rw [ENNReal.ofReal_zero, add_zero]
  refine (Probability.laplaceMeasure_le_smul (f D) (f D') b A).trans ?_
  rw [smul_apply, smul_eq_mul]
  gcongr
  exact hsens D D' hD

/-- For `b > 0`, adding Laplace noise of scale `b` to `f` gives `ε`-local privacy when
`|f x - f x'| / b ≤ ε` for every pair of inputs. For `b ≤ 0`, the measures are zero,
so the privacy inequality holds trivially. -/
theorem isLocallyPrivate_laplaceMeasure (f : X → ℝ) {b ε : ℝ}
    (hsens : ∀ x x', |f x - f x'| / b ≤ ε) :
    IsLocallyPrivate (fun x ↦ Probability.laplaceMeasure (f x) b) ε := by
  classical
  exact isLocallyPrivate_iff_isDifferentiallyPrivate.2 <|
    isDifferentiallyPrivate_laplaceMeasure_of_le (fun D ↦ f (D 0)) fun D D' _ ↦ hsens (D 0) (D' 0)

end Laplace

/-! ### The exponential mechanism -/

section Exponential

variable {R : Type*} [Fintype R] [MeasurableSpace R]

/-- The exponential mechanism on a finite output set `R`: output `r` with probability proportional
to `exp (ε u(D, r) / (2 Δu))`. It is the finite Boltzmann measure of these weights on `Set.univ`. If
`R` is empty it is the zero measure; for `Δu = 0` every weight is `1`, since `x / 0 = 0`. -/
def exponentialMechanism (u : α → R → ℝ) (ε Δu : ℝ) (D : α) : Measure R :=
  finiteBoltzmannMeasure Set.finite_univ fun r ↦ Real.exp (ε * u D r / (2 * Δu))

/-- The defining formula of the exponential mechanism. -/
theorem exponentialMechanism_def (u : α → R → ℝ) (ε Δu : ℝ) (D : α) :
    exponentialMechanism u ε Δu D =
      finiteBoltzmannMeasure Set.finite_univ fun r ↦ Real.exp (ε * u D r / (2 * Δu)) :=
  (rfl)

/-- The mass that the exponential mechanism gives a measurable set `A` is the sum of the
normalized weights over `A`. -/
theorem exponentialMechanism_apply (u : α → R → ℝ) (ε Δu : ℝ) (D : α) {A : Set R}
    (hA : MeasurableSet A) :
    exponentialMechanism u ε Δu D A = ∑ r, A.indicator (fun r ↦
      ENNReal.ofReal (Real.exp (ε * u D r / (2 * Δu)) /
        ∑ r', Real.exp (ε * u D r' / (2 * Δu)))) r := by
  rw [exponentialMechanism_def, finiteBoltzmannMeasure_apply' _ _ hA, Set.Finite.toFinset_univ]

/-- The mass that the exponential mechanism gives a single output is its normalized weight. -/
@[simp]
theorem exponentialMechanism_apply_singleton [MeasurableSingletonClass R]
    (u : α → R → ℝ) (ε Δu : ℝ) (D : α) (r : R) :
    exponentialMechanism u ε Δu D {r} =
      ENNReal.ofReal (Real.exp (ε * u D r / (2 * Δu)) /
        ∑ r', Real.exp (ε * u D r' / (2 * Δu))) := by
  rw [exponentialMechanism_def, finiteBoltzmannMeasure_singleton _ _ (Set.mem_univ r),
    Set.Finite.toFinset_univ]

/-- The probability that the exponential mechanism releases an element of a measurable set `A`
is the sum of the normalized weights over `A`. -/
theorem measureReal_exponentialMechanism (u : α → R → ℝ) (ε Δu : ℝ) (D : α) {A : Set R}
    (hA : MeasurableSet A) :
    (exponentialMechanism u ε Δu D).real A = ∑ r, A.indicator (fun r ↦
      Real.exp (ε * u D r / (2 * Δu)) / ∑ r', Real.exp (ε * u D r' / (2 * Δu))) r := by
  rw [measureReal_def, exponentialMechanism_apply u ε Δu D hA,
    ENNReal.toReal_sum fun r _ ↦ by by_cases hr : r ∈ A <;> simp [hr]]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r ∈ A <;> simp [hr, Finset.sum_nonneg, div_nonneg, (Real.exp_pos _).le]

/-- The probability of a single output of the exponential mechanism is its normalized weight. -/
@[simp]
theorem measureReal_exponentialMechanism_singleton [MeasurableSingletonClass R]
    (u : α → R → ℝ) (ε Δu : ℝ) (D : α) (r : R) :
    (exponentialMechanism u ε Δu D).real {r} =
      Real.exp (ε * u D r / (2 * Δu)) / ∑ r', Real.exp (ε * u D r' / (2 * Δu)) := by
  rw [measureReal_def, exponentialMechanism_apply_singleton,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))]

/-- On a nonempty finite set the exponential mechanism releases probability measures. -/
instance isProbabilityMeasure_exponentialMechanism [Nonempty R] (u : α → R → ℝ) (ε Δu : ℝ)
    (D : α) : IsProbabilityMeasure (exponentialMechanism u ε Δu D) :=
  isProbabilityMeasure_finiteBoltzmannMeasure _ (fun _ _ ↦ (Real.exp_pos _).le)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨Classical.arbitrary R, by simp⟩)

/-- **Exponential mechanism**, privacy (Dwork–Roth, Thm 3.10). For `ε ≥ 0` and a utility of
sensitivity at most `Δu` in each output over neighbouring data sets, the exponential mechanism is
`ε`-differentially private. -/
theorem isDifferentiallyPrivate_exponentialMechanism [DecidableEq X]
    (u : (Fin n → X) → R → ℝ) {ε Δu : ℝ} (hε : 0 ≤ ε)
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → ∀ r, |u D r - u D' r| ≤ Δu) :
    IsDifferentiallyPrivate (exponentialMechanism u ε Δu) ε 0 := by
  -- A change of data set moves each exponent by at most `ε / 2`.
  have hexp : ∀ D D', hammingDist D D' ≤ 1 → ∀ r,
      Real.exp (ε * u D r / (2 * Δu)) ≤ Real.exp (ε / 2) * Real.exp (ε * u D' r / (2 * Δu)) := by
    intro D D' hD r
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := hsens D D' hD r
    rcases ((abs_nonneg _).trans h).eq_or_lt with hΔ | hΔ
    · rw [← hΔ]
      simp only [mul_zero, div_zero, add_zero]
      positivity
    have : ε * u D r ≤ ε * u D' r + ε * Δu := by nlinarith [le_abs_self (u D r - u D' r)]
    calc ε * u D r / (2 * Δu) ≤ (ε * u D' r + ε * Δu) / (2 * Δu) :=
          div_le_div_of_nonneg_right this (by linarith)
      _ = ε / 2 + ε * u D' r / (2 * Δu) := by field_simp; ring
  refine isDifferentiallyPrivate_iff.2 fun D D' hD A hA ↦ ?_
  rw [measureReal_exponentialMechanism u ε Δu D hA, measureReal_exponentialMechanism u ε Δu D' hA,
    add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hr : r ∈ A
  swap
  · simp [hr]
  simp only [Set.indicator_of_mem hr]
  have hZ : ∀ D, 0 < ∑ r', Real.exp (ε * u D r' / (2 * Δu)) := fun D ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨r, Finset.mem_univ r⟩
  rw [mul_div_assoc', div_le_div_iff₀ (hZ D) (hZ D')]
  have hsum : ∑ r', Real.exp (ε * u D' r' / (2 * Δu)) ≤
      Real.exp (ε / 2) * ∑ r', Real.exp (ε * u D r' / (2 * Δu)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r' _ ↦
      hexp D' D (by rwa [hammingDist_comm]) r'
  calc Real.exp (ε * u D r / (2 * Δu)) * ∑ r', Real.exp (ε * u D' r' / (2 * Δu))
      ≤ (Real.exp (ε / 2) * Real.exp (ε * u D' r / (2 * Δu))) *
          (Real.exp (ε / 2) * ∑ r', Real.exp (ε * u D r' / (2 * Δu))) :=
        mul_le_mul (hexp D D' hD r) hsum (hZ D').le (by positivity)
    _ = Real.exp ε * Real.exp (ε * u D' r / (2 * Δu)) *
          ∑ r', Real.exp (ε * u D r' / (2 * Δu)) := by
        rw [show Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) by
          rw [← Real.exp_add, add_halves]]
        ring

/-- **Exponential mechanism**, accuracy (Dwork–Roth, Thm 3.11). For `ε, Δu > 0`, `η > 0` and
every output `r₀`, the exponential mechanism releases an output whose utility is at most
`u(D, r₀) - (2 Δu / ε) (log |R| + log (1 / η))` with probability at most `η`. -/
theorem measureReal_exponentialMechanism_le [MeasurableSingletonClass R] (u : α → R → ℝ)
    {ε Δu : ℝ} (hε : 0 < ε) (hΔ : 0 < Δu) (D : α) (r₀ : R) {η : ℝ} (hη : 0 < η) :
    (exponentialMechanism u ε Δu D).real {r | u D r ≤
      u D r₀ - 2 * Δu / ε * (Real.log (Fintype.card R) + Real.log (1 / η))} ≤ η := by
  set L := Real.log (Fintype.card R) + Real.log (1 / η) with hL
  set w : R → ℝ := fun r ↦ Real.exp (ε * u D r / (2 * Δu))
  have hc : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨r₀⟩)
  have hZ : w r₀ ≤ ∑ r, w r :=
    Finset.single_le_sum (f := w) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ r₀)
  have hZ0 : 0 < ∑ r, w r := (Real.exp_pos _).trans_le hZ
  -- Each output of low utility has weight at most `η / |R|` times the weight of `r₀`.
  have hlow : ∀ r, u D r ≤ u D r₀ - 2 * Δu / ε * L → w r ≤ w r₀ * (η / Fintype.card R) := by
    intro r hr
    have h : ε * u D r / (2 * Δu) ≤ ε * u D r₀ / (2 * Δu) - L := by
      calc ε * u D r / (2 * Δu) ≤ ε * (u D r₀ - 2 * Δu / ε * L) / (2 * Δu) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hε.le) (by linarith)
        _ = ε * u D r₀ / (2 * Δu) - L := by field_simp
    calc w r ≤ Real.exp (ε * u D r₀ / (2 * Δu) - L) := Real.exp_le_exp.2 h
      _ = w r₀ * (η / Fintype.card R) := by
        rw [hL, Real.exp_sub, Real.exp_add, Real.exp_log hc, one_div, Real.log_inv, Real.exp_neg,
          Real.exp_log hη]
        simp only [w]
        field_simp
  rw [measureReal_exponentialMechanism u ε Δu D (Set.toFinite _).measurableSet]
  calc ∑ r, _ ≤ ∑ _r : R, w r₀ * (η / Fintype.card R) / ∑ r, w r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        by_cases hr : u D r ≤ u D r₀ - 2 * Δu / ε * L
        · rw [Set.indicator_of_mem hr]
          exact div_le_div_of_nonneg_right (hlow r hr) hZ0.le
        · rw [Set.indicator_of_notMem hr]
          positivity
    _ = η * (w r₀ / ∑ r, w r) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
    _ ≤ η := mul_le_of_le_one_right hη.le ((div_le_one hZ0).2 hZ)

/-- **Exponential mechanism** (Dwork–Roth, Thms 3.10 and 3.11). For `ε, Δu > 0` and a utility of
sensitivity at most `Δu` in each output, the exponential mechanism is `ε`-differentially private,
and, for every `η > 0`, its released utility falls `(2 Δu / ε) (log |R| + log (1 / η))` below the
utility of any given output with probability at most `η`. -/
theorem exponentialMechanism_spec [MeasurableSingletonClass R] [DecidableEq X]
    (u : (Fin n → X) → R → ℝ) (ε Δu : ℝ) (hε : 0 < ε) (hΔ : 0 < Δu)
    (hsens : ∀ D D', hammingDist D D' ≤ 1 → ∀ r, |u D r - u D' r| ≤ Δu) :
    IsDifferentiallyPrivate (exponentialMechanism u ε Δu) ε 0 ∧
      ∀ (D : Fin n → X) (r₀ : R) (η : ℝ), 0 < η →
        (exponentialMechanism u ε Δu D).real {r | u D r ≤
          u D r₀ - 2 * Δu / ε * (Real.log (Fintype.card R) + Real.log (1 / η))} ≤ η :=
  ⟨isDifferentiallyPrivate_exponentialMechanism u hε.le hsens,
    fun D r₀ _ hη ↦ measureReal_exponentialMechanism_le u hε hΔ D r₀ hη⟩

end Exponential

end TauCeti

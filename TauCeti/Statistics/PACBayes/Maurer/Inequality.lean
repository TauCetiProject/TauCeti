/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.Integration
import TauCeti.Statistics.PACBayes.Maurer.Basic
import TauCeti.Statistics.PACBayes.Risk

/-!
# Maurer's inequality for the binary relative entropy of a sample mean

Let `M` be the mean of `n ≥ 1` independent variables with values in `[0, 1]` and common mean `p`.
Maurer's inequality is the exponential moment bound `E exp (n klBin M p) ≤ 2 √n`, where `klBin` is
the binary relative entropy `TauCeti.klBin`. Combined with the change of measure inequality
`MeasureTheory.Measure.measure_exists_integral_gt_klDiv_add_log_le_of_ae_le`, it is the source of
the PAC-Bayesian bounds in relative entropy form.

The proof compares the variables with Bernoulli variables. The mean of a nonnegative function of the
variables that is convex on the cube `[0, 1]ⁿ` is at most its mean for independent Bernoulli
variables with the same means
(`ProbabilityTheory.iIndepFun.lintegral_ofReal_comp_le_sum_indicator_one`). For the convex function
`x ↦ exp (n klBin ((∑ i, x i) / n) p)` with `p ∈ (0, 1)` the Bernoulli mean is
`∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k)`, which does not depend on `p` and is at most
`2 √n` (`TauCeti.PACBayes.sum_choose_mul_pow_le_two_mul_sqrt`).

## Main results

* `ProbabilityTheory.iIndepFun.lintegral_exp_mul_klBin_le`: Maurer's inequality for independent
  variables with values in `[0, 1]` and a common mean.
* `ProbabilityTheory.iIndepFun.lintegral_exp_mul_klBin_eq_sum`: the exact value for independent
  variables with values in `{0, 1}` and common mean in `(0, 1)`.
* `TauCeti.PACBayes.lintegral_exp_mul_klBin_le`: Maurer's inequality for a function with values in
  `[0, 1]` on an i.i.d. sample.
* `TauCeti.PACBayes.lintegral_exp_mul_klBin_sub_log_le`: the same inequality normalized to an
  exponential moment at most `1`, for samples of any size.

## References

* A. Maurer, *A note on the PAC Bayesian theorem*, arXiv:cs/0411099 (2004), inequality (1) (p. 1),
  Theorem 1 and the estimate below it (p. 3), Lemma 3 (p. 4) and the proof of Theorem 1 (pp. 5–6).

Maurer takes i.i.d. variables and `n ≥ 8`. Here the variables are independent with a common mean,
and `n ≥ 1`. No measurability is assumed in Maurer's inequality: if one of the variables is not
almost everywhere measurable, then the common mean is the junk value `0`, and `klBin a 0 ≤ 0` for
`a ∈ [0, 1]`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Real (exp log)

namespace TauCeti.PACBayes

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- The integrand of Maurer's inequality is a convex function of the point of the cube. -/
private lemma convexOn_exp_mul_klBin (p : ℝ) :
    ConvexOn ℝ (Icc 0 1) fun x : ι → ℝ ↦
      exp (Fintype.card ι * klBin ((∑ i, x i) / Fintype.card ι) p) := by
  have hexp := convexOn_exp.comp_of_mapsTo
    ((convexOn_klBin_left p).smul (Nat.cast_nonneg (Fintype.card ι)))
    (Real.exp_monotone.monotoneOn _) (mapsTo_univ _ _)
  have hcomp := hexp.comp_linearMap
    ((Fintype.card ι : ℝ)⁻¹ • ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  simp only [Function.comp_def, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    smul_eq_mul, inv_mul_eq_div] at hcomp
  exact hcomp.subset (fun x hx ↦ by simpa [inv_mul_eq_div] using
    Finset.univ.sum_div_card_mem_Icc fun i _ ↦ ⟨hx.1 i, hx.2 i⟩) (convex_Icc 0 1)

/-- The mean of the integrand of Maurer's inequality at independent Bernoulli variables of common
mean `p ∈ (0, 1)` does not depend on `p`: sets of `k` indices contribute
`C(n, k) (k / n)^k (1 - k / n)^(n - k)`. -/
private lemma sum_prod_mul_prod_compl_mul_exp_mul_klBin [DecidableEq ι] {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∑ s : Finset ι, ENNReal.ofReal ((∏ _i ∈ s, p) * ∏ _i ∈ sᶜ, (1 - p)) *
        ENNReal.ofReal (exp (Fintype.card ι *
          klBin ((∑ i, (s : Set ι).indicator (1 : ι → ℝ) i) / Fintype.card ι) p)) =
      ENNReal.ofReal (∑ k ∈ Finset.range (Fintype.card ι + 1), ((Fintype.card ι).choose k : ℝ) *
        ((k : ℝ) / Fintype.card ι) ^ k *
          (1 - (k : ℝ) / Fintype.card ι) ^ (Fintype.card ι - k)) := by
  have hw (s : Finset ι) : 0 ≤ (∏ _i ∈ s, p) * ∏ _i ∈ sᶜ, (1 - p) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hp.1.le)
      (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.2 hp.2.le)
  simp_rw [← ENNReal.ofReal_mul (hw _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ mul_nonneg (hw s) (Real.exp_nonneg _)]
  refine congrArg ENNReal.ofReal ?_
  set n := Fintype.card ι
  have hterm (s : Finset ι) : ((∏ _i ∈ s, p) * ∏ _i ∈ sᶜ, (1 - p)) *
      exp (n * klBin ((∑ i, (s : Set ι).indicator (1 : ι → ℝ) i) / n) p) =
        ((s.card : ℝ) / n) ^ s.card * (1 - (s.card : ℝ) / n) ^ (n - s.card) := by
    rw [← pow_mul_pow_mul_exp_mul_klBin hp s.card_le_univ]
    simp [indicator_apply, Finset.card_compl, n]
  simp_rw [hterm]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
    fun k ↦ ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)]
  simp [n, mul_assoc]

/-- Maurer's inequality at `p ∈ {0, 1}`, where the exponent is nonpositive. -/
private lemma lintegral_exp_mul_klBin_le_of_eq_zero_or_one [Nonempty ι] [IsProbabilityMeasure μ]
    (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1) {p : ℝ} (hp : p = 0 ∨ p = 1) :
    ∫⁻ ω, ENNReal.ofReal
        (exp (Fintype.card ι * klBin ((∑ i, X i ω) / Fintype.card ι) p)) ∂μ ≤
      ENNReal.ofReal (2 * √(Fintype.card ι)) := by
  have hn : (1 : ℝ) ≤ √(Fintype.card ι) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  calc _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono_ae (by
        filter_upwards [ae_all_iff.2 h01] with ω hω
        rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (klBin_nonpos_of_eq_zero_or_one
            (Finset.univ.sum_div_card_mem_Icc fun i _ ↦ hω i) hp))
    _ = 1 := by simp
    _ ≤ _ := ENNReal.one_le_ofReal.2 (by linarith)

/-- **Maurer's inequality.** Let `X i`, `i ∈ ι`, be `n ≥ 1` independent variables with values in
`[0, 1]` almost surely and common mean `p`. Then their average `M` satisfies
`E exp (n klBin M p) ≤ 2 √n`. No measurability is assumed. For `p ∈ {0, 1}` and almost everywhere
measurable variables, `M = p` and `klBin M p = 0` almost surely. -/
theorem _root_.ProbabilityTheory.iIndepFun.lintegral_exp_mul_klBin_le [Nonempty ι]
    (h_indep : iIndepFun X μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc 0 1) {p : ℝ}
    (hp : ∀ i, μ[X i] = p) :
    ∫⁻ ω, ENNReal.ofReal
        (exp (Fintype.card ι * klBin ((∑ i, X i ω) / Fintype.card ι) p)) ∂μ ≤
      ENNReal.ofReal (2 * √(Fintype.card ι)) := by
  classical
  have := h_indep.isProbabilityMeasure
  by_cases hp01 : p = 0 ∨ p = 1
  · exact lintegral_exp_mul_klBin_le_of_eq_zero_or_one h01 hp01
  rw [not_or] at hp01
  have hX (i : ι) : Integrable (X i) μ := .of_integral_ne_zero ((hp i).trans_ne hp01.1)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hpI : p ∈ Icc 0 1 := by
    simpa only [hp i] using (convex_Icc 0 1).integral_mem isClosed_Icc (h01 i) (hX i)
  refine (h_indep.lintegral_ofReal_comp_le_sum_indicator_one (fun i ↦ (hX i).aemeasurable) h01
    (convexOn_exp_mul_klBin p)).trans ?_
  simp_rw [hp]
  rw [sum_prod_mul_prod_compl_mul_exp_mul_klBin ⟨hpI.1.lt_of_ne' hp01.1, hpI.2.lt_of_ne hp01.2⟩]
  exact ENNReal.ofReal_le_ofReal (sum_choose_mul_pow_le_two_mul_sqrt Fintype.card_ne_zero)

/-- **The exponential moment of Bernoulli variables.** Let `X i`, `i ∈ ι`, be `n` independent
variables with values in `{0, 1}` almost surely and common mean `p ∈ (0, 1)`. Then their average `M`
satisfies `E exp (n klBin M p) = ∑_{k=0}^n C(n, k) (k / n)^k (1 - k / n)^(n - k)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.lintegral_exp_mul_klBin_eq_sum
    (h_indep : iIndepFun X μ) (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1) {p : ℝ}
    (hp : ∀ i, μ[X i] = p) (hp01 : p ∈ Ioo 0 1) :
    ∫⁻ ω, ENNReal.ofReal
        (exp (Fintype.card ι * klBin ((∑ i, X i ω) / Fintype.card ι) p)) ∂μ =
      ENNReal.ofReal (∑ k ∈ Finset.range (Fintype.card ι + 1), ((Fintype.card ι).choose k : ℝ) *
        ((k : ℝ) / Fintype.card ι) ^ k *
          (1 - (k : ℝ) / Fintype.card ι) ^ (Fintype.card ι - k)) := by
  classical
  have hX (i : ι) : Integrable (X i) μ := .of_integral_ne_zero ((hp i).trans_ne hp01.1.ne')
  rw [h_indep.lintegral_comp_eq_sum_indicator_one (fun i ↦ (hX i).aemeasurable) h01
    fun x ↦ ENNReal.ofReal (exp (Fintype.card ι * klBin ((∑ i, x i) / Fintype.card ι) p))]
  simp_rw [hp]
  rw [sum_prod_mul_prod_compl_mul_exp_mul_klBin hp01]

/-- **Maurer's inequality for a sample.** Let `g` have values in `[0, 1]` almost surely under a
probability measure `P`, and let `S` be a sample of size `n ≠ 0` drawn from the product of `P`. The
sample mean `M(S) = (∑ i, g (S i)) / n` and the mean `∫ g dP` satisfy
`E exp (n klBin (M(S)) (∫ g dP)) ≤ 2 √n`. -/
theorem lintegral_exp_mul_klBin_le {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    [IsProbabilityMeasure P] {g : Z → ℝ} (hg01 : ∀ᵐ z ∂P, g z ∈ Icc 0 1) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ENNReal.ofReal (2 * √n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero hn)
  have h01 (i : Fin n) : ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P), g (S i) ∈ Icc 0 1 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ P) i).ae hg01
  by_cases hg : AEMeasurable g P
  · simpa using (iIndepFun_pi fun _ : Fin n ↦ hg).lintegral_exp_mul_klBin_le h01
      fun i ↦ integral_comp_eval (μ := fun _ : Fin n ↦ P) hg.aestronglyMeasurable
  · simpa using lintegral_exp_mul_klBin_le_of_eq_zero_or_one h01
      (.inl (integral_undef fun h ↦ hg h.aemeasurable))

/-- **Maurer's inequality for a sample, normalized to an exponential moment at most `1`**, the form
the change of measure inequality takes. Let `g` have values in `[0, 1]` almost surely under a
probability measure `P` (or the zero measure), and let `S` be a sample of size `n` drawn from the
product of `P`. The sample mean `M(S) = (∑ i, g (S i)) / n` and the mean `∫ g dP` satisfy
`E exp (n klBin (M(S)) (∫ g dP) - log (2 √n)) ≤ 1`. For the empty sample the exponent is `0`. -/
theorem lintegral_exp_mul_klBin_sub_log_le {Z : Type*} [MeasurableSpace Z] {P : Measure Z}
    [IsZeroOrProbabilityMeasure P] {g : Z → ℝ} (hg01 : ∀ᵐ z ∂P, g z ∈ Icc 0 1) {n : ℕ} :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin ((∑ i, g (S i)) / n) (∫ z, g z ∂P) - log (2 * √n)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · rw [Measure.pi_eq_zero_of_eq_zero (k := ⟨0, Nat.pos_of_ne_zero hn⟩) rfl]
    simp
  have hpos : 0 < 2 * √(n : ℝ) := by positivity
  simp_rw [Real.exp_sub, Real.exp_log hpos, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne'),
    ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  simpa only [one_mul, div_eq_mul_inv] using lintegral_exp_mul_klBin_le hg01 hn

/-! ### Checks -/

/-- For a loss with values in `[0, 1]` at the hypothesis `θ`, Maurer's inequality compares the
empirical risk with the risk. -/
example {Θ Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {ℓ : Θ → Z → ℝ} {θ : Θ} (h : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ S, ENNReal.ofReal (exp (n * klBin (empiricalRisk ℓ S θ) (risk P ℓ θ)))
        ∂(Measure.pi fun _ : Fin n ↦ P) ≤ ENNReal.ofReal (2 * √n) := by
  simpa only [empiricalRisk_def, risk_def] using lintegral_exp_mul_klBin_le h hn

/-- Maurer's inequality is an equality at `n = 1` for every variable with values in `{0, 1}` and
mean in `(0, 1)`. -/
example [IsProbabilityMeasure μ] {X : Fin 1 → Ω → ℝ} (h01 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    {p : ℝ} (hp : ∀ i, μ[X i] = p) (hp01 : p ∈ Ioo 0 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (Fintype.card (Fin 1) *
        klBin ((∑ i, X i ω) / Fintype.card (Fin 1)) p)) ∂μ =
      ENNReal.ofReal (2 * √(Fintype.card (Fin 1))) := by
  rw [iIndepFun.of_subsingleton.lintegral_exp_mul_klBin_eq_sum h01 hp hp01]
  norm_num [Finset.sum_range_succ]

/-- The exponential moments of Bernoulli variables for `1 ≤ n ≤ 7`. -/
example : [1, 2, 3, 4, 5, 6, 7].map (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)) =
    [2, 5 / 2, 26 / 9, 103 / 32, 2194 / 625, 1223 / 324, 472730 / 117649] := by
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Maurer's inequality fails for the empty sample: its left side is `1` and its right side `0`. -/
example {Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] (g : Z → ℝ) :
    ¬ ∫⁻ S, ENNReal.ofReal (exp ((0 : ℕ) * klBin ((∑ i, g (S i)) / (0 : ℕ)) (∫ z, g z ∂P)))
        ∂(Measure.pi fun _ : Fin 0 ↦ P) ≤ ENNReal.ofReal (2 * √(0 : ℕ)) := by
  simp

end TauCeti.PACBayes

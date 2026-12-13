/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Statistics.PACBayes.Risk
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Moments.Pi
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Chord

/-!
# Catoni's exponential moment bound for Bernoulli laws

For `a > 0`, Catoni's function `Φₐ(p) = −log (1 − p (1 − exp (−a))) / a` is an increasing convex
function on `(-∞, 1]` with `Φₐ(0) = 0` and `Φₐ(1) = 1`, and `Φₐ(p) ≤ q` exactly when
`p ≤ (1 − exp (−a q)) / (1 − exp (−a))`. It measures the exponential moments of an empirical mean
of i.i.d. variables in `[0, 1]`: for a loss with values in `[0, 1]` at a hypothesis `θ`, a sample of
size `n` and every real `β`,
`E exp (β (Φ_{β/n}(risk) − empirical risk)) ≤ 1`,
with equality when the loss takes only the values `0` and `1`, that is, when the loss is a
Bernoulli variable. Combined with the PAC-Bayesian change of measure inequality, this gives
Catoni's bound for Bernoulli exponential moments (`TauCeti.PACBayes.catoni_bernoulli_bound`).

The proof compares the loss with a Bernoulli variable of the same mean. By convexity of the
exponential, `exp (−a x) ≤ 1 − x (1 − exp (−a))` for `x ∈ [0, 1]`
(`Real.exp_mul_le_one_sub_mul`), with equality at `0` and `1`, so
`E exp (−a ℓ) ≤ 1 − risk · (1 − exp (−a))`. The moment generating function of the empirical risk
is the `n`-th power of that of one data point, because the coordinates of the sample are independent
(`TauCeti.mgf_sum_pi`), and `exp (−β Φ_{β/n}(p))` is exactly
`(1 − p (1 − exp (−β/n)))ⁿ`.

## Main definitions and results

* `TauCeti.PACBayes.catoniPhi`: Catoni's function `Φₐ`.
* `TauCeti.PACBayes.catoniPhi_le_iff`: the inverse of `Φₐ` on `(-∞, 1]`.
* `TauCeti.PACBayes.strictMonoOn_catoniPhi`: `Φₐ` is strictly increasing on `(-∞, 1]`, and
  `TauCeti.PACBayes.mapsTo_catoniPhi`: it maps `[0, 1]` to itself.
* `TauCeti.PACBayes.catoniPhi_one_sub_exp_div`: `Φₐ` evaluated at its explicit inverse, and
  `TauCeti.PACBayes.bijOn_catoniPhi`: `Φₐ` is a bijection of `[0, 1]` onto itself.
* `TauCeti.PACBayes.convexOn_catoniPhi`: `Φₐ` is convex on `(-∞, 1]`.
* `TauCeti.PACBayes.mgf_empiricalRisk`: the moment generating function of the empirical risk at
  `t` is the `n`-th power of that of the loss at `t / n`.
* `TauCeti.PACBayes.integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le`: Catoni's exponential
  moment bound, and `TauCeti.PACBayes.integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_eq_one`,
  its equality case for losses with values in `{0, 1}`.

## References

* O. Catoni, *PAC-Bayesian supervised classification: the thermodynamics of statistical
  learning*, IMS Lecture Notes Monograph Series 56 (2007), arXiv:0712.0248, (1.1) and
  Lemma 1.1.1.
* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Foundations and Trends in
  Machine Learning 17 (2024), arXiv:2110.11216, §3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Real (exp log)

namespace TauCeti.PACBayes

/-- Catoni's function `Φₐ(p) = −log (1 − p (1 − exp (−a))) / a`. For `a > 0` it is an increasing
convex function on `(-∞, 1]` mapping `[0, 1]` onto itself, and `exp (−n a Φₐ(p))` is the moment
generating function at `−a` of the sum of `n` independent Bernoulli variables of mean `p`. For
`a = 0` it is the junk value `0`. -/
noncomputable def catoniPhi (a p : ℝ) : ℝ :=
  -log (1 - p * (1 - exp (-a))) / a

/-- The formula defining Catoni's function. -/
theorem catoniPhi_def (a p : ℝ) : catoniPhi a p = -log (1 - p * (1 - exp (-a))) / a := (rfl)

/-- Catoni's function at the parameter `0` is the junk value `0`. -/
@[simp]
theorem catoniPhi_zero_left (p : ℝ) : catoniPhi 0 p = 0 := by
  simp [catoniPhi_def]

/-- Catoni's function vanishes at `0`. -/
@[simp]
theorem catoniPhi_zero_right (a : ℝ) : catoniPhi a 0 = 0 := by
  simp [catoniPhi_def]

/-- Catoni's function takes the value `1` at `1`, for every nonzero parameter. -/
@[simp]
theorem catoniPhi_one_right {a : ℝ} (ha : a ≠ 0) : catoniPhi a 1 = 1 := by
  simp [catoniPhi_def, ha]

/-- Scaling Catoni's function by its parameter removes the division: `a Φₐ(p)` is
`−log (1 − p (1 − exp (−a)))`, also for `a = 0`. -/
theorem mul_catoniPhi (a p : ℝ) : a * catoniPhi a p = -log (1 - p * (1 - exp (-a))) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [catoniPhi_def, mul_div_cancel₀ _ ha]

/-- Catoni's function is measurable. -/
@[fun_prop]
theorem measurable_catoniPhi (a : ℝ) : Measurable (catoniPhi a) := by
  rw [funext (catoniPhi_def a)]
  fun_prop

/-- **The inverse of Catoni's function.** For `a > 0` and `p ≤ 1`, `Φₐ(p) ≤ q` exactly when
`p ≤ (1 − exp (−a q)) / (1 − exp (−a))`. -/
theorem catoniPhi_le_iff {a p q : ℝ} (ha : 0 < a) (hp : p ≤ 1) :
    catoniPhi a p ≤ q ↔ p ≤ (1 - exp (-(a * q))) / (1 - exp (-a)) := by
  rw [catoniPhi_def, div_le_iff₀ ha, neg_le,
    Real.le_log_iff_exp_le (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hp),
    le_div_iff₀ (Real.one_sub_exp_neg_pos ha), mul_comm q a]
  constructor <;> intro h <;> linarith

/-- For `a > 0`, Catoni's function is strictly increasing on `(-∞, 1]`, by monotonicity of the
logarithm. -/
theorem strictMonoOn_catoniPhi {a : ℝ} (ha : 0 < a) : StrictMonoOn (catoniPhi a) (Iic 1) := by
  intro p _ q hq hpq
  rw [catoniPhi_def, catoniPhi_def]
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log
    (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hq)
    (sub_lt_sub_left (mul_lt_mul_of_pos_right hpq (Real.one_sub_exp_neg_pos ha)) 1))) ha

/-- For `a > 0` and `p, q ≤ 1`, `Φₐ(p) ≤ Φₐ(q)` exactly when `p ≤ q`. -/
theorem catoniPhi_le_catoniPhi_iff {a p q : ℝ} (ha : 0 < a) (hp : p ≤ 1) (hq : q ≤ 1) :
    catoniPhi a p ≤ catoniPhi a q ↔ p ≤ q :=
  (strictMonoOn_catoniPhi ha).le_iff_le hp hq

/-- For `a > 0` and `p, q ≤ 1`, `Φₐ(p) < Φₐ(q)` exactly when `p < q`. -/
theorem catoniPhi_lt_catoniPhi_iff {a p q : ℝ} (ha : 0 < a) (hp : p ≤ 1) (hq : q ≤ 1) :
    catoniPhi a p < catoniPhi a q ↔ p < q :=
  (strictMonoOn_catoniPhi ha).lt_iff_lt hp hq

/-- For `a > 0`, Catoni's function is at most `1` on `(-∞, 1]`. -/
theorem catoniPhi_le_one {a p : ℝ} (ha : 0 < a) (hp : p ≤ 1) : catoniPhi a p ≤ 1 := by
  rwa [catoniPhi_le_iff ha hp, mul_one, div_self (Real.one_sub_exp_neg_pos ha).ne']

/-- Catoni's function is nonnegative on `[0, 1]`, for every parameter. -/
theorem catoniPhi_nonneg {a p : ℝ} (hp : p ∈ Icc 0 1) : 0 ≤ catoniPhi a p := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · -- for `a < 0` the argument of the logarithm is at least `1`, and the division flips the sign
    have hc : 1 - exp (-a) < 0 := sub_neg.2 (Real.one_lt_exp_iff.2 (neg_pos.2 ha))
    rw [catoniPhi_def]
    exact div_nonneg_of_nonpos (neg_nonpos.2 (Real.log_nonneg (by nlinarith [hp.1]))) ha.le
  · simp
  · rw [catoniPhi_def]
    refine div_nonneg (neg_nonneg.2 (Real.log_nonpos
      (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hp.2).le ?_)) ha.le
    nlinarith [hp.1, Real.one_sub_exp_neg_pos ha]

/-- For `a > 0`, Catoni's function maps `[0, 1]` to itself. -/
theorem mapsTo_catoniPhi {a : ℝ} (ha : 0 < a) : MapsTo (catoniPhi a) (Icc 0 1) (Icc 0 1) :=
  fun _ hp ↦ ⟨catoniPhi_nonneg hp, catoniPhi_le_one ha hp.2⟩

/-- **The explicit inverse of Catoni's function.** For `a > 0`, `Φₐ` takes the value `q` at
`(1 − exp (−a q)) / (1 − exp (−a))`. -/
theorem catoniPhi_one_sub_exp_div {a : ℝ} (ha : 0 < a) (q : ℝ) :
    catoniPhi a ((1 - exp (-(a * q))) / (1 - exp (-a))) = q := by
  rw [catoniPhi_def, div_mul_cancel₀ _ (Real.one_sub_exp_neg_pos ha).ne', sub_sub_cancel,
    Real.log_exp, neg_neg, mul_div_cancel_left₀ _ ha.ne']

/-- For `a > 0`, Catoni's function is a bijection of `[0, 1]` onto itself, with inverse
`q ↦ (1 − exp (−a q)) / (1 − exp (−a))`. -/
theorem bijOn_catoniPhi {a : ℝ} (ha : 0 < a) : BijOn (catoniPhi a) (Icc 0 1) (Icc 0 1) := by
  refine ⟨mapsTo_catoniPhi ha, (strictMonoOn_catoniPhi ha).injOn.mono Icc_subset_Iic_self,
    fun q hq ↦ ⟨_, ⟨div_nonneg ?_ (Real.one_sub_exp_neg_pos ha).le, ?_⟩,
      catoniPhi_one_sub_exp_div ha q⟩⟩
  · exact sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hq.1]))
  · rw [div_le_one (Real.one_sub_exp_neg_pos ha)]
    exact sub_le_sub_left (Real.exp_le_exp.2 (by nlinarith [hq.2])) 1

/-- For `a > 0`, Catoni's function is continuous on `(-∞, 1]`, where its logarithm has a positive
argument. -/
theorem continuousOn_catoniPhi {a : ℝ} (ha : 0 < a) : ContinuousOn (catoniPhi a) (Iic 1) := by
  rw [funext (catoniPhi_def a)]
  exact ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).log
    fun p hp ↦ (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hp).ne').neg.div_const a

/-- For `a > 0`, Catoni's function is convex on `(-∞, 1]`, by concavity of the logarithm. -/
theorem convexOn_catoniPhi {a : ℝ} (ha : 0 < a) : ConvexOn ℝ (Iic 1) (catoniPhi a) := by
  refine ⟨convex_Iic 1, fun x hx y hy s t hs ht hst ↦ ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hx)
    (Real.one_sub_mul_one_sub_exp_neg_pos ha.le hy) hs ht hst
  simp only [smul_eq_mul] at h ⊢
  have heq : 1 - (s * x + t * y) * (1 - exp (-a)) =
      s * (1 - x * (1 - exp (-a))) + t * (1 - y * (1 - exp (-a))) := by
    linear_combination (1 : ℝ) * hst.symm
  rw [catoniPhi_def, catoniPhi_def, catoniPhi_def, heq]
  convert div_le_div_of_nonneg_right (neg_le_neg h) ha.le using 1
  ring

variable {Θ Z : Type*} [MeasurableSpace Z] {P : Measure Z} {ℓ : Θ → Z → ℝ} {θ : Θ} {n : ℕ}

/-- **The moment generating function of the empirical risk.** Under the product of `P`, the
coordinates of the sample are independent, so the moment generating function of the empirical
risk at `t` is the `n`-th power of that of the loss at `t / n`. -/
theorem mgf_empiricalRisk [SigmaFinite P] (t : ℝ) :
    mgf (fun S ↦ empiricalRisk ℓ S θ) (Measure.pi fun _ : Fin n ↦ P) t =
      mgf (ℓ θ) P (t / n) ^ n := by
  have h (S : Fin n → Z) : t * empiricalRisk ℓ S θ = t / n * ∑ i, ℓ θ (S i) := by
    rw [empiricalRisk_def]
    ring
  simpa [mgf, h] using mgf_sum_pi (μ := fun _ : Fin n ↦ P) (fun _ ↦ ℓ θ) (t / n)

/-- The exponential moment `E exp (β (c − empirical risk))` factors as
`exp (β c) (E exp (−(β / n) ℓ θ))ⁿ`, by `mgf_empiricalRisk`. -/
private lemma integral_exp_mul_sub_empiricalRisk [SigmaFinite P] (β c : ℝ) :
    ∫ S, exp (β * (c - empiricalRisk ℓ S θ)) ∂(Measure.pi fun _ : Fin n ↦ P) =
      exp (β * c) * (∫ z, exp (-(β / n) * ℓ θ z) ∂P) ^ n := by
  have hmgf := mgf_empiricalRisk (P := P) (ℓ := ℓ) (θ := θ) (n := n) (-β)
  rw [mgf, mgf] at hmgf
  simp_rw [mul_sub, sub_eq_add_neg, Real.exp_add, integral_const_mul, ← neg_mul, hmgf, neg_div]

variable [IsProbabilityMeasure P]

/-- For a loss with values in `[0, 1]` at `θ`, `E (1 − ℓ θ (1 − exp t)) = 1 − risk · (1 − exp t)`:
the moment generating function at `t` of a Bernoulli variable with the same mean. -/
private lemma integral_one_sub_mul_one_sub_exp (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) (t : ℝ) :
    ∫ z, 1 - ℓ θ z * (1 - exp t) ∂P = 1 - risk P ℓ θ * (1 - exp t) := by
  have hint : Integrable (ℓ θ) P := .of_mem_Icc 0 1 hm hb
  rw [integral_sub (integrable_const 1) (hint.mul_const _), integral_mul_const, risk_def]
  simp

/-- **Comparison with a Bernoulli law.** For a loss with values in `[0, 1]` at `θ`, the moment
generating function of `ℓ θ` is at most that of a Bernoulli variable with the same mean:
`E exp (t ℓ θ) ≤ 1 − risk · (1 − exp t)` for every real `t`. -/
theorem integral_exp_mul_le_one_sub_risk_mul (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) (t : ℝ) :
    ∫ z, exp (t * ℓ θ z) ∂P ≤ 1 - risk P ℓ θ * (1 - exp t) := by
  have hint : Integrable (ℓ θ) P := .of_mem_Icc 0 1 hm hb
  calc ∫ z, exp (t * ℓ θ z) ∂P ≤ ∫ z, 1 - ℓ θ z * (1 - exp t) ∂P :=
        integral_mono_ae (integrable_exp_mul_of_mem_Icc hm hb)
          ((integrable_const 1).sub (hint.mul_const _))
          (hb.mono fun z hz ↦ Real.exp_mul_le_one_sub_mul hz t)
    _ = 1 - risk P ℓ θ * (1 - exp t) := integral_one_sub_mul_one_sub_exp hm hb t

/-- **Bernoulli losses.** For a loss with values in `{0, 1}` at `θ`,
`E exp (t ℓ θ) = 1 − risk · (1 − exp t)` for every real `t`. -/
theorem integral_exp_mul_eq_one_sub_risk_mul (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z = 0 ∨ ℓ θ z = 1) (t : ℝ) :
    ∫ z, exp (t * ℓ θ z) ∂P = 1 - risk P ℓ θ * (1 - exp t) := by
  rw [integral_congr_ae (g := fun z ↦ 1 - ℓ θ z * (1 - exp t))
      (hb.mono fun z hz ↦ by rcases hz with h | h <;> simp [h]),
    integral_one_sub_mul_one_sub_exp hm (hb.mono fun _ h ↦ by rcases h with h | h <;> simp [h]) t]

/-- The value `Φ_{β/n}(p)` at which Catoni's exponential moment balances: for `n ≠ 0` and
`p ∈ [0, 1]`, `exp (β Φ_{β/n}(p)) (1 − p (1 − exp (−β/n)))ⁿ = 1`. -/
private lemma exp_mul_catoniPhi_mul_pow (hn : n ≠ 0) (β : ℝ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    exp (β * catoniPhi (β / n) p) * (1 - p * (1 - exp (-(β / n)))) ^ n = 1 := by
  have hy : 0 < 1 - p * (1 - exp (-(β / n))) := by
    rcases hp.2.lt_or_eq with h | rfl
    · nlinarith [Real.exp_pos (-(β / n)), hp.1]
    · simpa using Real.exp_pos _
  have hβ : β * catoniPhi (β / n) p = n * (β / n * catoniPhi (β / n) p) := by
    rw [← mul_assoc, mul_div_cancel₀ β (Nat.cast_ne_zero.2 hn)]
  rw [hβ, mul_catoniPhi, mul_neg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hy,
    inv_mul_cancel₀ (pow_ne_zero n hy.ne')]

/-- **Catoni's exponential moment bound.** For a loss with values in `[0, 1]` at `θ`, a sample of
size `n` drawn from the product of `P` and every real `β`,
`E exp (β (Φ_{β/n}(risk) − empirical risk)) ≤ 1`. -/
theorem integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_le (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z ∈ Icc 0 1) (β : ℝ) :
    ∫ S, exp (β * (catoniPhi (β / n) (risk P ℓ θ) - empiricalRisk ℓ S θ))
      ∂(Measure.pi fun _ : Fin n ↦ P) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [integral_exp_mul_sub_empiricalRisk]
  calc exp (β * catoniPhi (β / n) (risk P ℓ θ)) * (∫ z, exp (-(β / n) * ℓ θ z) ∂P) ^ n
      ≤ exp (β * catoniPhi (β / n) (risk P ℓ θ)) *
          (1 - risk P ℓ θ * (1 - exp (-(β / n)))) ^ n := by
        gcongr
        exact integral_exp_mul_le_one_sub_risk_mul hm hb _
    _ = 1 := by simpa [sub_eq_add_neg] using exp_mul_catoniPhi_mul_pow hn β (risk_mem_Icc hb)

/-- **Catoni's exponential moment identity for Bernoulli losses.** For a loss with values in
`{0, 1}` at `θ`, a sample of size `n` drawn from the product of `P` and every real `β`,
`E exp (β (Φ_{β/n}(risk) − empirical risk)) = 1`. -/
theorem integral_exp_mul_catoniPhi_risk_sub_empiricalRisk_eq_one (hm : AEMeasurable (ℓ θ) P)
    (hb : ∀ᵐ z ∂P, ℓ θ z = 0 ∨ ℓ θ z = 1) (β : ℝ) :
    ∫ S, exp (β * (catoniPhi (β / n) (risk P ℓ θ) - empiricalRisk ℓ S θ))
      ∂(Measure.pi fun _ : Fin n ↦ P) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [integral_exp_mul_sub_empiricalRisk, integral_exp_mul_eq_one_sub_risk_mul hm hb]
  simpa [sub_eq_add_neg] using exp_mul_catoniPhi_mul_pow hn β
    (risk_mem_Icc (hb.mono fun _ h ↦ by rcases h with h | h <;> simp [h]))

end TauCeti.PACBayes

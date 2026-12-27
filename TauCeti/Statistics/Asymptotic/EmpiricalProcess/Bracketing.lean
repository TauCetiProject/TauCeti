/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Statistics.Asymptotic.EmpiricalProcess.Entropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.SuccPred.ENat
import TauCeti.Data.Fin.Crossing
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Bracketing numbers and bracketing entropy

Let `P` be a measure on `X` and `f : T → X → ℝ` a class of real-valued functions indexed by `T`.
An `ε`-bracket in `Lʳ(P)` is a pair `[l, u]` of measurable functions `X → ℝ` with
`eLpNorm (u - l) r P ≤ ε`; a function `g` belongs to `[l, u]` when `l ≤ g ≤ u` pointwise. The
bracketing number `P.bracketingNumber r f ε` is the least number of `ε`-brackets in `Lʳ(P)`
covering every `f t`, taking values in `ℕ∞`. The bracketing entropy integral
`P.bracketingEntropyIntegral f δ` integrates `√(log N_[](ε, f, L²(P)))` (`ENat.sqrtLog`) over
`(0, δ]` against Lebesgue measure, taking the value `∞` wherever the bracketing number is infinite.

When `P` is a probability measure and every `f t` is `P`-integrable, finite `L¹(P)` bracketing
numbers at every positive scale imply that the class is `P`-Glivenko–Cantelli
(`MeasureTheory.Measure.isGlivenkoCantelli_of_bracketingNumber_lt_top`). For a class of
square-integrable functions whose centred values `t ↦ f t x - ∫ y, f t y ∂P` are bounded at every
point `x`, a finite `L²(P)` bracketing entropy integral over `(0, 1]` implies that the class is
`P`-Donsker. As a concrete instance, for every `m ≥ 1`, `0 < r < ∞`, and real probability measure
`P` (including measures with atoms), the half-line indicators `1_{(-∞, t]}` on `ℝ` admit `m`
brackets of `Lʳ(P)`-size at most `m^{-1/r}`, obtained by placing grid points at the quantiles
`P.quantile (k / m)`; hence for every finite measure `P` on `ℝ`, their `Lʳ(P)` bracketing numbers
satisfy the explicit bound `max 1 ⌈P.real univ / ε ^ r.toReal⌉₊` for every `r ≠ ∞` and `ε > 0`,
and their `L²(P)` bracketing entropy integral is finite.

## Main definitions

In the namespace `MeasureTheory.Measure`:

* `bracketingNumber P r f ε`: the `Lʳ(P)` bracketing number of `f` at scale `ε`.
* `bracketingEntropyIntegral P f δ`: the `L²(P)` bracketing entropy integral of `f` on `(0, δ]`.

## Main results

In the namespace `MeasureTheory.Measure`:

* `bracketingNumber_le_natCast_iff`, `bracketingNumber_lt_top_iff`: characterizations of finite
  bracketing numbers by explicit finite families of brackets.
* `bracketingNumber_eq_zero_iff`, `bracketingNumber_of_isEmpty`,
  `bracketingNumber_le_one_of_subsingleton`, `bracketingNumber_eq_one_of_subsingleton`: values on
  empty and singleton classes.
* `bracketingNumber_anti`, `bracketingNumber_comp_le`, `bracketingNumber_mono_measure`,
  `bracketingNumber_smul_measure_le`, `bracketingNumber_mono_exponent`: monotonicity and scaling
  in the scale, index class, measure and exponent.
* `bracketingEntropyIntegral_of_nonpos`, `bracketingEntropyIntegral_mono`,
  `bracketingEntropyIntegral_comp_le`, `bracketingEntropyIntegral_mono_measure`,
  `bracketingEntropyIntegral_of_isEmpty`, `bracketingEntropyIntegral_of_subsingleton`,
  `bracketingEntropyIntegral_smul_measure_le`: basic properties of the bracketing entropy integral.
* `bracketingNumber_lt_top_of_bracketingEntropyIntegral_lt_top`,
  `tendsto_bracketingEntropyIntegral_zero`: finite bracketing entropy over `(0, δ]` (`δ > 0`)
  implies finite `L²(P)` bracketing numbers at every positive scale and convergence of the
  entropy integral to `0` at `0`.
* `bracketingNumber_indicator_Iic_le`, `bracketingNumber_indicator_Iic_ofReal_le`,
  `bracketingNumber_indicator_Iic_two_le`, `bracketingNumber_indicator_Iic_lt_top`,
  `bracketingEntropyIntegral_indicator_Iic_lt_top`: bracketing bounds and finite bracketing
  entropy for the half-line indicators `1_{(-∞, t]}` on `ℝ`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.2,
  Example 19.6, pp. 270–271.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.1.1, Definition 2.1.6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {X T : Type*} [MeasurableSpace X]

/-- The `Lʳ(P)` bracketing number `N_[](ε, f, Lʳ(P))` of a class `f : T → X → ℝ`: the least
number of measurable brackets `[lo j, up j]` with `eLpNorm (up j - lo j) r P ≤ ε` that cover
every `f t`. -/
def bracketingNumber (P : Measure X) (r : ℝ≥0∞) (f : T → X → ℝ) (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (N : ℕ) (lo : Fin N → X → ℝ) (up : Fin N → X → ℝ)
    (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
    (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (N : ℕ∞)

/-- Unfolding lemma for `MeasureTheory.Measure.bracketingNumber`. -/
theorem bracketingNumber_def (P : Measure X) (r : ℝ≥0∞) (f : T → X → ℝ) (ε : ℝ≥0∞) :
    P.bracketingNumber r f ε =
      ⨅ (N : ℕ) (lo : Fin N → X → ℝ) (up : Fin N → X → ℝ)
        (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (N : ℕ∞) :=
  (rfl)

/-- The `L²(P)` bracketing entropy integral `J_[](δ, f, L²(P)) = ∫₀^δ √(log N_[](ε, f, L²(P))) dε`,
with integrand `∞` where the bracketing number is infinite. -/
def bracketingEntropyIntegral (P : Measure X) (f : T → X → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ, (P.bracketingNumber 2 f (ENNReal.ofReal ε)).sqrtLog

/-- Unfolding lemma for `MeasureTheory.Measure.bracketingEntropyIntegral`. -/
theorem bracketingEntropyIntegral_def (P : Measure X) (f : T → X → ℝ) (δ : ℝ) :
    P.bracketingEntropyIntegral f δ =
      ∫⁻ ε in Ioc 0 δ, (P.bracketingNumber 2 f (ENNReal.ofReal ε)).sqrtLog :=
  (rfl)

section Basic

variable {r : ℝ≥0∞} {P : Measure X} {f : T → X → ℝ} {ε : ℝ≥0∞}

/-- The bracketing number is at most `N` if and only if `N` measurable brackets of `Lʳ(P)`-size
at most `ε` cover every member of the class. -/
theorem bracketingNumber_le_natCast_iff {N : ℕ} :
    P.bracketingNumber r f ε ≤ N ↔
      ∃ (lo up : Fin N → X → ℝ),
        (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε) ∧
        ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j := by
  constructor
  · intro h
    rw [← ENat.lt_add_one_iff (ENat.natCast_ne_top N), bracketingNumber_def] at h
    simp only [iInf_lt_iff, exists_prop] at h
    obtain ⟨M, lo, up, hvalid, hcov, hMN⟩ := h
    rw [ENat.lt_add_one_iff (ENat.natCast_ne_top N), Nat.cast_le] at hMN
    refine ⟨fun j ↦ if hj : j.val < M then lo ⟨j.val, hj⟩ else 0,
      fun j ↦ if hj : j.val < M then up ⟨j.val, hj⟩ else 0, fun j ↦ ?_, fun t ↦ ?_⟩
    · by_cases hj : j.val < M
      · simpa only [hj, ↓reduceDIte] using hvalid ⟨j.val, hj⟩
      · simp [hj, measurable_zero]
    · obtain ⟨j, hj⟩ := hcov t
      exact ⟨Fin.castLE hMN j, by simpa [j.isLt] using hj⟩
  · rintro ⟨lo, up, hvalid, hcov⟩
    rw [bracketingNumber_def]
    exact iInf_le_of_le N <| iInf_le_of_le lo <| iInf_le_of_le up <|
      iInf_le_of_le hvalid <| iInf_le_of_le hcov le_rfl

/-- The bracketing number is finite if and only if some finite family of measurable `ε`-brackets
covers the class. -/
theorem bracketingNumber_lt_top_iff :
    P.bracketingNumber r f ε < ⊤ ↔
      ∃ (N : ℕ) (lo up : Fin N → X → ℝ),
        (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε) ∧
        ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j := by
  constructor
  · intro h
    lift P.bracketingNumber r f ε to ℕ using h.ne with N hN
    exact ⟨N, bracketingNumber_le_natCast_iff.1 hN.symm.le⟩
  · rintro ⟨N, h⟩
    exact (bracketingNumber_le_natCast_iff.2 h).trans_lt (ENat.natCast_lt_top N)

/-- The bracketing number vanishes if and only if the index type is empty. -/
@[simp]
theorem bracketingNumber_eq_zero_iff : P.bracketingNumber r f ε = 0 ↔ IsEmpty T := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, bracketingNumber_le_natCast_iff]
  constructor
  · rintro ⟨_, _, _, hcov⟩
    exact ⟨fun t ↦ Fin.elim0 (hcov t).choose⟩
  · intro _
    exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun t ↦ isEmptyElim t⟩

/-- An empty class has bracketing number `0`. -/
@[simp]
theorem bracketingNumber_of_isEmpty [IsEmpty T] : P.bracketingNumber r f ε = 0 :=
  bracketingNumber_eq_zero_iff.2 ‹_›

/-- A subsingleton class of measurable functions has bracketing number at most `1`. -/
theorem bracketingNumber_le_one_of_subsingleton [Subsingleton T] (hf : ∀ t, Measurable (f t)) :
    P.bracketingNumber r f ε ≤ 1 := by
  rcases isEmpty_or_nonempty T with h | hne
  · simp
  · obtain ⟨t₀⟩ := hne
    refine (bracketingNumber_le_natCast_iff (N := 1)).2
      ⟨fun _ ↦ f t₀, fun _ ↦ f t₀, fun _ ↦ ⟨hf t₀, hf t₀, by simp⟩,
        fun t ↦ ⟨0, Subsingleton.elim t t₀ ▸ le_rfl, Subsingleton.elim t t₀ ▸ le_rfl⟩⟩

/-- A singleton class of a measurable function has bracketing number `1`. -/
@[simp]
theorem bracketingNumber_eq_one_of_subsingleton [Nonempty T] [Subsingleton T]
    (hf : ∀ t, Measurable (f t)) : P.bracketingNumber r f ε = 1 :=
  le_antisymm (bracketingNumber_le_one_of_subsingleton hf)
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2
      (mt bracketingNumber_eq_zero_iff.1 (not_isEmpty_of_nonempty T))))

/-- Comparison principle for bracketing numbers: any transformation sending a finite bracket cover
for the right-hand side to one of the same size for the left-hand side yields the inequality. -/
private theorem bracketingNumber_le_of_cover {T₁ T₂ : Type*} {P₁ P₂ : Measure X}
    {r₁ r₂ : ℝ≥0∞} {f₁ : T₁ → X → ℝ} {f₂ : T₂ → X → ℝ} {ε₁ ε₂ : ℝ≥0∞}
    (h : ∀ (N : ℕ) (lo up : Fin N → X → ℝ),
      (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r₂ P₂ ≤ ε₂) →
      (∀ t, ∃ j, lo j ≤ f₂ t ∧ f₂ t ≤ up j) →
      ∃ (lo' up' : Fin N → X → ℝ),
        (∀ j, Measurable (lo' j) ∧ Measurable (up' j) ∧ eLpNorm (up' j - lo' j) r₁ P₁ ≤ ε₁) ∧
        ∀ t, ∃ j, lo' j ≤ f₁ t ∧ f₁ t ≤ up' j) :
    P₁.bracketingNumber r₁ f₁ ε₁ ≤ P₂.bracketingNumber r₂ f₂ ε₂ := by
  rw [bracketingNumber_def P₂]
  exact le_iInf fun N ↦ le_iInf fun lo ↦ le_iInf fun up ↦ le_iInf fun hvalid ↦
    le_iInf fun hcov ↦ bracketingNumber_le_natCast_iff.2 (h N lo up hvalid hcov)

/-- The bracketing number is antitone in the bracket size `ε`. -/
theorem bracketingNumber_anti {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    P.bracketingNumber r f ε₂ ≤ P.bracketingNumber r f ε₁ :=
  bracketingNumber_le_of_cover fun _ lo up hvalid hcov ↦
    ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1, (hvalid j).2.2.trans hε⟩, hcov⟩

/-- Reindexing or passing to a subfamily does not increase the bracketing number. -/
theorem bracketingNumber_comp_le {T' : Type*} (g : T' → T) :
    P.bracketingNumber r (f ∘ g) ε ≤ P.bracketingNumber r f ε :=
  bracketingNumber_le_of_cover fun _ lo up hvalid hcov ↦ ⟨lo, up, hvalid, fun t' ↦ hcov (g t')⟩

/-- The bracketing number is monotone in the measure. -/
theorem bracketingNumber_mono_measure {Q : Measure X} (hPQ : P ≤ Q) :
    P.bracketingNumber r f ε ≤ Q.bracketingNumber r f ε :=
  bracketingNumber_le_of_cover fun _ lo up hvalid hcov ↦
    ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1,
      (eLpNorm_mono_measure _ hPQ).trans (hvalid j).2.2⟩, hcov⟩

/-- Scaling a measure by a constant `c` rescales the `Lʳ` bracket scale by `c ^ (1 / r.toReal)`. -/
theorem bracketingNumber_smul_measure_le (P : Measure X) (c : ℝ≥0∞) :
    (c • P).bracketingNumber r f (c ^ (1 / r.toReal) * ε) ≤ P.bracketingNumber r f ε :=
  bracketingNumber_le_of_cover fun _ lo up hvalid hcov ↦
    ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1, by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [eLpNorm_smul_measure_of_ne_zero hc, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]
        exact mul_le_mul_right (hvalid j).2.2 _⟩, hcov⟩

/-- Under a probability measure, the bracketing number is monotone in the `Lʳ` exponent. -/
theorem bracketingNumber_mono_exponent [IsProbabilityMeasure P] {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    P.bracketingNumber r₁ f ε ≤ P.bracketingNumber r₂ f ε :=
  bracketingNumber_le_of_cover fun _ lo up hvalid hcov ↦
    ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1,
      (eLpNorm_le_eLpNorm_of_exponent_le hr).trans (hvalid j).2.2⟩, hcov⟩

/-- The bracketing entropy integral vanishes for `δ ≤ 0`. -/
@[simp]
theorem bracketingEntropyIntegral_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    P.bracketingEntropyIntegral f δ = 0 := by
  rw [bracketingEntropyIntegral_def, Ioc_eq_empty_of_le hδ, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The bracketing entropy integral is monotone in the upper limit `δ`. -/
theorem bracketingEntropyIntegral_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    P.bracketingEntropyIntegral f δ₁ ≤ P.bracketingEntropyIntegral f δ₂ := by
  rw [bracketingEntropyIntegral_def, bracketingEntropyIntegral_def]
  exact lintegral_mono_set (Ioc_subset_Ioc_right hδ)

/-- Reindexing or passing to a subfamily does not increase the bracketing entropy integral. -/
theorem bracketingEntropyIntegral_comp_le {T' : Type*} (g : T' → T) (δ : ℝ) :
    P.bracketingEntropyIntegral (f ∘ g) δ ≤ P.bracketingEntropyIntegral f δ :=
  lintegral_mono fun _ ↦ ENat.sqrtLog_mono (bracketingNumber_comp_le g)

/-- The bracketing entropy integral is monotone in the measure. -/
theorem bracketingEntropyIntegral_mono_measure {Q : Measure X} (hPQ : P ≤ Q) (δ : ℝ) :
    P.bracketingEntropyIntegral f δ ≤ Q.bracketingEntropyIntegral f δ :=
  lintegral_mono fun _ ↦ ENat.sqrtLog_mono (bracketingNumber_mono_measure hPQ)

/-- A subsingleton class of measurable functions has bracketing entropy integral `0`. -/
@[simp]
theorem bracketingEntropyIntegral_of_subsingleton [Subsingleton T] (hf : ∀ t, Measurable (f t))
    (δ : ℝ) : P.bracketingEntropyIntegral f δ = 0 := by
  rw [bracketingEntropyIntegral_def]
  have hzero : (fun ε : ℝ ↦ (P.bracketingNumber 2 f (ENNReal.ofReal ε)).sqrtLog) = fun _ ↦ 0 :=
    funext fun _ ↦ ENat.sqrtLog_eq_zero_iff.2 (bracketingNumber_le_one_of_subsingleton hf)
  rw [hzero, lintegral_zero]

/-- An empty class has bracketing entropy integral `0`. -/
theorem bracketingEntropyIntegral_of_isEmpty [IsEmpty T] (P : Measure X) (f : T → X → ℝ)
    (δ : ℝ) : P.bracketingEntropyIntegral f δ = 0 :=
  bracketingEntropyIntegral_of_subsingleton (fun t ↦ isEmptyElim t) δ

/-- Scaling the measure by a positive finite constant `c` satisfies
`J_[](δ, f, L²(c • P)) ≤ √c · J_[](δ / √c, f, L²(P))`. -/
theorem bracketingEntropyIntegral_smul_measure_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (δ : ℝ) :
    (c • P).bracketingEntropyIntegral f δ ≤
      ENNReal.ofReal (Real.sqrt c.toReal) *
        P.bracketingEntropyIntegral f (δ / Real.sqrt c.toReal) := by
  set s : ℝ := Real.sqrt c.toReal
  have hspos : 0 < s := Real.sqrt_pos.2 (ENNReal.toReal_pos hc0 hctop)
  have hs_enn : c ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal s := by
    rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal hctop,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ← Real.sqrt_eq_rpow]
  have hscale (ε : ℝ) :
      (c • P).bracketingNumber 2 f (ENNReal.ofReal ε) ≤
        P.bracketingNumber 2 f (ENNReal.ofReal (ε / s)) := by
    have hmul : c ^ (1 / (2 : ℝ≥0∞).toReal) * ENNReal.ofReal (ε / s) = ENNReal.ofReal ε := by
      rw [hs_enn, ← ENNReal.ofReal_mul hspos.le, mul_div_cancel₀ _ hspos.ne']
    rw [← hmul]
    exact P.bracketingNumber_smul_measure_le c
  rw [bracketingEntropyIntegral_def, bracketingEntropyIntegral_def]
  let g : ℝ → ℝ≥0∞ := fun u ↦ (P.bracketingNumber 2 f (ENNReal.ofReal u)).sqrtLog
  calc ∫⁻ ε in Ioc 0 δ, _
      ≤ ∫⁻ ε in Ioc 0 δ, g (s⁻¹ * ε) :=
        setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun ε _ ↦ by
          simpa only [g, inv_mul_eq_div] using ENat.sqrtLog_mono (hscale ε))
    _ = ENNReal.ofReal s * ∫⁻ u in Ioc 0 (δ / s), g u := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        have heq : (Ioc 0 δ).indicator (fun ε ↦ g (s⁻¹ * ε)) =
            fun ε ↦ (Ioc 0 (δ / s)).indicator g (s⁻¹ * ε) := by
          ext ε
          simp only [Set.indicator_apply, Set.mem_Ioc, inv_mul_eq_div,
            div_pos_iff_of_pos_right hspos, div_le_div_iff_of_pos_right hspos]
        rw [heq]
        have hmap := lintegral_map_equiv (μ := volume) ((Ioc 0 (δ / s)).indicator g)
          (MeasurableEquiv.mulLeft₀ s⁻¹ (inv_ne_zero hspos.ne'))
        rw [MeasurableEquiv.coe_mulLeft₀, Real.map_volume_mul_left (inv_ne_zero hspos.ne'),
          lintegral_smul_measure, smul_eq_mul, inv_inv, abs_of_pos hspos] at hmap
        exact hmap.symm

/-- If the `L²(P)` bracketing entropy integral over `(0, δ]` (`δ > 0`) is finite, then the
`L²(P)` bracketing number is finite at every positive scale `ε`. -/
theorem bracketingNumber_lt_top_of_bracketingEntropyIntegral_lt_top {δ : ℝ} (hδ : 0 < δ)
    (hJ : P.bracketingEntropyIntegral f δ < ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    P.bracketingNumber 2 f ε < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  obtain ⟨η, hηpos, hηδ, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ ENNReal.ofReal η ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨δ, hδ, le_rfl, le_top⟩
    · refine ⟨min δ ε.toReal, lt_min hδ (ENNReal.toReal_pos hε.ne' hεtop), min_le_left _ _, ?_⟩
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal hεtop)
  have hconst : ∀ u ∈ Ioc 0 η, (P.bracketingNumber 2 f (ENNReal.ofReal u)).sqrtLog = ⊤ := by
    intro u hu
    rw [ENat.sqrtLog_eq_top_iff, ← top_le_iff, ← htop]
    exact bracketingNumber_anti ((ENNReal.ofReal_le_ofReal hu.2).trans hηε)
  have hge : ⊤ ≤ P.bracketingEntropyIntegral f δ := by
    calc ⊤ = ⊤ * ENNReal.ofReal (η - 0) := by
            rw [sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.2 hηpos).ne']
      _ = ∫⁻ _ in Ioc 0 η, (⊤ : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioc]
      _ = ∫⁻ u in Ioc 0 η, (P.bracketingNumber 2 f (ENNReal.ofReal u)).sqrtLog :=
            setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (hconst u hu).symm
      _ ≤ P.bracketingEntropyIntegral f δ :=
            lintegral_mono_set (Ioc_subset_Ioc_right hηδ)
  exact hJ.not_ge hge

/-- If the `L²(P)` bracketing entropy integral over `(0, δ]` (`δ > 0`) is finite, then the
bracketing entropy integral over `(0, η]` converges to `0` as `η → 0`. -/
theorem tendsto_bracketingEntropyIntegral_zero {δ : ℝ} (hδ : 0 < δ)
    (hJ : P.bracketingEntropyIntegral f δ < ⊤) :
    Tendsto (P.bracketingEntropyIntegral f) (𝓝 0) (𝓝 0) := by
  let g : ℝ → ℝ≥0∞ := fun u ↦ (P.bracketingNumber 2 f (ENNReal.ofReal u)).sqrtLog
  have hg_anti : Antitone g := fun _ _ h ↦
    ENat.sqrtLog_mono (bracketingNumber_anti (ENNReal.ofReal_le_ofReal h))
  have hg_meas : Measurable g := hg_anti.measurable
  have hseq :
      Tendsto (fun n : ℕ ↦ P.bracketingEntropyIntegral f (δ / (n + 1 : ℝ))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ ∫⁻ u, (Ioc 0 (δ / (n + 1 : ℝ))).indicator g u)
        atTop (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞))) := by
      refine tendsto_lintegral_of_dominated_convergence ((Ioc 0 δ).indicator g)
        (fun _ ↦ hg_meas.indicator measurableSet_Ioc)
        (fun n ↦ .of_forall fun u ↦ Set.indicator_le_indicator_of_subset
          (Ioc_subset_Ioc_right (div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])))
          (fun _ ↦ bot_le) u)
        (by
          rw [lintegral_indicator measurableSet_Ioc]
          simpa only [g, ← bracketingEntropyIntegral_def] using hJ.ne)
        (.of_forall fun u ↦ ?_)
      rcases le_or_gt u 0 with hu | hu
      · exact tendsto_const_nhds.congr fun n ↦
          (Set.indicator_of_notMem (s := Ioc 0 (δ / (n + 1 : ℝ)))
            (fun h ↦ hu.not_gt h.1) g).symm
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / u)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hlt : δ / (n + 1 : ℝ) < u := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : δ / u < (n + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
          rwa [div_lt_iff₀ hu, mul_comm] at h1
        exact (Set.indicator_of_notMem (s := Ioc 0 (δ / (n + 1 : ℝ)))
          (fun h ↦ hlt.not_ge h.2) g).symm
    simpa only [g, lintegral_indicator measurableSet_Ioc, lintegral_zero,
      ← bracketingEntropyIntegral_def] using hdom
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.1 hseq ε hε).exists
  filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < δ / (n + 1 : ℝ))] with η hη
  exact (bracketingEntropyIntegral_mono hη.le).trans hn

end Basic

section IndicatorIic

/-- Lower endpoint of the `j`-th quantile-grid bracket for `2 ≤ m`. -/
private def quantileBracketLo (P : Measure ℝ) (m : ℕ) (j : Fin m) : ℝ → ℝ :=
  if j.val = 0 then (∅ : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  else if j.val = m - 1 then
    (Iic (P.quantile (((m - 1 : ℕ) : ℝ) / m))).indicator fun _ ↦ (1 : ℝ)
  else if P.quantile ((j.val : ℝ) / m) < P.quantile (((j.val + 1 : ℕ) : ℝ) / m) then
    (Iic (P.quantile ((j.val : ℝ) / m))).indicator fun _ ↦ (1 : ℝ)
  else 0

/-- Upper endpoint of the `j`-th quantile-grid bracket for `2 ≤ m`. -/
private def quantileBracketUp (P : Measure ℝ) (m : ℕ) (j : Fin m) : ℝ → ℝ :=
  if j.val = 0 then (Iio (P.quantile ((1 : ℝ) / m))).indicator fun _ ↦ (1 : ℝ)
  else if j.val = m - 1 then (univ : Set ℝ).indicator fun _ ↦ (1 : ℝ)
  else if P.quantile ((j.val : ℝ) / m) < P.quantile (((j.val + 1 : ℕ) : ℝ) / m) then
    (Iio (P.quantile (((j.val + 1 : ℕ) : ℝ) / m))).indicator fun _ ↦ (1 : ℝ)
  else 0

/-- Each quantile-grid bracket is measurable and has `Lʳ(P)` width at most
`m⁻¹ ^ (1 / r.toReal)`. -/
private theorem quantileBracket_valid (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ≥0∞)
    {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    Measurable (quantileBracketLo P m j) ∧ Measurable (quantileBracketUp P m j) ∧
      eLpNorm (quantileBracketUp P m j - quantileBracketLo P m j) r P ≤
        (m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hinv : ENNReal.ofReal ((m : ℝ)⁻¹) = (m : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hmpos, ENNReal.ofReal_natCast]
  have hstep {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
      (hmeas : P.real (t \ s) ≤ (m : ℝ)⁻¹) :
      eLpNorm (t.indicator (fun _ ↦ (1 : ℝ)) - s.indicator (fun _ ↦ (1 : ℝ))) r P ≤
        (m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal) := by
    rw [eLpNorm_indicator_sub_indicator _ ht.nullMeasurableSet hs.nullMeasurableSet,
      symmDiff_of_ge hst]
    refine (eLpNorm_indicator_const_le (1 : ℝ) r (ht.diff hs).nullMeasurableSet).trans ?_
    rw [eNorm_one, one_mul, ← hinv, ← ofReal_measureReal]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmeas) (by positivity)
  dsimp only [quantileBracketLo, quantileBracketUp]
  split_ifs with h0 hlast hlt
  · refine ⟨measurable_const.indicator MeasurableSet.empty,
      measurable_const.indicator measurableSet_Iio,
      hstep MeasurableSet.empty measurableSet_Iio (empty_subset _) ?_⟩
    rw [Set.sdiff_empty]
    simpa [one_div] using P.measureReal_Iio_quantile_le (t := (1 : ℝ) / m) (by positivity)
  · refine ⟨measurable_const.indicator measurableSet_Iic,
      measurable_const.indicator MeasurableSet.univ,
      hstep measurableSet_Iic MeasurableSet.univ (subset_univ _) ?_⟩
    rw [Set.sdiff_eq, univ_inter, compl_Iic, P.measureReal_Ioi_eq_one_sub_cdf]
    have hlt1 : ((m - 1 : ℕ) : ℝ) / m < 1 := by
      rw [div_lt_one hmpos]; exact_mod_cast (show m - 1 < m by omega)
    have hsub : ((m - 1 : ℕ) : ℝ) / m = 1 - (m : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_div, div_self hmpos.ne', one_div]
    linarith [P.le_cdf_quantile hlt1]
  · refine ⟨measurable_const.indicator measurableSet_Iic,
      measurable_const.indicator measurableSet_Iio,
      hstep measurableSet_Iic measurableSet_Iio (Iic_subset_Iio.2 hlt) ?_⟩
    rw [measureReal_sdiff (μ := P) (Iic_subset_Iio.2 hlt) measurableSet_Iic (measure_ne_top P _),
      ← cdf_eq_real]
    have hlow : (j.val : ℝ) / m ≤ cdf P (P.quantile ((j.val : ℝ) / m)) :=
      P.le_cdf_quantile (by rw [div_lt_one hmpos]; exact_mod_cast j.isLt)
    have hhi : P.real (Iio (P.quantile (((j.val + 1 : ℕ) : ℝ) / m))) ≤
        ((j.val + 1 : ℕ) : ℝ) / m := P.measureReal_Iio_quantile_le (by positivity)
    have hadd : ((j.val + 1 : ℕ) : ℝ) / m = (j.val : ℝ) / m + (m : ℝ)⁻¹ := by
      push_cast; rw [add_div, one_div]
    linarith
  · exact ⟨measurable_const, measurable_const, by simp⟩

/-- The `m` quantile-grid brackets cover every half-line indicator `1_{(-∞, t]}`. -/
private theorem quantileBracket_covers (P : Measure ℝ) {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    ∃ j : Fin m,
      quantileBracketLo P m j ≤ (Iic t).indicator (fun _ ↦ (1 : ℝ)) ∧
      (Iic t).indicator (fun _ ↦ (1 : ℝ)) ≤ quantileBracketUp P m j := by
  let q : ℕ → ℝ := fun k ↦ P.quantile ((k : ℝ) / m)
  by_cases ht1 : t < q 1
  · refine ⟨⟨0, by omega⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp only [quantileBracketLo, ↓reduceIte, indicator_empty]
      exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · simp only [quantileBracketUp, ↓reduceIte]
      have ht1' : t < P.quantile ((1 : ℝ) / m) := by simpa [q] using ht1
      exact indicator_le_indicator_of_subset (Iic_subset_Iio.2 ht1') (fun _ ↦ zero_le_one) x
  · replace ht1 : q 1 ≤ t := not_lt.1 ht1
    by_cases htm : q (m - 1) ≤ t
    · have hne : m - 1 ≠ 0 := by omega
      refine ⟨⟨m - 1, by omega⟩, fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [quantileBracketLo, hne, ↓reduceIte]
        exact indicator_le_indicator_of_subset (Iic_subset_Iic.2 htm) (fun _ ↦ zero_le_one) x
      · simp only [quantileBracketUp, hne, ↓reduceIte]
        exact indicator_le_indicator_of_subset (subset_univ _) (fun _ ↦ zero_le_one) x
    · replace htm : t < q (m - 1) := not_le.1 htm
      have hlast : t < q ((Fin.last (m - 2)).val + 1) := by
        simpa [Fin.val_last, show m - 2 + 1 = m - 1 by omega] using htm
      obtain ⟨i, hqk, hlt_k1⟩ := Fin.exists_castSucc_le_and_lt_succ
        (fun i : Fin ((m - 2) + 1) ↦ q (i.val + 1)) ht1 hlast
      set k : ℕ := i.val + 1
      have hqlt : P.quantile ((k : ℝ) / m) < P.quantile (((k + 1 : ℕ) : ℝ) / m) :=
        hqk.trans_lt hlt_k1
      have hk0 : k ≠ 0 := by omega
      have hkne : k ≠ m - 1 := by omega
      refine ⟨⟨k, by omega⟩, fun x ↦ ?_, fun x ↦ ?_⟩
      · simp only [quantileBracketLo, hk0, hkne, hqlt, ↓reduceIte]
        exact indicator_le_indicator_of_subset (Iic_subset_Iic.2 hqk) (fun _ ↦ zero_le_one) x
      · simp only [quantileBracketUp, hk0, hkne, hqlt, ↓reduceIte]
        exact indicator_le_indicator_of_subset (Iic_subset_Iio.2 hlt_k1) (fun _ ↦ zero_le_one) x

/-- **Bracketing bound for half-line indicators (van der Vaart, Example 19.6).** For any
probability measure `P` on `ℝ`, any exponent `r` and any `m ≥ 1`, at most `m` measurable brackets
of `Lʳ(P)`-size at most `m⁻¹ ^ (1 / r.toReal)` cover the class of half-line indicators
`1_{(-∞, t]}`, `t ∈ ℝ`. -/
theorem bracketingNumber_indicator_Iic_le (P : Measure ℝ) [IsProbabilityMeasure P] (r : ℝ≥0∞)
    {m : ℕ} (hm : 1 ≤ m) :
    P.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
      ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal)) ≤ m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Nat.cast_one, inv_one, ENNReal.one_rpow, bracketingNumber_le_natCast_iff]
    refine ⟨fun _ ↦ (∅ : Set ℝ).indicator fun _ ↦ (1 : ℝ),
      fun _ ↦ (univ : Set ℝ).indicator fun _ ↦ (1 : ℝ), fun _ ↦ ?_, fun t ↦ ⟨0, ?_, ?_⟩⟩
    · refine ⟨measurable_const.indicator MeasurableSet.empty,
        measurable_const.indicator MeasurableSet.univ, ?_⟩
      rw [eLpNorm_indicator_sub_indicator _ MeasurableSet.univ.nullMeasurableSet
        MeasurableSet.empty.nullMeasurableSet, symmDiff_of_ge (empty_subset _), Set.sdiff_empty]
      exact (eLpNorm_indicator_const_le (1 : ℝ) r MeasurableSet.univ.nullMeasurableSet).trans
        (by simp)
    · intro x
      simpa using indicator_nonneg (fun _ _ ↦ zero_le_one) x
    · intro x
      exact indicator_le_indicator_of_subset (subset_univ _) (fun _ ↦ zero_le_one) x
  · exact bracketingNumber_le_natCast_iff.2
      ⟨quantileBracketLo P m, quantileBracketUp P m,
        quantileBracket_valid P r hm2, quantileBracket_covers P hm2⟩

/-- A bracket `[0, 1]` covers the half-line indicators with `Lʳ(P)` width `0` when `r = 0` or
`P = 0`. -/
private theorem bracketingNumber_indicator_Iic_le_one_of_zero {r : ℝ≥0∞} {P : Measure ℝ}
    (h : r = 0 ∨ P = 0) (ε : ℝ≥0∞) :
    P.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) ε ≤ 1 := by
  refine (bracketingNumber_le_natCast_iff (N := 1)).2
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨measurable_const, measurable_const, ?_⟩,
      fun t ↦ ⟨0, fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
        fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩⟩
  rcases h with rfl | rfl
  · rw [eLpNorm_exponent_zero]
    · exact zero_le
    · exact (measurable_const.sub measurable_const).aestronglyMeasurable
  · simp

/-- Explicit `Lʳ(P)` bracketing bound for half-line indicators under any finite measure `P` on `ℝ`,
finite exponent `r ≠ ∞`, and positive real scale `ε`:
`N_[](ε, 1_{(-∞, t]}, Lʳ(P)) ≤ max 1 ⌈P.real univ / ε ^ r.toReal⌉₊`. -/
theorem bracketingNumber_indicator_Iic_ofReal_le (P : Measure ℝ) [IsFiniteMeasure P]
    {r : ℝ≥0∞} (hr : r ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    P.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε) ≤
      max 1 ⌈P.real univ / ε ^ r.toReal⌉₊ := by
  let m : ℕ := max 1 ⌈P.real univ / ε ^ r.toReal⌉₊
  have hm1 : 1 ≤ m := le_max_left 1 _
  by_cases h0 : r = 0 ∨ P = 0
  · exact (bracketingNumber_indicator_Iic_le_one_of_zero h0 _).trans (Nat.cast_le.2 hm1)
  push Not at h0
  obtain ⟨hr0, hP⟩ := h0
  have hP0 : P univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 hP
  have hPtop : P univ ≠ ⊤ := measure_ne_top P univ
  let Q : Measure ℝ := (P univ)⁻¹ • P
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hP0 hPtop]⟩
  have hPQ : P = P univ • Q := by simp [Q, smul_smul, ENNReal.mul_inv_cancel hP0 hPtop]
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hdiv : P.real univ / m ≤ ε ^ r.toReal := by
    rw [div_le_iff₀ hmpos]
    have hceil : P.real univ / ε ^ r.toReal ≤ m :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hε _)] at hceil
    linarith
  have hreal : (P.real univ / m) ^ (1 / r.toReal) ≤ ε :=
    (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hrpos.ne', Real.rpow_one])
  have hmul : P univ ^ (1 / r.toReal) * ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal)) ≤ ENNReal.ofReal ε := by
    have h := ENNReal.ofReal_le_ofReal hreal
    rwa [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos hmpos, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ofReal_measureReal,
      ENNReal.ofReal_natCast] at h
  calc P.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)
      ≤ (P univ • Q).bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
          (P univ ^ (1 / r.toReal) * ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal))) :=
        hPQ ▸ bracketingNumber_anti hmul
    _ ≤ Q.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
          ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal)) :=
        Q.bracketingNumber_smul_measure_le (P univ)
    _ ≤ m := Q.bracketingNumber_indicator_Iic_le r hm1

/-- Explicit `L²(P)` bracketing bound for half-line indicators under a probability measure `P` on
`ℝ` at scale `ε > 0`: `N_[](ε, 1_{(-∞, t]}, L²(P)) ≤ ⌈(ε ^ 2)⁻¹⌉₊`. -/
theorem bracketingNumber_indicator_Iic_two_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) :
    P.bracketingNumber 2 (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
      (ENNReal.ofReal ε) ≤ ⌈(ε ^ 2)⁻¹⌉₊ := by
  have h := P.bracketingNumber_indicator_Iic_ofReal_le (r := 2) (by norm_num) hε
  have h1 : 1 ≤ ⌈(ε ^ 2)⁻¹⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  simpa [Measure.real, one_div, max_eq_right h1] using h

/-- Every finite measure on `ℝ` has finite `Lʳ` bracketing numbers for the half-line indicators
at every positive scale `ε` and every finite exponent `r`. -/
theorem bracketingNumber_indicator_Iic_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {r : ℝ≥0∞} (hr : r ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    P.bracketingNumber r (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) ε < ⊤ := by
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact (bracketingNumber_anti le_top).trans_lt
      ((P.bracketingNumber_indicator_Iic_ofReal_le hr zero_lt_one).trans_lt (ENat.natCast_lt_top _))
  · rw [← ENNReal.ofReal_toReal hεtop]
    exact (P.bracketingNumber_indicator_Iic_ofReal_le hr
      (ENNReal.toReal_pos hε.ne' hεtop)).trans_lt (ENat.natCast_lt_top _)

/-- Pointwise upper bound on the `L²(P)` bracketing entropy integrand of half-line indicators for
a probability measure `P` on `ℝ`: on `(0, 1]` it is bounded by `√(2 √2) ε^{-1/2}`, and on `(1, ∞)`
it vanishes. -/
private theorem bracketingEntropyIntegrand_indicator_Iic_le (P : Measure ℝ)
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    (P.bracketingNumber 2 (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
      (ENNReal.ofReal ε)).sqrtLog ≤
      (Iic (1 : ℝ)).indicator
        (fun ε ↦ ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))) ε := by
  have hle_ceil := P.bracketingNumber_indicator_Iic_two_le hε
  by_cases hε1 : ε ≤ 1
  · rw [Set.indicator_of_mem hε1]
    set N : ℕ∞ := P.bracketingNumber 2 (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
      (ENNReal.ofReal ε)
    have hfin : N ≠ ⊤ := (hle_ceil.trans_lt (ENat.natCast_lt_top _)).ne
    have hNle : (N.toNat : ℝ) ≤ 2 / ε ^ 2 := by
      have h1 : N.toNat ≤ ⌈(ε ^ 2)⁻¹⌉₊ := ENat.toNat_le_of_le_natCast hle_ceil
      have h2 : (⌈(ε ^ 2)⁻¹⌉₊ : ℝ) < (ε ^ 2)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (1 : ℝ) ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
      have h4 : (2 : ℝ) / ε ^ 2 = (ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ := by ring
      exact (Nat.cast_le.2 h1).trans (by linarith)
    rw [← ENat.natCast_toNat hfin, ENat.sqrtLog_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlog : Real.log (N.toNat : ℝ) ≤ 2 * Real.sqrt 2 * ε⁻¹ := by
      calc Real.log (N.toNat : ℝ)
          ≤ (N.toNat : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
            Real.log_natCast_le_rpow_div N.toNat (by positivity)
        _ = 2 * Real.sqrt (N.toNat : ℝ) := by rw [← Real.sqrt_eq_rpow]; ring
        _ ≤ 2 * Real.sqrt (2 / ε ^ 2) := by gcongr
        _ = 2 * (Real.sqrt 2 / ε) := by rw [Real.sqrt_div zero_le_two, Real.sqrt_sq hε.le]
        _ = 2 * Real.sqrt 2 * ε⁻¹ := by ring
    calc Real.sqrt (Real.log (N.toNat : ℝ))
        ≤ Real.sqrt (2 * Real.sqrt 2 * ε⁻¹) := Real.sqrt_le_sqrt hlog
      _ = Real.sqrt (2 * Real.sqrt 2) * Real.sqrt ε⁻¹ := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow ε⁻¹, Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  · rw [Set.indicator_of_notMem hε1]
    have hceil1 : ⌈(ε ^ 2)⁻¹⌉₊ ≤ 1 := Nat.ceil_le.2 (by
      rw [Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by nlinarith))
    exact (ENat.sqrtLog_eq_zero_iff.2 (hle_ceil.trans (Nat.cast_le.2 hceil1))).le

/-- Probability-measure case of `bracketingEntropyIntegral_indicator_Iic_lt_top`. -/
private theorem bracketingEntropyIntegral_indicator_Iic_lt_top_of_prob (P : Measure ℝ)
    [IsProbabilityMeasure P] (δ : ℝ) :
    P.bracketingEntropyIntegral (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) δ < ⊤ := by
  have hint : IntegrableOn (fun ε : ℝ ↦ Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))
      (Ioc 0 1) volume :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1).const_mul _
  rw [bracketingEntropyIntegral_def]
  calc ∫⁻ ε in Ioc 0 δ, _
      ≤ ∫⁻ ε in Ioc 0 (max δ 1),
          (Iic (1 : ℝ)).indicator
            (fun ε ↦ ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))) ε :=
        (lintegral_mono_set (Ioc_subset_Ioc_right (le_max_left δ 1))).trans
          (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun ε hε ↦
            bracketingEntropyIntegrand_indicator_Iic_le P hε.1))
    _ = ∫⁻ ε in Ioc 0 1,
          ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ))) := by
        rw [setLIntegral_indicator measurableSet_Iic, Iic_inter_Ioc_of_le (le_max_right δ 1)]
    _ < ⊤ := hint.lintegral_lt_top

/-- **Finite bracketing entropy of half-line indicators (van der Vaart, Example 19.6).** For any
finite measure `P` on `ℝ` and any `δ : ℝ`, the `L²(P)` bracketing entropy integral of the
half-line indicators `1_{(-∞, t]}` over `(0, δ]` is finite. -/
theorem bracketingEntropyIntegral_indicator_Iic_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    (δ : ℝ) :
    P.bracketingEntropyIntegral (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) δ < ⊤ := by
  by_cases hP : P = 0
  · subst hP
    rw [bracketingEntropyIntegral_def]
    have hzero : (fun ε : ℝ ↦
        ((0 : Measure ℝ).bracketingNumber 2
          (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)).sqrtLog) =
        fun _ ↦ 0 :=
      funext fun ε ↦ ENat.sqrtLog_eq_zero_iff.2
        (bracketingNumber_indicator_Iic_le_one_of_zero (Or.inr rfl) _)
    rw [hzero, lintegral_zero]
    exact ENNReal.zero_lt_top
  have hP0 : P univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 hP
  have hPtop : P univ ≠ ⊤ := measure_ne_top P univ
  let Q : Measure ℝ := (P univ)⁻¹ • P
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hP0 hPtop]⟩
  have hPQ : P = P univ • Q := by simp [Q, smul_smul, ENNReal.mul_inv_cancel hP0 hPtop]
  rw [hPQ]
  exact (bracketingEntropyIntegral_smul_measure_le hP0 hPtop δ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (bracketingEntropyIntegral_indicator_Iic_lt_top_of_prob Q _))

end IndicatorIic

end MeasureTheory.Measure

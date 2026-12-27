/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Bracketing numbers and bracketing entropy

Let `P` be a measure on `X` and `f : T → X → ℝ` a class of real-valued functions indexed by `T`.
An `ε`-bracket in `Lʳ(P)` is a pair `[l, u]` of measurable functions `X → ℝ` with
`eLpNorm (u - l) r P ≤ ε`; a function `g` belongs to `[l, u]` when `l ≤ g ≤ u` pointwise. The
bracketing number `TauCeti.bracketingNumber r P f ε` is the least number of `ε`-brackets in
`Lʳ(P)` covering every `f t`, taking values in `ℕ∞`. The bracketing entropy integral
`TauCeti.bracketingEntropyIntegral P f δ` integrates `√(log N_[](ε, f, L²(P)))` over `(0, δ]`
against Lebesgue measure, taking the value `∞` wherever the bracketing number is infinite.

When `P` is a probability measure and every `f t` is `P`-integrable, finite `L¹(P)` bracketing
numbers at every positive scale imply that the class is `P`-Glivenko–Cantelli
(`TauCeti.isGlivenkoCantelli_of_bracketingNumber_lt_top`), and a finite `L²(P)` bracketing
entropy integral governs the Donsker property. As a concrete instance, for every `m ≥ 1`,
`0 < r < ∞`, and real probability measure `P` (including measures with atoms), the half-line
indicators `1_{(-∞, t]}` on `ℝ` admit `m` brackets of `Lʳ(P)`-size at most `m^{-1/r}`, obtained
by placing grid points at the quantiles `P.quantile (k / m)`; hence for every finite measure `P`
on `ℝ`, their `Lʳ(P)` bracketing numbers are finite for every `r ≠ ∞` and `ε > 0`, and their
`L²(P)` bracketing entropy integral is finite.

## Main definitions

* `TauCeti.bracketingNumber r P f ε`: the `Lʳ(P)` bracketing number of `f` at scale `ε`.
* `TauCeti.bracketingEntropyIntegral P f δ`: the `L²(P)` bracketing entropy integral of `f` on
  `(0, δ]`.

## Main results

* `TauCeti.bracketingNumber_le_natCast_iff`, `TauCeti.bracketingNumber_lt_top_iff`:
  characterizations of finite bracketing numbers by explicit finite families of brackets.
* `TauCeti.bracketingNumber_eq_zero_iff`, `TauCeti.bracketingNumber_of_isEmpty`,
  `TauCeti.bracketingNumber_le_one_of_subsingleton`,
  `TauCeti.bracketingNumber_eq_one_of_subsingleton`: values on empty and singleton classes.
* `TauCeti.bracketingNumber_anti`, `TauCeti.bracketingNumber_comp_le`,
  `TauCeti.bracketingNumber_mono_measure`, `TauCeti.bracketingNumber_smul_measure_le`,
  `TauCeti.bracketingNumber_mono_exponent`: monotonicity and scaling in the scale, index class,
  measure and exponent.
* `TauCeti.bracketingEntropyIntegral_of_nonpos`, `TauCeti.bracketingEntropyIntegral_mono`,
  `TauCeti.bracketingEntropyIntegral_comp_le`, `TauCeti.bracketingEntropyIntegral_mono_measure`,
  `TauCeti.bracketingEntropyIntegral_of_isEmpty`,
  `TauCeti.bracketingEntropyIntegral_of_subsingleton`,
  `TauCeti.bracketingEntropyIntegral_smul_measure_le`: basic properties of the bracketing
  entropy integral.
* `TauCeti.bracketingNumber_indicator_Iic_le`, `TauCeti.bracketingNumber_indicator_Iic_two_le`,
  `TauCeti.bracketingNumber_indicator_Iic_lt_top`,
  `TauCeti.bracketingEntropyIntegral_indicator_Iic_lt_top`: bracketing bounds and finite
  bracketing entropy for the half-line indicators `1_{(-∞, t]}` on `ℝ`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §19.2,
  Example 19.6, pp. 270–271.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd ed.,
  Springer, 2023, §2.1.1, Definition 2.1.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {X T : Type*} [MeasurableSpace X]

/-- The `Lʳ(P)` bracketing number `N_[](ε, f, Lʳ(P))` of a class `f : T → X → ℝ`: the least
number of measurable brackets `[lo j, up j]` with `eLpNorm (up j - lo j) r P ≤ ε` that cover
every `f t`. -/
def bracketingNumber (r : ℝ≥0∞) (P : Measure X) (f : T → X → ℝ) (ε : ℝ≥0∞) : ℕ∞ :=
  ⨅ (N : ℕ) (lo : Fin N → X → ℝ) (up : Fin N → X → ℝ)
    (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
    (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (N : ℕ∞)

/-- Unfolding lemma for `TauCeti.bracketingNumber`. -/
theorem bracketingNumber_def (r : ℝ≥0∞) (P : Measure X) (f : T → X → ℝ) (ε : ℝ≥0∞) :
    bracketingNumber r P f ε =
      ⨅ (N : ℕ) (lo : Fin N → X → ℝ) (up : Fin N → X → ℝ)
        (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (N : ℕ∞) :=
  (rfl)

/-- The `L²(P)` bracketing entropy integral `J_[](δ, f, L²(P)) = ∫₀^δ √(log N_[](ε, f, L²(P))) dε`,
with integrand `∞` where the bracketing number is infinite. -/
def bracketingEntropyIntegral (P : Measure X) (f : T → X → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc 0 δ,
    (if bracketingNumber 2 P f (ENNReal.ofReal ε) = ⊤ then ⊤ else
      ENNReal.ofReal (Real.sqrt (Real.log (bracketingNumber 2 P f (ENNReal.ofReal ε)).toNat)))

/-- Unfolding lemma for `TauCeti.bracketingEntropyIntegral`. -/
theorem bracketingEntropyIntegral_def (P : Measure X) (f : T → X → ℝ) (δ : ℝ) :
    bracketingEntropyIntegral P f δ =
      ∫⁻ ε in Ioc 0 δ,
        (if bracketingNumber 2 P f (ENNReal.ofReal ε) = ⊤ then ⊤ else
          ENNReal.ofReal
            (Real.sqrt (Real.log (bracketingNumber 2 P f (ENNReal.ofReal ε)).toNat))) :=
  (rfl)

section Basic

variable {r : ℝ≥0∞} {P : Measure X} {f : T → X → ℝ} {ε : ℝ≥0∞}

/-- The bracketing number is at most `N` if and only if `N` measurable brackets of `Lʳ(P)`-size
at most `ε` cover every member of the class. -/
theorem bracketingNumber_le_natCast_iff {N : ℕ} :
    bracketingNumber r P f ε ≤ N ↔
      ∃ (lo up : Fin N → X → ℝ),
        (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε) ∧
        ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j := by
  constructor
  · intro h
    rw [bracketingNumber_def] at h
    obtain ⟨M, hM⟩ := ENat.exists_eq_iInf (fun M : ℕ ↦
      ⨅ (lo : Fin M → X → ℝ) (up : Fin M → X → ℝ)
        (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (M : ℕ∞))
    rw [← hM] at h
    have hlt : (⨅ (lo : Fin M → X → ℝ) (up : Fin M → X → ℝ)
        (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (M : ℕ∞)) < ⊤ :=
      h.trans_lt (ENat.natCast_lt_top N)
    obtain ⟨lo, hlo⟩ := ENat.exists_eq_iInf (fun lo : Fin M → X → ℝ ↦
      ⨅ (up : Fin M → X → ℝ)
        (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (M : ℕ∞))
    rw [← hlo] at h hlt
    obtain ⟨up, hup⟩ := ENat.exists_eq_iInf (fun up : Fin M → X → ℝ ↦
      ⨅ (_ : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε)
        (_ : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j), (M : ℕ∞))
    rw [← hup] at h hlt
    have hvalid : ∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε := by
      by_contra hc; simp [hc] at hlt
    have hcov : ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j := by
      by_contra hc; simp [hvalid, hc] at hlt
    rw [iInf_pos hvalid, iInf_pos hcov] at h
    have hMN : M ≤ N := Nat.cast_le.1 h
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
    bracketingNumber r P f ε < ⊤ ↔
      ∃ (N : ℕ) (lo up : Fin N → X → ℝ),
        (∀ j, Measurable (lo j) ∧ Measurable (up j) ∧ eLpNorm (up j - lo j) r P ≤ ε) ∧
        ∀ t, ∃ j, lo j ≤ f t ∧ f t ≤ up j := by
  constructor
  · intro h
    lift bracketingNumber r P f ε to ℕ using h.ne with N hN
    exact ⟨N, bracketingNumber_le_natCast_iff.1 hN.symm.le⟩
  · rintro ⟨N, h⟩
    exact (bracketingNumber_le_natCast_iff.2 h).trans_lt (ENat.natCast_lt_top N)

/-- The bracketing number vanishes if and only if the index type is empty. -/
theorem bracketingNumber_eq_zero_iff : bracketingNumber r P f ε = 0 ↔ IsEmpty T := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, bracketingNumber_le_natCast_iff]
  constructor
  · rintro ⟨_, _, _, hcov⟩
    exact ⟨fun t ↦ Fin.elim0 (hcov t).choose⟩
  · intro _
    exact ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun t ↦ isEmptyElim t⟩

/-- An empty class has bracketing number `0`. -/
@[simp]
theorem bracketingNumber_of_isEmpty [IsEmpty T] : bracketingNumber r P f ε = 0 :=
  bracketingNumber_eq_zero_iff.2 ‹_›

/-- A subsingleton class of measurable functions has bracketing number at most `1`. -/
theorem bracketingNumber_le_one_of_subsingleton [Subsingleton T] (hf : ∀ t, Measurable (f t)) :
    bracketingNumber r P f ε ≤ 1 := by
  rcases isEmpty_or_nonempty T with h | hne
  · simp
  · obtain ⟨t₀⟩ := hne
    refine (bracketingNumber_le_natCast_iff (N := 1)).2
      ⟨fun _ ↦ f t₀, fun _ ↦ f t₀, fun _ ↦ ⟨hf t₀, hf t₀, by simp⟩,
        fun t ↦ ⟨0, Subsingleton.elim t t₀ ▸ le_rfl, Subsingleton.elim t t₀ ▸ le_rfl⟩⟩

/-- A singleton class of a measurable function has bracketing number `1`. -/
theorem bracketingNumber_eq_one_of_subsingleton [Nonempty T] [Subsingleton T]
    (hf : ∀ t, Measurable (f t)) : bracketingNumber r P f ε = 1 :=
  le_antisymm (bracketingNumber_le_one_of_subsingleton hf)
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2
      (mt bracketingNumber_eq_zero_iff.1 (not_isEmpty_of_nonempty T))))

/-- The bracketing number is antitone in the bracket size `ε`. -/
theorem bracketingNumber_anti {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    bracketingNumber r P f ε₂ ≤ bracketingNumber r P f ε₁ := by
  rcases eq_or_ne (bracketingNumber r P f ε₁) ⊤ with htop | hfin
  · simp [htop]
  · lift bracketingNumber r P f ε₁ to ℕ using hfin with N hN
    obtain ⟨lo, up, hvalid, hcov⟩ := bracketingNumber_le_natCast_iff.1 hN.symm.le
    exact bracketingNumber_le_natCast_iff.2
      ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1, (hvalid j).2.2.trans hε⟩, hcov⟩

/-- Reindexing or passing to a subfamily does not increase the bracketing number. -/
theorem bracketingNumber_comp_le {T' : Type*} (g : T' → T) :
    bracketingNumber r P (f ∘ g) ε ≤ bracketingNumber r P f ε := by
  rcases eq_or_ne (bracketingNumber r P f ε) ⊤ with htop | hfin
  · simp [htop]
  · lift bracketingNumber r P f ε to ℕ using hfin with N hN
    obtain ⟨lo, up, hvalid, hcov⟩ := bracketingNumber_le_natCast_iff.1 hN.symm.le
    exact bracketingNumber_le_natCast_iff.2 ⟨lo, up, hvalid, fun t' ↦ hcov (g t')⟩

/-- The bracketing number is monotone in the measure. -/
theorem bracketingNumber_mono_measure {Q : Measure X} (hPQ : P ≤ Q) :
    bracketingNumber r P f ε ≤ bracketingNumber r Q f ε := by
  rcases eq_or_ne (bracketingNumber r Q f ε) ⊤ with htop | hfin
  · simp [htop]
  · lift bracketingNumber r Q f ε to ℕ using hfin with N hN
    obtain ⟨lo, up, hvalid, hcov⟩ := bracketingNumber_le_natCast_iff.1 hN.symm.le
    exact bracketingNumber_le_natCast_iff.2
      ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1,
        (eLpNorm_mono_measure _ hPQ).trans (hvalid j).2.2⟩, hcov⟩

/-- Scaling a measure by a constant `c` rescales the `Lʳ` bracket scale by `c ^ (1 / r.toReal)`. -/
theorem bracketingNumber_smul_measure_le (c : ℝ≥0∞) :
    bracketingNumber r (c • P) f (c ^ (1 / r.toReal) * ε) ≤ bracketingNumber r P f ε := by
  rcases eq_or_ne (bracketingNumber r P f ε) ⊤ with htop | hfin
  · simp [htop]
  · lift bracketingNumber r P f ε to ℕ using hfin with N hN
    obtain ⟨lo, up, hvalid, hcov⟩ := bracketingNumber_le_natCast_iff.1 hN.symm.le
    refine bracketingNumber_le_natCast_iff.2 ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1, ?_⟩,
      hcov⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [eLpNorm_smul_measure_of_ne_zero hc, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]
      exact mul_le_mul_right (hvalid j).2.2 _

/-- Under a probability measure, the bracketing number is monotone in the `Lʳ` exponent. -/
theorem bracketingNumber_mono_exponent [IsProbabilityMeasure P] {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    bracketingNumber r₁ P f ε ≤ bracketingNumber r₂ P f ε := by
  rcases eq_or_ne (bracketingNumber r₂ P f ε) ⊤ with htop | hfin
  · simp [htop]
  · lift bracketingNumber r₂ P f ε to ℕ using hfin with N hN
    obtain ⟨lo, up, hvalid, hcov⟩ := bracketingNumber_le_natCast_iff.1 hN.symm.le
    exact bracketingNumber_le_natCast_iff.2 ⟨lo, up, fun j ↦ ⟨(hvalid j).1, (hvalid j).2.1,
      (eLpNorm_le_eLpNorm_of_exponent_le hr).trans (hvalid j).2.2⟩, hcov⟩

/-- The bracketing entropy integral vanishes for `δ ≤ 0`. -/
@[simp]
theorem bracketingEntropyIntegral_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    bracketingEntropyIntegral P f δ = 0 := by
  rw [bracketingEntropyIntegral_def, Ioc_eq_empty_of_le hδ, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The bracketing entropy integral is monotone in the upper limit `δ`. -/
theorem bracketingEntropyIntegral_mono {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    bracketingEntropyIntegral P f δ₁ ≤ bracketingEntropyIntegral P f δ₂ := by
  rw [bracketingEntropyIntegral_def, bracketingEntropyIntegral_def]
  exact lintegral_mono_set (Ioc_subset_Ioc_right hδ)

/-- The bracketing entropy integrand `√(log N)` as a function of `N : ℕ∞` is monotone. -/
private theorem entropyTerm_mono {a b : ℕ∞} (hab : a ≤ b) :
    (if a = ⊤ then (⊤ : ℝ≥0∞) else ENNReal.ofReal (Real.sqrt (Real.log a.toNat))) ≤
      (if b = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt (Real.log b.toNat))) := by
  by_cases hb : b = ⊤
  · simp [hb]
  · have ha : a ≠ ⊤ := (hab.trans_lt (lt_top_iff_ne_top.2 hb)).ne
    simp only [ha, hb, ↓reduceIte]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have hnat : a.toNat ≤ b.toNat := ENat.toNat_le_toNat hab hb
    rcases Nat.eq_zero_or_pos a.toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      rcases Nat.eq_zero_or_pos b.toNat with hb0 | hbpos
      · simp [hb0]
      · exact Real.log_nonneg (Nat.one_le_cast.2 hbpos)
    · exact Real.log_le_log (Nat.cast_pos.2 hpos) (Nat.cast_le.2 hnat)

/-- Reindexing or passing to a subfamily does not increase the bracketing entropy integral. -/
theorem bracketingEntropyIntegral_comp_le {T' : Type*} (g : T' → T) (δ : ℝ) :
    bracketingEntropyIntegral P (f ∘ g) δ ≤ bracketingEntropyIntegral P f δ :=
  lintegral_mono fun _ ↦ entropyTerm_mono (bracketingNumber_comp_le g)

/-- The bracketing entropy integral is monotone in the measure. -/
theorem bracketingEntropyIntegral_mono_measure {Q : Measure X} (hPQ : P ≤ Q) (δ : ℝ) :
    bracketingEntropyIntegral P f δ ≤ bracketingEntropyIntegral Q f δ :=
  lintegral_mono fun _ ↦ entropyTerm_mono (bracketingNumber_mono_measure hPQ)

/-- If a class has bracketing number at most `1` at scale `ε`, the entropy integrand vanishes at
`ε`. -/
private theorem bracketingEntropyIntegrand_eq_zero_of_le_one {P : Measure X} {f : T → X → ℝ}
    {ε : ℝ} (h : bracketingNumber 2 P f (ENNReal.ofReal ε) ≤ 1) :
    (if bracketingNumber 2 P f (ENNReal.ofReal ε) = ⊤ then (⊤ : ℝ≥0∞) else
      ENNReal.ofReal (Real.sqrt (Real.log
        (bracketingNumber 2 P f (ENNReal.ofReal ε)).toNat))) = 0 := by
  have hne : bracketingNumber 2 P f (ENNReal.ofReal ε) ≠ ⊤ :=
    (h.trans_lt (ENat.natCast_lt_top 1)).ne
  have hnat : (bracketingNumber 2 P f (ENNReal.ofReal ε)).toNat ≤ 1 :=
    ENat.toNat_le_of_le_natCast h
  simp only [hne, ↓reduceIte]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hnat with h0 | h1
  · simp [h0]
  · simp [h1]

/-- A subsingleton class of measurable functions has bracketing entropy integral `0`. -/
theorem bracketingEntropyIntegral_of_subsingleton [Subsingleton T] (hf : ∀ t, Measurable (f t))
    (δ : ℝ) : bracketingEntropyIntegral P f δ = 0 := by
  rw [bracketingEntropyIntegral_def]
  have hzero : (fun ε : ℝ ↦
      if bracketingNumber 2 P f (ENNReal.ofReal ε) = ⊤ then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal (Real.sqrt (Real.log
          (bracketingNumber 2 P f (ENNReal.ofReal ε)).toNat))) = fun _ ↦ 0 :=
    funext fun _ ↦ bracketingEntropyIntegrand_eq_zero_of_le_one
      (bracketingNumber_le_one_of_subsingleton hf)
  rw [hzero, lintegral_zero]

/-- An empty class has bracketing entropy integral `0`. -/
@[simp]
theorem bracketingEntropyIntegral_of_isEmpty [IsEmpty T] (δ : ℝ) :
    bracketingEntropyIntegral P f δ = 0 :=
  bracketingEntropyIntegral_of_subsingleton (fun t ↦ isEmptyElim t) δ

/-- Scaling the measure by a positive finite constant rescales the `L²` bracketing entropy
integral by its square root. -/
theorem bracketingEntropyIntegral_smul_measure_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (δ : ℝ) :
    bracketingEntropyIntegral (c • P) f δ ≤
      ENNReal.ofReal (Real.sqrt c.toReal) *
        bracketingEntropyIntegral P f (δ / Real.sqrt c.toReal) := by
  set s : ℝ := Real.sqrt c.toReal
  have hspos : 0 < s := Real.sqrt_pos.2 (ENNReal.toReal_pos hc0 hctop)
  have hs_enn : c ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal s := by
    rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_toReal hctop,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ← Real.sqrt_eq_rpow]
  have hscale (ε : ℝ) :
      bracketingNumber 2 (c • P) f (ENNReal.ofReal ε) ≤
        bracketingNumber 2 P f (ENNReal.ofReal (ε / s)) := by
    have hmul : c ^ (1 / (2 : ℝ≥0∞).toReal) * ENNReal.ofReal (ε / s) = ENNReal.ofReal ε := by
      rw [hs_enn, ← ENNReal.ofReal_mul hspos.le, mul_div_cancel₀ _ hspos.ne']
    rw [← hmul]
    exact bracketingNumber_smul_measure_le c
  rw [bracketingEntropyIntegral_def, bracketingEntropyIntegral_def]
  let g : ℝ → ℝ≥0∞ := fun u ↦
    if bracketingNumber 2 P f (ENNReal.ofReal u) = ⊤ then ⊤ else
      ENNReal.ofReal (Real.sqrt (Real.log (bracketingNumber 2 P f (ENNReal.ofReal u)).toNat))
  calc ∫⁻ ε in Ioc 0 δ, _
      ≤ ∫⁻ ε in Ioc 0 δ, g (s⁻¹ * ε) :=
        setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun ε _ ↦ by
          simpa only [g, inv_mul_eq_div] using entropyTerm_mono (hscale ε))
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
      let S : Finset ℕ := (Finset.Icc 1 (m - 1)).filter fun k ↦ q k ≤ t
      have h1S : 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ht1⟩
      let k : ℕ := S.max' ⟨1, h1S⟩
      have hkS : k ∈ S := Finset.max'_mem S ⟨1, h1S⟩
      have hk_mem : k ∈ Finset.Icc 1 (m - 1) := (Finset.mem_filter.1 hkS).1
      have hqk : q k ≤ t := (Finset.mem_filter.1 hkS).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk_mem).1
      have hkm : k ≤ m - 1 := (Finset.mem_Icc.1 hk_mem).2
      have hkne : k ≠ m - 1 := fun h ↦ (hqk.trans_lt htm).ne (congrArg q h)
      have hlt_k1 : t < q (k + 1) := by
        by_contra hle
        have hk1S : k + 1 ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, not_lt.1 hle⟩
        exact (Nat.lt_succ_self k).not_ge (Finset.le_max' S (k + 1) hk1S)
      have hqlt : P.quantile ((k : ℝ) / m) < P.quantile (((k + 1 : ℕ) : ℝ) / m) :=
        hqk.trans_lt hlt_k1
      have hk0 : k ≠ 0 := by omega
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
    bracketingNumber r P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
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

/-- Explicit `L²(P)` bracketing bound for half-line indicators under a probability measure `P` on
`ℝ` at scale `ε > 0`: `N_[](ε, 1_{(-∞, t]}, L²(P)) ≤ ⌈1 / ε²⌉`. -/
theorem bracketingNumber_indicator_Iic_two_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber 2 P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
      (ENNReal.ofReal ε) ≤ ⌈(ε ^ 2)⁻¹⌉₊ := by
  let m : ℕ := ⌈(ε ^ 2)⁻¹⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hscale : ((m : ℝ≥0∞)⁻¹) ^ (1 / (2 : ℝ≥0∞).toReal) ≤ ENNReal.ofReal ε := by
    have h1 : (m : ℝ)⁻¹ ≤ ε ^ 2 := inv_le_of_inv_le₀ (by positivity) (Nat.le_ceil _)
    have h2 : (m : ℝ)⁻¹ ^ (1 / 2 : ℝ) ≤ ε :=
      (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num)
    rw [ENNReal.toReal_ofNat, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (by omega)),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  exact (bracketingNumber_anti hscale).trans (bracketingNumber_indicator_Iic_le P 2 hm1)

/-- A bracket `[0, 1]` covers the half-line indicators with `Lʳ(P)` width `0` when `r = 0` or
`P = 0`. -/
private theorem bracketingNumber_indicator_Iic_le_one_of_zero {r : ℝ≥0∞} {P : Measure ℝ}
    (h : r = 0 ∨ P = 0) (ε : ℝ≥0∞) :
    bracketingNumber r P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) ε ≤ 1 := by
  refine (bracketingNumber_le_natCast_iff (N := 1)).2
    ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨measurable_const, measurable_const, ?_⟩,
      fun t ↦ ⟨0, fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x,
        fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩⟩
  rcases h with rfl | rfl
  · rw [eLpNorm_exponent_zero]
    · exact zero_le
    · exact (measurable_const.sub measurable_const).aestronglyMeasurable
  · simp

/-- Every finite measure on `ℝ` has finite `Lʳ` bracketing numbers for the half-line indicators
at every positive scale `ε` and every finite exponent `r`. -/
theorem bracketingNumber_indicator_Iic_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    {r : ℝ≥0∞} (hr : r ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    bracketingNumber r P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) ε < ⊤ := by
  by_cases h0 : r = 0 ∨ P = 0
  · exact (bracketingNumber_indicator_Iic_le_one_of_zero h0 ε).trans_lt (ENat.natCast_lt_top 1)
  push Not at h0
  obtain ⟨hr0, hP⟩ := h0
  have hP0 : P univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 hP
  have hPtop : P univ ≠ ⊤ := measure_ne_top P univ
  let Q : Measure ℝ := (P univ)⁻¹ • P
  have hQprob : IsProbabilityMeasure Q := ⟨by simp [Q, ENNReal.inv_mul_cancel hP0 hPtop]⟩
  have hPQ : P = P univ • Q := by simp [Q, smul_smul, ENNReal.mul_inv_cancel hP0 hPtop]
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  obtain ⟨m, hm1, hmul⟩ : ∃ m : ℕ, 1 ≤ m ∧
      P univ ^ (1 / r.toReal) * ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal)) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨1, le_rfl, le_top⟩
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      obtain ⟨m, hm⟩ := exists_nat_gt (P.real univ / ε.toReal ^ r.toReal)
      refine ⟨max 1 m, le_max_left 1 m, ?_⟩
      have hmpos : (0 : ℝ) < (max 1 m : ℕ) := Nat.cast_pos.2 (by omega)
      have hdiv : P.real univ / (max 1 m : ℕ) ≤ ε.toReal ^ r.toReal := by
        rw [div_le_iff₀ hmpos]
        have hgt : P.real univ / ε.toReal ^ r.toReal ≤ (max 1 m : ℕ) :=
          hm.le.trans (Nat.cast_le.2 (le_max_right 1 m))
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hεr _)] at hgt
        linarith
      have hreal : (P.real univ / (max 1 m : ℕ)) ^ (1 / r.toReal) ≤ ε.toReal :=
        (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans_eq
          (by rw [← Real.rpow_mul hεr.le, mul_one_div_cancel hrpos.ne', Real.rpow_one])
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ofReal_measureReal,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hmpos,
        ← ENNReal.ofReal_mul measureReal_nonneg, ← div_eq_mul_inv,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.ofReal_toReal hεtop]
      exact ENNReal.ofReal_le_ofReal hreal
  calc bracketingNumber r P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) ε
      ≤ bracketingNumber r (P univ • Q) (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
          (P univ ^ (1 / r.toReal) * ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal))) :=
        hPQ ▸ bracketingNumber_anti hmul
    _ ≤ bracketingNumber r Q (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
          ((m : ℝ≥0∞)⁻¹ ^ (1 / r.toReal)) :=
        bracketingNumber_smul_measure_le (P univ)
    _ ≤ m := bracketingNumber_indicator_Iic_le Q r hm1
    _ < ⊤ := ENat.natCast_lt_top m

/-- Pointwise upper bound on the `L²(P)` bracketing entropy integrand of half-line indicators for
a probability measure `P` on `ℝ`: on `(0, 1]` it is bounded by `√(2 √2) ε^{-1/2}`, and on `(1, ∞)`
it vanishes. -/
private theorem bracketingEntropyIntegrand_indicator_Iic_le (P : Measure ℝ)
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    (if bracketingNumber 2 P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
        (ENNReal.ofReal ε) = ⊤ then (⊤ : ℝ≥0∞) else
      ENNReal.ofReal (Real.sqrt (Real.log (bracketingNumber 2 P
        (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)).toNat))) ≤
      if ε ≤ 1 then
        ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))
      else 0 := by
  have hle_ceil := bracketingNumber_indicator_Iic_two_le P hε
  by_cases hε1 : ε ≤ 1
  · simp only [hε1, ↓reduceIte]
    have hfin : bracketingNumber 2 P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
        (ENNReal.ofReal ε) ≠ ⊤ :=
      (hle_ceil.trans_lt (ENat.natCast_lt_top _)).ne
    simp only [hfin, ↓reduceIte]
    have hNle : ((bracketingNumber 2 P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
        (ENNReal.ofReal ε)).toNat : ℝ) ≤ 2 / ε ^ 2 := by
      have h1 : (bracketingNumber 2 P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x)
          (ENNReal.ofReal ε)).toNat ≤ ⌈(ε ^ 2)⁻¹⌉₊ := ENat.toNat_le_of_le_natCast hle_ceil
      have h2 : (⌈(ε ^ 2)⁻¹⌉₊ : ℝ) < (ε ^ 2)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (1 : ℝ) ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
      have h4 : (2 : ℝ) / ε ^ 2 = (ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ := by ring
      exact (Nat.cast_le.2 h1).trans (by linarith)
    refine ENNReal.ofReal_le_ofReal ?_
    rcases Nat.eq_zero_or_pos (bracketingNumber 2 P
        (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)).toNat with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero]; positivity
    · have hlog : Real.log ((bracketingNumber 2 P
          (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)).toNat : ℝ) ≤
          2 * Real.sqrt 2 * ε⁻¹ := by
        calc Real.log _ ≤ Real.log (2 / ε ^ 2) := Real.log_le_log (Nat.cast_pos.2 hpos) hNle
          _ = 2 * Real.log (Real.sqrt 2 / ε) := by
              rw [show (2 : ℝ) / ε ^ 2 = (Real.sqrt 2 / ε) ^ 2 by
                rw [div_pow, Real.sq_sqrt zero_le_two], Real.log_pow, Nat.cast_ofNat]
          _ ≤ 2 * (Real.sqrt 2 / ε) := by
              gcongr; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          _ = 2 * Real.sqrt 2 * ε⁻¹ := by ring
      calc Real.sqrt (Real.log _) ≤ Real.sqrt (2 * Real.sqrt 2 * ε⁻¹) := Real.sqrt_le_sqrt hlog
        _ = Real.sqrt (2 * Real.sqrt 2) * Real.sqrt ε⁻¹ := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow ε⁻¹, Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  · simp only [hε1, ↓reduceIte]
    have hceil1 : ⌈(ε ^ 2)⁻¹⌉₊ ≤ 1 := Nat.ceil_le.2 (by
      rw [Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by nlinarith))
    exact (bracketingEntropyIntegrand_eq_zero_of_le_one
      (hle_ceil.trans (Nat.cast_le.2 hceil1))).le

/-- Probability-measure case of `bracketingEntropyIntegral_indicator_Iic_lt_top`. -/
private theorem bracketingEntropyIntegral_indicator_Iic_lt_top_of_prob (P : Measure ℝ)
    [IsProbabilityMeasure P] (δ : ℝ) :
    bracketingEntropyIntegral P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) δ < ⊤ := by
  have hint : IntegrableOn (fun ε : ℝ ↦ Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))
      (Ioc 0 1) volume :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ))).1).const_mul _
  rw [bracketingEntropyIntegral_def]
  calc ∫⁻ ε in Ioc 0 δ, _
      ≤ ∫⁻ ε in Ioc 0 (max δ 1),
          (if ε ≤ 1 then ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ)))
            else 0) :=
        (lintegral_mono_set (Ioc_subset_Ioc_right (le_max_left δ 1))).trans
          (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun ε hε ↦
            bracketingEntropyIntegrand_indicator_Iic_le P hε.1))
    _ = ∫⁻ ε in Ioc 0 1,
          ENNReal.ofReal (Real.sqrt (2 * Real.sqrt 2) * ε ^ (-(1 / 2 : ℝ))) := by
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
        congr 1 with ε
        by_cases h1 : ε ∈ Ioc 0 1
        · have h2 : ε ∈ Ioc 0 (max δ 1) := ⟨h1.1, h1.2.trans (le_max_right δ 1)⟩
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, h1.2, ↓reduceIte]
        · rw [Set.indicator_of_notMem h1]
          by_cases h2 : ε ∈ Ioc 0 (max δ 1)
          · rw [Set.indicator_of_mem h2, ite_eq_right_iff.2 fun hle ↦ (h1 ⟨h2.1, hle⟩).elim]
          · rw [Set.indicator_of_notMem h2]
    _ < ⊤ := hint.lintegral_lt_top

/-- **Finite bracketing entropy of half-line indicators (van der Vaart, Example 19.6).** For any
finite measure `P` on `ℝ` and any `δ : ℝ`, the `L²(P)` bracketing entropy integral of the
half-line indicators `1_{(-∞, t]}` over `(0, δ]` is finite. -/
theorem bracketingEntropyIntegral_indicator_Iic_lt_top (P : Measure ℝ) [IsFiniteMeasure P]
    (δ : ℝ) :
    bracketingEntropyIntegral P (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) δ < ⊤ := by
  by_cases hP : P = 0
  · subst hP
    rw [bracketingEntropyIntegral_def]
    have hzero : (fun ε : ℝ ↦
        if bracketingNumber 2 (0 : Measure ℝ)
          (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε) = ⊤ then ⊤ else
          ENNReal.ofReal (Real.sqrt (Real.log (bracketingNumber 2 (0 : Measure ℝ)
            (fun t x ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x) (ENNReal.ofReal ε)).toNat))) =
        fun _ ↦ 0 :=
      funext fun ε ↦ bracketingEntropyIntegrand_eq_zero_of_le_one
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

end TauCeti

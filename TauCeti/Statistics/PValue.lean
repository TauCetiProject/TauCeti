/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# P-variables and their calibration

A *p-variable* for a set `S` of measures, the null hypothesis, is a measurable function `p` with
values in `[0, ∞]` such that `μ {p ≤ u} ≤ u` for every `u` and every `μ ∈ S`. Its value on the
observed data is a *p-value*: rejecting the null when `p ≤ α` is a test of level `α`.

A *calibrator* is a function `f` such that `f ∘ p` has integral at most `1` for every measure of the
null, for every p-variable `p`. The values of `f ∘ p` are then e-values, a form of evidence against
the null that can be averaged. Among the nonincreasing functions `f` which vanish on `(1, ∞]`, the
calibrators are those with `∫⁻ u in [0, 1], f u ≤ 1`. In the other direction, Markov's inequality
states that the inverse of a function whose integral is at most `1` for every measure of the null is
a p-variable.

The measures of `S` are arbitrary. The bound `μ {p ≤ u} ≤ u` for `u ≥ 1` has content only if the
mass of `μ` is larger than `1`.

## Main definitions

* `TauCeti.IsPVar p S`: `p` is a p-variable for the set `S` of measures.

## Main results

* `TauCeti.isPVar_iff_forall_lt_one`: for measures of mass at most `1`, it is enough to bound
  `μ {p ≤ u}` for `u < 1`.
* `TauCeti.isPVar_image_map_iff`: p-variables for the images of the null by a measurable map.
* `TauCeti.isPVar_inv_of_lintegral_le_one`: the inverse of a function with integrals at most `1` is
  a p-variable.
* `TauCeti.IsPVar.lintegral_comp_le`: the integral of a nonincreasing function of a p-variable is at
  most its integral for the Lebesgue measure on `(0, ∞)`.
* `TauCeti.IsPVar.lintegral_comp_le_one`: a nonincreasing function which vanishes on `(1, ∞]` and
  has integral at most `1` on `[0, 1]` is a calibrator.
* `TauCeti.forall_isPVar_lintegral_comp_le_one_iff`: conversely, a calibrator for the uniform law on
  `[0, 1]` has integral at most `1` on `[0, 1]`.

## References

* V. Vovk, R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49 (2021),
  1736–1754, Proposition 2.1.
* A. Ramdas, R. Wang, *Hypothesis testing with e-values*, Foundations and Trends in Statistics
  (2025).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {p q : 𝓧 → ℝ≥0∞} {μ : Measure 𝓧} {S T : Set (Measure 𝓧)} {f : ℝ≥0∞ → ℝ≥0∞}

/-- A *p-variable* for a set `S` of measures: a measurable function `p` with values in `[0, ∞]` such
that `μ {p ≤ u} ≤ u` for every `u` and every measure `μ` of `S`. -/
structure IsPVar (p : 𝓧 → ℝ≥0∞) (S : Set (Measure 𝓧)) : Prop where
  /-- A p-variable is measurable. -/
  measurable : Measurable p
  /-- For a measure of the null, the event that a p-variable is at most `u` has mass at most
  `u`. -/
  measure_le ⦃μ : Measure 𝓧⦄ (hμ : μ ∈ S) (u : ℝ≥0∞) : μ {ω | p ω ≤ u} ≤ u

/-! ### First properties -/

/-- For the empty null, the p-variables are the measurable functions. -/
@[simp]
theorem isPVar_empty_iff : IsPVar p (∅ : Set (Measure 𝓧)) ↔ Measurable p :=
  ⟨fun h ↦ h.measurable, fun h ↦ ⟨h, by simp⟩⟩

/-- The p-variables for the null with one measure `μ`. -/
@[simp]
theorem isPVar_singleton_iff : IsPVar p {μ} ↔ Measurable p ∧ ∀ u, μ {ω | p ω ≤ u} ≤ u :=
  ⟨fun h ↦ ⟨h.measurable, h.measure_le rfl⟩, fun h ↦ ⟨h.1, by simpa using h.2⟩⟩

/-- The constant `∞` is a p-variable for every null. -/
@[simp]
theorem isPVar_top : IsPVar (⊤ : 𝓧 → ℝ≥0∞) S :=
  ⟨measurable_const, fun μ _ u ↦ by rcases eq_or_ne u ∞ with rfl | hu <;> simp [*]⟩

/-- The constant `1` is a p-variable for `S` if and only if the measures of `S` have mass at most
`1`. -/
@[simp]
theorem isPVar_one_iff : IsPVar (1 : 𝓧 → ℝ≥0∞) S ↔ ∀ μ ∈ S, μ univ ≤ 1 := by
  refine ⟨fun h μ hμ ↦ by simpa using h.measure_le hμ 1, fun h ↦ ⟨measurable_one, fun μ hμ u ↦ ?_⟩⟩
  by_cases hu : 1 ≤ u
  · simpa [hu] using (h μ hμ).trans hu
  · simp [hu]

/-- A measurable function which dominates a p-variable, up to a null set for each measure of the
null, is a p-variable. -/
theorem IsPVar.mono_ae (hp : IsPVar p S) (hq : Measurable q) (hpq : ∀ μ ∈ S, p ≤ᵐ[μ] q) :
    IsPVar q S :=
  ⟨hq, fun μ hμ u ↦ (measure_mono_ae ((hpq μ hμ).mono fun _ h hqu ↦ h.trans hqu)).trans
    (hp.measure_le hμ u)⟩

/-- A measurable function which dominates a p-variable is a p-variable. -/
theorem IsPVar.mono (hp : IsPVar p S) (hq : Measurable q) (hpq : p ≤ q) : IsPVar q S :=
  hp.mono_ae hq fun _ _ ↦ ae_of_all _ hpq

/-- Whether a measurable function is a p-variable does not depend on its values on a set which is
null for every measure of the null. -/
theorem isPVar_congr_ae (hp : Measurable p) (hq : Measurable q) (hpq : ∀ μ ∈ S, p =ᵐ[μ] q) :
    IsPVar p S ↔ IsPVar q S :=
  ⟨fun h ↦ h.mono_ae hq fun μ hμ ↦ (hpq μ hμ).le,
    fun h ↦ h.mono_ae hp fun μ hμ ↦ (hpq μ hμ).symm.le⟩

/-- A p-variable is almost everywhere positive for every measure of the null. -/
theorem IsPVar.ae_pos (hp : IsPVar p S) (hμ : μ ∈ S) : ∀ᵐ ω ∂μ, 0 < p ω := by
  simpa [ae_iff] using hp.measure_le hμ 0

/-- A p-variable for a null is a p-variable for every smaller null. -/
theorem IsPVar.anti (hp : IsPVar p T) (hST : S ⊆ T) : IsPVar p S :=
  ⟨hp.measurable, fun _ hμ ↦ hp.measure_le (hST hμ)⟩

/-- The p-variables for a union are the p-variables for both sets. -/
@[simp]
theorem isPVar_union_iff : IsPVar p (S ∪ T) ↔ IsPVar p S ∧ IsPVar p T :=
  ⟨fun h ↦ ⟨h.anti subset_union_left, h.anti subset_union_right⟩, fun h ↦
    ⟨h.1.measurable, fun _ hμ ↦ hμ.elim (h.1.measure_le ·) (h.2.measure_le ·)⟩⟩

/-- For a null of measures of mass at most `1`, a measurable function `p` is a p-variable as soon as
`μ {p ≤ u} ≤ u` for every `u < 1`. -/
theorem isPVar_iff_forall_lt_one (hS : ∀ μ ∈ S, μ univ ≤ 1) :
    IsPVar p S ↔ Measurable p ∧ ∀ μ ∈ S, ∀ u < 1, μ {ω | p ω ≤ u} ≤ u := by
  refine ⟨fun h ↦ ⟨h.measurable, fun μ hμ u _ ↦ h.measure_le hμ u⟩, fun h ↦ ⟨h.1, fun μ hμ u ↦ ?_⟩⟩
  rcases lt_or_ge u 1 with hu | hu
  · exact h.2 μ hμ u hu
  · exact (measure_mono (subset_univ _)).trans ((hS μ hμ).trans hu)

/-- A measurable function `q` is a p-variable for the images of the null by a measurable map `φ` if
and only if `q ∘ φ` is a p-variable for the null. -/
theorem isPVar_image_map_iff {q : 𝓨 → ℝ≥0∞} {φ : 𝓧 → 𝓨} (hq : Measurable q) (hφ : Measurable φ) :
    IsPVar q (Measure.map φ '' S) ↔ IsPVar (q ∘ φ) S := by
  have h (μ : Measure 𝓧) (u : ℝ≥0∞) : μ.map φ {y | q y ≤ u} = μ {ω | (q ∘ φ) ω ≤ u} :=
    Measure.map_apply hφ (hq measurableSet_Iic)
  exact ⟨fun hqS ↦ ⟨hq.comp hφ, fun μ hμ u ↦ h μ u ▸ hqS.measure_le (mem_image_of_mem _ hμ) u⟩,
    fun hqS ↦ ⟨hq, forall_mem_image.2 fun μ hμ u ↦ (h μ u).trans_le (hqS.measure_le hμ u)⟩⟩

/-- The pullback along a measurable map `φ` of a p-variable for the images of the null by `φ` is a
p-variable for the null. -/
theorem IsPVar.comp {q : 𝓨 → ℝ≥0∞} {φ : 𝓧 → 𝓨} (hq : IsPVar q (Measure.map φ '' S))
    (hφ : Measurable φ) : IsPVar (q ∘ φ) S :=
  (isPVar_image_map_iff hq.measurable hφ).1 hq

/-! ### Markov's inequality -/

/-- **Markov's inequality.** If `X` is measurable with integral at most `1` for every measure of the
null, then `X⁻¹` is a p-variable. So rejecting the null when `X` is at least `α⁻¹` is a test of
level `α`. -/
theorem isPVar_inv_of_lintegral_le_one {X : 𝓧 → ℝ≥0∞} (hX : Measurable X)
    (h : ∀ μ ∈ S, ∫⁻ ω, X ω ∂μ ≤ 1) : IsPVar X⁻¹ S := by
  refine ⟨hX.inv, fun μ hμ u ↦ ?_⟩
  simp only [Pi.inv_apply, ENNReal.inv_le_iff_inv_le (b := u)]
  rw [← inv_inv u, ENNReal.le_inv_iff_mul_le, inv_inv, mul_comm]
  exact (mul_meas_ge_le_lintegral hX u⁻¹).trans (h μ hμ)

/-! ### Calibration -/

/-- For a measure of the null, the event that a p-variable is in a lower set of `[0, ∞]` has mass at
most the length of this lower set. -/
theorem IsPVar.measure_preimage_le (hp : IsPVar p S) (hμ : μ ∈ S) {s : Set ℝ≥0∞}
    (hs : IsLowerSet s) : μ (p ⁻¹' s) ≤ volume.restrict (Ioi 0) (ENNReal.ofReal ⁻¹' s) := by
  -- The set is contained in `[0, sSup s]`, and `(0, b]` is contained in it for every `b < sSup s`.
  have hle : μ (p ⁻¹' s) ≤ sSup s :=
    (measure_mono fun ω ↦ le_sSup (a := p ω)).trans (hp.measure_le hμ (sSup s))
  refine hle.trans <| sSup_le fun a ha ↦ le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hsub : Ioc 0 b.toReal ⊆ ENNReal.ofReal ⁻¹' s := fun x hx ↦
    hs ((ENNReal.ofReal_le_of_le_toReal hx.2).trans hb.le) ha
  calc b = volume.restrict (Ioi 0) (Ioc 0 b.toReal) := by
        rw [Measure.restrict_eq_self _ Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_toReal hb.ne_top]
    _ ≤ volume.restrict (Ioi 0) (ENNReal.ofReal ⁻¹' s) := measure_mono hsub

/-- The integral of a nonincreasing function `f` of a p-variable, for a measure of the null, is at
most the integral of `f` for the Lebesgue measure on `(0, ∞)`. -/
theorem IsPVar.lintegral_comp_le (hp : IsPVar p S) (hμ : μ ∈ S) (hf : Antitone f) :
    ∫⁻ ω, f (p ω) ∂μ ≤ ∫⁻ u in Ioi (0 : ℝ), f (ENNReal.ofReal u) := by
  have hfm := hf.measurable
  have hpm := hp.measurable
  rw [lintegral_eq_lintegral_measure_ofReal_le μ (f := fun ω ↦ f (p ω)) (by fun_prop),
    lintegral_eq_lintegral_measure_ofReal_le (volume.restrict _)
      (f := fun u ↦ f (ENNReal.ofReal u)) (by fun_prop)]
  exact lintegral_mono fun t ↦ hp.measure_preimage_le hμ (s := {u | ENNReal.ofReal t ≤ f u})
    fun _ _ hba ha ↦ ha.trans (hf hba)

/-- **Calibration.** Let `f` be nonincreasing, zero on `(1, ∞]` and with integral at most `1` on
`[0, 1]`. Then `f ∘ p` has integral at most `1` for every measure of the null, for every p-variable
`p`. -/
theorem IsPVar.lintegral_comp_le_one (hp : IsPVar p S) (hμ : μ ∈ S) (hf : Antitone f)
    (hf_zero : ∀ u, 1 < u → f u = 0)
    (hf_int : ∫⁻ u in Icc (0 : ℝ) 1, f (ENNReal.ofReal u) ≤ 1) :
    ∫⁻ ω, f (p ω) ∂μ ≤ 1 := by
  refine (hp.lintegral_comp_le hμ hf).trans (le_trans ?_ hf_int)
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_mono fun u ↦ indicator_le (fun u hu ↦ ?_) u
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [indicator_of_mem (show u ∈ Icc 0 1 from ⟨le_of_lt hu, hu1⟩)]
  · simp [hf_zero _ (ENNReal.one_lt_ofReal.2 hu1)]

/-- The identity, with values in `[0, ∞]`, is a p-variable for the uniform law on `[0, 1]`. -/
theorem isPVar_ofReal_volume_restrict_Icc :
    IsPVar ENNReal.ofReal {volume.restrict (Icc (0 : ℝ) 1)} := by
  refine isPVar_singleton_iff.2 ⟨ENNReal.measurable_ofReal, fun u ↦ ?_⟩
  rcases eq_or_ne u ∞ with rfl | hu
  · exact le_top
  rw [Measure.restrict_apply (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  calc volume ({x | ENNReal.ofReal x ≤ u} ∩ Icc 0 1)
    _ ≤ volume (Icc 0 u.toReal) := measure_mono fun x hx ↦
      ⟨hx.2.1, (ENNReal.ofReal_le_iff_le_toReal hu).1 hx.1⟩
    _ = u := by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hu]

/-- **Calibrators.** A nonincreasing function `f` which is zero on `(1, ∞]` turns every p-variable
for the uniform law on `[0, 1]` into a function with integral at most `1` if and only if `f` has
integral at most `1` on `[0, 1]`. By `IsPVar.lintegral_comp_le_one`, the same then holds for the
p-variables for every null. -/
theorem forall_isPVar_lintegral_comp_le_one_iff (hf : Antitone f)
    (hf_zero : ∀ u, 1 < u → f u = 0) :
    (∀ p, IsPVar p {volume.restrict (Icc (0 : ℝ) 1)} → ∫⁻ x in Icc (0 : ℝ) 1, f (p x) ≤ 1) ↔
      ∫⁻ u in Icc (0 : ℝ) 1, f (ENNReal.ofReal u) ≤ 1 :=
  ⟨fun h ↦ h _ isPVar_ofReal_volume_restrict_Icc,
    fun h _ hp ↦ hp.lintegral_comp_le_one rfl hf hf_zero h⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Statistics.EValue.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Products of e-variables and of numeraires

Let `S` be a set of measures of mass at most `1`, the null hypothesis. An *e-variable* for `S` is a
measurable function `X` with values in `[0, ∞]` and with `∫⁻ X ∂μ ≤ 1` for every `μ ∈ S`. A
*numeraire* of the e-variables for `S` and a finite measure `P`, the alternative, is an e-variable
`X` such that `∫⁻ Z / X ∂P ≤ P {X ≠ 0 ∧ X ≠ ∞}` for every e-variable `Z`. It is the best e-variable
against `P` for the expected logarithm. Quotients are those of `ℝ≥0∞`, with `0 / 0 = ∞ / ∞ = 0`.

This file is about independent observations. If the null hypotheses are `S` and `T`, the null
hypothesis for a pair of observations is the set of the products `μ.prod ν` for `μ ∈ S` and
`ν ∈ T`. The function `(x, y) ↦ X x * Y y` is an e-variable for this set if `X` is one for `S` and
`Y` one for `T`, and it is a numeraire for `P.prod Q` if `X` is a numeraire for `P` and `Y` one for
`Q`. So an optimal bet on the pair is to bet on `x` and `y` separately, although an e-variable for
the products need not be a product. The same holds for finite families of observations.

The conditions on e-variables and numeraires are written out in the statements, except in
`TauCeti.IsEVar.mul_prod` and `TauCeti.IsEVar.lintegral_prod_left`.

## Main results

* `TauCeti.lintegral_prod_mul_le_one`, `TauCeti.lintegral_pi_prod_le_one`: products of e-variables
  are e-variables.
* `TauCeti.IsEVar.mul_prod`: the case of two observations, for the predicate `TauCeti.IsEVar`.
* `TauCeti.IsEVar.lintegral_prod_left`: integrating an e-variable for the products over the first
  observation, against a measure of `S`, gives an e-variable for `T`.
* `TauCeti.lintegral_div_mul_le_measure_prod`, `TauCeti.lintegral_div_prod_le_measure_pi`: products
  of numeraires are numeraires.
* `TauCeti.lintegral_div_mul_le_mul`, `TauCeti.lintegral_div_prod_le_prod`: the same for arbitrary
  finite bounds on the integrals of the ratios, which multiply.
* `TauCeti.lintegral_prod_le_mul_of_forall_lintegral_le`,
  `TauCeti.lintegral_pi_le_prod_of_forall_lintegral_le`: for finite `a` and `b`, if all the
  e-variables for `S` have integral at most `a` for `P`, and all those for `T` have integral at most
  `b` for `Q`, then all the e-variables for the products have integral at most `a * b` for
  `P.prod Q`. The same holds for finite products.

## Implementation notes

The integral of `Z / X` with respect to `P` is the integral of `Z` with respect to the measure with
density `X⁻¹`. If `X` is a numeraire, this measure is the reverse information projection of `P`. So
the results on numeraires follow from the bounds for products of arbitrary measures. For these,
replace the measures of the null with the given ones, one coordinate at a time.

## References

* M. Larsson, A. Ramdas, J. Ruf, *The numeraire e-variable and reverse information projection*,
  Ann. Statist. 53 (2025), 1015–1043.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### One observation -/

section Scaling

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S : Set (Measure 𝓧)} {P : Measure 𝓧} {X : 𝓧 → ℝ≥0∞}
  {a c : ℝ≥0∞}

/-- Let `a` and `c` be finite. If every measurable `Z` with integral at most `1` for all the
measures of `S` has integral at most `a` for `P`, then every measurable `Z` with integral at most
`c` for all the measures of `S` has integral at most `a * c` for `P`. The case `c = 0` is
included. -/
theorem lintegral_le_mul_of_forall_lintegral_le (ha : a ≠ ∞) (hc : c ≠ ∞)
    (hP : ∀ Z : 𝓧 → ℝ≥0∞, Measurable Z → (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) → ∫⁻ x, Z x ∂P ≤ a)
    {Z : 𝓧 → ℝ≥0∞} (hZ : Measurable Z) (hZS : ∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ c) :
    ∫⁻ x, Z x ∂P ≤ a * c := by
  -- a multiple `r * Z` with `r * c ≤ 1` is one of the functions in `hP`
  have key (r : ℝ≥0∞) (hr : r * c ≤ 1) : r * ∫⁻ x, Z x ∂P ≤ a := by
    rw [← lintegral_const_mul r hZ]
    refine hP _ (hZ.const_mul r) fun μ hμ ↦ ?_
    rw [lintegral_const_mul r hZ]
    exact (by gcongr; exact hZS μ hμ : r * ∫⁻ x, Z x ∂μ ≤ r * c).trans hr
  rw [← ENNReal.div_le_iff_le_mul (.inr ha) (.inl hc), ENNReal.div_eq_inv_mul]
  exact key c⁻¹ (ENNReal.inv_mul_le_one c)

/-- Let `S` be a set of measures of mass at most `1`, and let `X` be measurable. If the integrals
`∫⁻ Z / X ∂P` are bounded by a finite constant for the e-variables `Z` for `S`, in particular if `X`
is a numeraire, then `X` is positive `P`-almost everywhere. -/
theorem ae_ne_zero_of_forall_lintegral_div_le (hS : ∀ μ ∈ S, μ univ ≤ 1) (hX : Measurable X)
    (ha : a ≠ ∞)
    (hXP : ∀ Z : 𝓧 → ℝ≥0∞, Measurable Z → (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) → ∫⁻ x, Z x / X x ∂P ≤ a) :
    ∀ᵐ x ∂P, X x ≠ 0 := by
  have h : ∫⁻ x, (X x)⁻¹ ∂P ≤ a := by simpa using hXP 1 measurable_one (by simpa using hS)
  exact (ae_lt_top hX.inv (ne_top_of_le_ne_top ha h)).mono fun x hx h0 ↦ by simp [h0] at hx

end Scaling

/-! ### Two independent observations -/

section Prod

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {S : Set (Measure 𝓧)} {T : Set (Measure 𝓨)} {P : Measure 𝓧} {Q : Measure 𝓨}
  {X : 𝓧 → ℝ≥0∞} {Y : 𝓨 → ℝ≥0∞} {a b : ℝ≥0∞}

/-- Let `Z` be an e-variable for the products `μ.prod ν` with `μ ∈ S` and `ν ∈ T`. For `μ ∈ S`,
the integral `y ↦ ∫⁻ x, Z (x, y) ∂μ` over the first observation is an e-variable for `T`. The
measure `μ` and those of `T` are s-finite. -/
theorem IsEVar.lintegral_prod_left {Z : 𝓧 × 𝓨 → ℝ≥0∞} (hZ : IsEVar Z (image2 Measure.prod S T))
    {μ : Measure 𝓧} [SFinite μ] (hμ : μ ∈ S) (hT : ∀ ν ∈ T, SFinite ν) :
    IsEVar (fun y ↦ ∫⁻ x, Z (x, y) ∂μ) T := by
  refine ⟨hZ.measurable.lintegral_prod_left', fun ν hν ↦ ?_⟩
  have := hT ν hν
  rw [← lintegral_prod_symm' _ hZ.measurable]
  exact hZ.lintegral_le_one (mem_image2_of_mem hμ hν)

/-- Let `a` and `b` be finite. Suppose that the e-variables for `S` have integral at most `a` for
`P`, and that the e-variables for `T` have integral at most `b` for `Q`. Then the e-variables for
the products `μ.prod ν`, `μ ∈ S` and `ν ∈ T`, have integral at most `a * b` for `P.prod Q`. The
measure `Q` and those of `S` and `T` are s-finite. -/
theorem lintegral_prod_le_mul_of_forall_lintegral_le [SFinite Q]
    (hS : ∀ μ ∈ S, SFinite μ) (hT : ∀ ν ∈ T, SFinite ν) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hP : ∀ Z : 𝓧 → ℝ≥0∞, Measurable Z → (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) → ∫⁻ x, Z x ∂P ≤ a)
    (hQ : ∀ Z : 𝓨 → ℝ≥0∞, Measurable Z → (∀ ν ∈ T, ∫⁻ y, Z y ∂ν ≤ 1) → ∫⁻ y, Z y ∂Q ≤ b)
    {Z : 𝓧 × 𝓨 → ℝ≥0∞} (hZ : Measurable Z)
    (hZST : ∀ μ ∈ S, ∀ ν ∈ T, ∫⁻ z, Z z ∂(μ.prod ν) ≤ 1) :
    ∫⁻ z, Z z ∂(P.prod Q) ≤ a * b := by
  rw [lintegral_prod _ hZ.aemeasurable]
  refine lintegral_le_mul_of_forall_lintegral_le ha hb hP hZ.lintegral_prod_right' fun μ hμ ↦ ?_
  have := hS μ hμ
  rw [lintegral_lintegral_swap (f := fun x y ↦ Z (x, y)) hZ.aemeasurable]
  have hZS : IsEVar Z (image2 Measure.prod S T) := ⟨hZ, forall_mem_image2.2 hZST⟩
  have hZμ := hZS.lintegral_prod_left hμ hT
  exact hQ _ hZμ.measurable hZμ.lintegral_le_one

/-- **Products of e-variables.** If `X` is an e-variable for `S` and `Y` one for `T`, then
`(x, y) ↦ X x * Y y` is an e-variable for the products `μ.prod ν` with `μ ∈ S` and `ν ∈ T`. The
bound on the integral, which is the statement here, does not need `X` and `Y` to be measurable. -/
theorem lintegral_prod_mul_le_one (hXS : ∀ μ ∈ S, ∫⁻ x, X x ∂μ ≤ 1)
    (hYT : ∀ ν ∈ T, ∫⁻ y, Y y ∂ν ≤ 1) :
    ∀ μ ∈ S, ∀ ν ∈ T, ∫⁻ z, X z.1 * Y z.2 ∂(μ.prod ν) ≤ 1 := by
  intro μ hμ ν hν
  refine (lintegral_prod_le _).trans ((lintegral_mono fun x ↦ ?_).trans (hXS μ hμ))
  by_cases hx : X x = ∞
  · simp [hx]
  · rw [lintegral_const_mul' _ _ hx]
    exact mul_le_of_le_one_right' (hYT ν hν)

/-- The product of an e-variable for `S` and an e-variable for `T`, evaluated at two observations,
is an e-variable for the set of the products of a measure of `S` and a measure of `T`. -/
theorem IsEVar.mul_prod (hX : IsEVar X S) (hY : IsEVar Y T) :
    IsEVar (fun z : 𝓧 × 𝓨 ↦ X z.1 * Y z.2) (image2 Measure.prod S T) := by
  refine ⟨(hX.measurable.comp measurable_fst).mul (hY.measurable.comp measurable_snd), ?_⟩
  rintro _ ⟨μ, hμ, ν, hν, rfl⟩
  exact lintegral_prod_mul_le_one (fun _ h ↦ hX.lintegral_le_one h)
    (fun _ h ↦ hY.lintegral_le_one h) μ hμ ν hν

/-- Let `S` and `T` be sets of measures of mass at most `1`, let `X` and `Y` be measurable, and let
`a` and `b` be finite. If `∫⁻ Z / X ∂P ≤ a` for the e-variables `Z` for `S` and `∫⁻ Z / Y ∂Q ≤ b`
for the e-variables `Z` for `T`, then the ratios of the e-variables for the products `μ.prod ν`,
`μ ∈ S` and `ν ∈ T`, to `X x * Y y` have integral at most `a * b` for `P.prod Q`. The measure `Q` is
s-finite. -/
theorem lintegral_div_mul_le_mul [SFinite Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) (hX : Measurable X) (hY : Measurable Y)
    (ha : a ≠ ∞) (hb : b ≠ ∞)
    (hXP : ∀ Z : 𝓧 → ℝ≥0∞, Measurable Z → (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) → ∫⁻ x, Z x / X x ∂P ≤ a)
    (hYQ : ∀ Z : 𝓨 → ℝ≥0∞, Measurable Z → (∀ ν ∈ T, ∫⁻ y, Z y ∂ν ≤ 1) → ∫⁻ y, Z y / Y y ∂Q ≤ b)
    {Z : 𝓧 × 𝓨 → ℝ≥0∞} (hZ : Measurable Z)
    (hZST : ∀ μ ∈ S, ∀ ν ∈ T, ∫⁻ z, Z z ∂(μ.prod ν) ≤ 1) :
    ∫⁻ z, Z z / (X z.1 * Y z.2) ∂(P.prod Q) ≤ a * b := by
  have hX0 := ae_ne_zero_of_forall_lintegral_div_le hS hX ha hXP
  have hY0 := ae_ne_zero_of_forall_lintegral_div_le hT hY hb hYQ
  calc ∫⁻ z, Z z / (X z.1 * Y z.2) ∂(P.prod Q)
      = ∫⁻ z, (X z.1)⁻¹ * (Y z.2)⁻¹ * Z z ∂(P.prod Q) := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hX0,
          Measure.quasiMeasurePreserving_snd.ae hY0] with z h1 h2
        rw [div_eq_mul_inv, ENNReal.mul_inv (.inl h1) (.inr h2), mul_comm]
    _ = ∫⁻ z, Z z ∂((P.withDensity fun x ↦ (X x)⁻¹).prod (Q.withDensity fun y ↦ (Y y)⁻¹)) := by
        rw [prod_withDensity (by fun_prop) (by fun_prop),
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hZ]
        simp only [Pi.mul_apply]
    _ ≤ a * b := by
        refine lintegral_prod_le_mul_of_forall_lintegral_le
          (fun μ hμ ↦ have : IsFiniteMeasure μ := ⟨(hS μ hμ).trans_lt ENNReal.one_lt_top⟩
            inferInstance)
          (fun ν hν ↦ have : IsFiniteMeasure ν := ⟨(hT ν hν).trans_lt ENNReal.one_lt_top⟩
            inferInstance)
          ha hb (fun W hW hWS ↦ ?_) (fun W hW hWT ↦ ?_) hZ hZST
        · simpa [lintegral_withDensity_eq_lintegral_mul _ (hX.fun_inv) hW, div_eq_mul_inv,
            mul_comm] using hXP W hW hWS
        · simpa [lintegral_withDensity_eq_lintegral_mul _ (hY.fun_inv) hW, div_eq_mul_inv,
            mul_comm] using hYQ W hW hWT

/-- **The numeraire of a product.** Let `S` and `T` be sets of measures of mass at most `1`. If `X`
is a numeraire for `S` and `P`, and `Y` one for `T` and `Q`, then `(x, y) ↦ X x * Y y` is a
numeraire for the products `μ.prod ν`, `μ ∈ S` and `ν ∈ T`, and `P.prod Q`: this is the bound on
ratios, and `TauCeti.lintegral_prod_mul_le_one` shows that it is an e-variable. -/
theorem lintegral_div_mul_le_measure_prod [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) (hT : ∀ ν ∈ T, ν univ ≤ 1) (hX : Measurable X) (hY : Measurable Y)
    (hXP : ∀ Z : 𝓧 → ℝ≥0∞, Measurable Z → (∀ μ ∈ S, ∫⁻ x, Z x ∂μ ≤ 1) →
      ∫⁻ x, Z x / X x ∂P ≤ P {x | X x ≠ 0 ∧ X x ≠ ∞})
    (hYQ : ∀ Z : 𝓨 → ℝ≥0∞, Measurable Z → (∀ ν ∈ T, ∫⁻ y, Z y ∂ν ≤ 1) →
      ∫⁻ y, Z y / Y y ∂Q ≤ Q {y | Y y ≠ 0 ∧ Y y ≠ ∞})
    {Z : 𝓧 × 𝓨 → ℝ≥0∞} (hZ : Measurable Z)
    (hZST : ∀ μ ∈ S, ∀ ν ∈ T, ∫⁻ z, Z z ∂(μ.prod ν) ≤ 1) :
    ∫⁻ z, Z z / (X z.1 * Y z.2) ∂(P.prod Q) ≤
      P.prod Q {z | X z.1 * Y z.2 ≠ 0 ∧ X z.1 * Y z.2 ≠ ∞} := by
  refine (lintegral_div_mul_le_mul hS hT hX hY (measure_ne_top _ _) (measure_ne_top _ _)
    hXP hYQ hZ hZST).trans ?_
  rw [← Measure.prod_prod]
  exact measure_mono fun z ⟨h1, h2⟩ ↦
    ⟨mul_ne_zero h1.1 h2.1, ENNReal.mul_ne_top h1.2 h2.2⟩

end Prod

/-! ### Finitely many independent observations -/

section Pi

variable {ι : Type*} [Fintype ι] {𝓧 : ι → Type*} {m𝓧 : ∀ i, MeasurableSpace (𝓧 i)}
  {S : ∀ i, Set (Measure (𝓧 i))} {P : ∀ i, Measure (𝓧 i)} {X : ∀ i, 𝓧 i → ℝ≥0∞} {a : ι → ℝ≥0∞}

/-- Suppose that, for every `i`, the bound `a i` is finite and the e-variables for `S i` have
integral at most `a i` for `P i`. Then the e-variables for the product measures `Measure.pi μ`,
`μ i ∈ S i`, have integral at most `∏ i, a i` for `Measure.pi P`. The measures `P i` and those of
`S i` are σ-finite. -/
theorem lintegral_pi_le_prod_of_forall_lintegral_le [∀ i, SigmaFinite (P i)]
    (hS : ∀ i, ∀ μ ∈ S i, SigmaFinite μ) (ha : ∀ i, a i ≠ ∞)
    (hP : ∀ i, ∀ Z : 𝓧 i → ℝ≥0∞, Measurable Z → (∀ μ ∈ S i, ∫⁻ x, Z x ∂μ ≤ 1) →
      ∫⁻ x, Z x ∂(P i) ≤ a i)
    {Z : (∀ i, 𝓧 i) → ℝ≥0∞} (hZ : Measurable Z)
    (hZS : ∀ μ : ∀ i, Measure (𝓧 i), (∀ i, μ i ∈ S i) → ∫⁻ x, Z x ∂(Measure.pi μ) ≤ 1) :
    ∫⁻ x, Z x ∂(Measure.pi P) ≤ ∏ i, a i := by
  classical
  rcases isEmpty_or_nonempty (∀ i, 𝓧 i) with h | ⟨⟨x⟩⟩
  · simp
  -- replace the measures of the null with the measures `P i`, one coordinate at a time
  suffices H : ∀ (s : Finset ι) (ρ : ∀ i, Measure (𝓧 i)), (∀ i ∈ s, ρ i = P i) →
      (∀ i ∉ s, ρ i ∈ S i) → ∫⁻ x, Z x ∂(Measure.pi ρ) ≤ ∏ i ∈ s, a i from
    H Finset.univ P (fun _ _ ↦ rfl) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun ρ _ hρ ↦ by simpa using hZS ρ fun i ↦ hρ i (by simp)
  | insert j s hj ih =>
    intro ρ hρP hρS
    have (i : ι) : SigmaFinite (ρ i) := by
      by_cases hi : i ∈ insert j s
      · rw [hρP i hi]; infer_instance
      · exact hS i _ (hρS i hi)
    have hρj : ρ j = P j := hρP j (Finset.mem_insert_self j s)
    -- `W y` is the integral of `Z` over the coordinates other than `j`, the `j`-th one being `y`
    let ρ' := Function.update ρ j (Measure.dirac (x j))
    have (i : ι) : SigmaFinite (ρ' i) :=
      (Function.forall_update_iff ρ fun _ m ↦ SigmaFinite m).2
        ⟨inferInstance, fun _ _ ↦ inferInstance⟩ i
    have : IsProbabilityMeasure (ρ' j) := by
      simp only [ρ', Function.update_self]
      infer_instance
    let W (y : 𝓧 j) : ℝ≥0∞ := ∫⁻ z, Z (Function.update z j y) ∂(Measure.pi ρ')
    have hZ' : Measurable fun q : (∀ i, 𝓧 i) × 𝓧 j ↦ Z (Function.update q.1 j q.2) :=
      hZ.comp measurable_update'
    have hW (ν : Measure (𝓧 j)) [SigmaFinite ν] :
        ∫⁻ z, Z z ∂(Measure.pi (Function.update ρ j ν)) = ∫⁻ y, W y ∂ν := by
      have h := measurePreserving_update_prod_pi_update ρ' j ν
      rw [Function.update_idem] at h
      rw [← h.lintegral_comp hZ, lintegral_prod_symm' _ hZ']
    rw [Finset.prod_insert hj, ← Function.update_eq_self j ρ, hW, hρj]
    refine lintegral_le_mul_of_forall_lintegral_le (ha j) (ENNReal.prod_ne_top fun i _ ↦ ha i)
      (hP j) hZ'.lintegral_prod_left' fun μ hμ ↦ ?_
    have := hS j μ hμ
    rw [← hW μ]
    refine ih _ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [Function.update_of_ne hij, hρP i (Finset.mem_insert_of_mem hi)]
    · rcases eq_or_ne i j with rfl | hij
      · simpa using hμ
      · rw [Function.update_of_ne hij]
        exact hρS i (by simp [hij, hi])

/-- **Finite products of e-variables.** Let `S i` be sets of σ-finite measures. If `X i` is an
e-variable for `S i` for every `i`, then `x ↦ ∏ i, X i (x i)` is an e-variable for the product
measures `Measure.pi μ` with `μ i ∈ S i`. -/
theorem lintegral_pi_prod_le_one (hS : ∀ i, ∀ μ ∈ S i, SigmaFinite μ) (hX : ∀ i, Measurable (X i))
    (hXS : ∀ i, ∀ μ ∈ S i, ∫⁻ x, X i x ∂μ ≤ 1) {μ : ∀ i, Measure (𝓧 i)} (hμ : ∀ i, μ i ∈ S i) :
    ∫⁻ x, ∏ i, X i (x i) ∂(Measure.pi μ) ≤ 1 := by
  have (i : ι) := hS i _ (hμ i)
  rw [lintegral_fintype_prod_eq_prod μ hX]
  exact Finset.prod_le_one fun i _ ↦ hXS i _ (hμ i)

/-- Let `S i` be sets of measures of mass at most `1`, let `P i` be σ-finite, let `X i` be
measurable, and let the bounds `a i` be finite. If `∫⁻ Z / X i ∂(P i) ≤ a i` for every `i` and every
e-variable `Z` for `S i`, then the ratios of the e-variables for the product measures
`Measure.pi μ`, `μ i ∈ S i`, to `∏ i, X i (x i)` have integral at most `∏ i, a i` for
`Measure.pi P`. -/
theorem lintegral_div_prod_le_prod [∀ i, SigmaFinite (P i)]
    (hS : ∀ i, ∀ μ ∈ S i, μ univ ≤ 1) (hX : ∀ i, Measurable (X i)) (ha : ∀ i, a i ≠ ∞)
    (hXP : ∀ i, ∀ Z : 𝓧 i → ℝ≥0∞, Measurable Z → (∀ μ ∈ S i, ∫⁻ x, Z x ∂μ ≤ 1) →
      ∫⁻ x, Z x / X i x ∂(P i) ≤ a i)
    {Z : (∀ i, 𝓧 i) → ℝ≥0∞} (hZ : Measurable Z)
    (hZS : ∀ μ : ∀ i, Measure (𝓧 i), (∀ i, μ i ∈ S i) → ∫⁻ x, Z x ∂(Measure.pi μ) ≤ 1) :
    ∫⁻ x, Z x / ∏ i, X i (x i) ∂(Measure.pi P) ≤ ∏ i, a i := by
  have hX0 (i : ι) := ae_ne_zero_of_forall_lintegral_div_le (hS i) (hX i) (ha i) (hXP i)
  have (i : ι) : SigmaFinite ((P i).withDensity fun x ↦ (X i x)⁻¹) :=
    .withDensity_of_ne_top ((hX0 i).mono fun x hx ↦ ENNReal.inv_ne_top.2 hx)
  have hX0' := Measure.ae_pi_of_ae hX0
  calc ∫⁻ x, Z x / ∏ i, X i (x i) ∂(Measure.pi P)
      = ∫⁻ x, (∏ i, (X i (x i))⁻¹) * Z x ∂(Measure.pi P) := by
        refine lintegral_congr_ae (hX0'.mono fun x hx ↦ ?_)
        simp only
        rw [div_eq_mul_inv, ENNReal.prod_inv_distrib fun i _ j _ _ ↦ .inl (hx i), mul_comm]
    _ = ∫⁻ x, Z x ∂(Measure.pi fun i ↦ (P i).withDensity fun x ↦ (X i x)⁻¹) := by
        rw [pi_withDensity P fun i ↦ (hX i).fun_inv,
          lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hZ]
        simp only [Pi.mul_apply]
    _ ≤ ∏ i, a i :=
        lintegral_pi_le_prod_of_forall_lintegral_le
          (fun i μ hμ ↦ have : IsFiniteMeasure μ := ⟨(hS i μ hμ).trans_lt ENNReal.one_lt_top⟩
            inferInstance) ha
          (fun i W hW hWS ↦ by
            simpa [lintegral_withDensity_eq_lintegral_mul _ (hX i).fun_inv hW, div_eq_mul_inv,
              mul_comm] using hXP i W hW hWS)
          hZ hZS

/-- **The numeraire of a finite product.** Let `S i` be sets of measures of mass at most `1`. If
`X i` is a numeraire for `S i` and `P i` for every `i`, then `x ↦ ∏ i, X i (x i)` is a numeraire for
the product measures `Measure.pi μ`, `μ i ∈ S i`, and `Measure.pi P`: this is the bound on ratios,
and `TauCeti.lintegral_pi_prod_le_one` shows that it is an e-variable. -/
theorem lintegral_div_prod_le_measure_pi [∀ i, IsFiniteMeasure (P i)]
    (hS : ∀ i, ∀ μ ∈ S i, μ univ ≤ 1) (hX : ∀ i, Measurable (X i))
    (hXP : ∀ i, ∀ Z : 𝓧 i → ℝ≥0∞, Measurable Z → (∀ μ ∈ S i, ∫⁻ x, Z x ∂μ ≤ 1) →
      ∫⁻ x, Z x / X i x ∂(P i) ≤ P i {x | X i x ≠ 0 ∧ X i x ≠ ∞})
    {Z : (∀ i, 𝓧 i) → ℝ≥0∞} (hZ : Measurable Z)
    (hZS : ∀ μ : ∀ i, Measure (𝓧 i), (∀ i, μ i ∈ S i) → ∫⁻ x, Z x ∂(Measure.pi μ) ≤ 1) :
    ∫⁻ x, Z x / ∏ i, X i (x i) ∂(Measure.pi P) ≤
      Measure.pi P {x | ∏ i, X i (x i) ≠ 0 ∧ ∏ i, X i (x i) ≠ ∞} := by
  refine (lintegral_div_prod_le_prod hS hX (fun i ↦ measure_ne_top _ _) hXP hZ hZS).trans ?_
  rw [← Measure.pi_pi]
  exact measure_mono fun x hx ↦ ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ (hx i trivial).1,
    ENNReal.prod_ne_top fun i _ ↦ (hx i trivial).2⟩

end Pi

end TauCeti

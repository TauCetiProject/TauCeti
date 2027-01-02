/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.InformationTheory.RenyiDivergence.Basic
public import TauCeti.Statistics.Learning.Privacy.GaussianMechanism
import TauCeti.InformationTheory.RenyiDivergence.CompProd
import TauCeti.InformationTheory.RenyiDivergence.DataProcessing
import TauCeti.InformationTheory.RenyiDivergence.Gaussian
import TauCeti.InformationTheory.RenyiDivergence.Monotone
import TauCeti.InformationTheory.RenyiDivergence.ProbabilityPreservation
import TauCeti.InformationTheory.RenyiDivergence.Prod

/-!
# Rényi differential privacy

A mechanism is a map `M : 𝒟 → Measure Y` from data sets to laws of releases, and `Adj` is an
arbitrary adjacency relation on data sets. The mechanism is `(α, ε)`-Rényi differentially private
(`TauCeti.IsRenyiDP Adj M α ε`) when `D_α(M D ‖ M D') ≤ ε` for all adjacent `D`, `D'` (Mironov,
Definition 4). The relation need not be symmetric, so the bound covers both orders of a pair only
when `Adj` is symmetric.

The privacy notion is meant for probability measures as values and orders `α > 0`, `α ≠ 1`. At the
orders `0` and `1` the value of `TauCeti.renyiDiv` is a convention that vanishes on probability
measures, so there the predicate holds for all such mechanisms.

## Main definitions

* `TauCeti.IsRenyiDP Adj M α ε`: `(α, ε)`-Rényi differential privacy.

## Main results

* `TauCeti.IsRenyiDP.postProcess`: post-processing by a Markov kernel.
* `TauCeti.IsRenyiDP.mono_order`: privacy at an order implies privacy at smaller orders.
* `TauCeti.IsRenyiDP.measureReal_le`: for `α > 1`, the `(ε + log (1/δ) / (α - 1), δ)` inequality
  of differential privacy; `TauCeti.IsRenyiDP.isDifferentiallyPrivate` is the instance for data
  sets that differ in one record.
* `TauCeti.isRenyiDP_compProd`: adaptive composition; the budgets add. No countability hypothesis
  on the output spaces is needed.
* `TauCeti.renyiDiv_gaussianMechanism`, `TauCeti.isRenyiDP_gaussianMechanism`: the Gaussian
  mechanism with standard deviation `s` is `(α, α Δ² / (2 s²))`-private for a query of Euclidean
  sensitivity `Δ`.

## References

* I. Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: Definition 4,
  p. 3; Proposition 1, p. 4; Proposition 3, p. 5; Corollary 3, p. 8.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {𝒟 Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {Adj : 𝒟 → 𝒟 → Prop}
  {M : 𝒟 → Measure Y} {α β : ℝ} {ε ε' : ℝ≥0}

/-- `(α, ε)`-**Rényi differential privacy** of a mechanism `M` for an adjacency relation `Adj` on
data sets: the Rényi divergence of order `α` between the laws of the releases at adjacent data sets
is at most `ε`. At the orders `0` and `1`, `TauCeti.renyiDiv` vanishes on probability measures by
convention, so the predicate is no privacy guarantee there. -/
def IsRenyiDP (Adj : 𝒟 → 𝒟 → Prop) (M : 𝒟 → Measure Y) (α : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ D D', Adj D D' → renyiDiv α (M D) (M D') ≤ ε

/-- The defining property of `(α, ε)`-Rényi differential privacy. -/
@[simp]
theorem isRenyiDP_iff :
    IsRenyiDP Adj M α ε ↔ ∀ D D', Adj D D' → renyiDiv α (M D) (M D') ≤ ε :=
  Iff.rfl

/-- The divergence bound for one pair of adjacent data sets. -/
theorem IsRenyiDP.renyiDiv_le (h : IsRenyiDP Adj M α ε) {D D' : 𝒟} (hD : Adj D D') :
    renyiDiv α (M D) (M D') ≤ ε :=
  h D D' hD

/-- Rényi differential privacy is monotone in the privacy budget. -/
theorem IsRenyiDP.mono (h : IsRenyiDP Adj M α ε) (hε : ε ≤ ε') : IsRenyiDP Adj M α ε' :=
  fun _ _ hD ↦ (h.renyiDiv_le hD).trans (ENNReal.coe_le_coe.2 hε)

/-- A constant mechanism with a probability measure as its value is `(α, ε)`-private. -/
theorem _root_.MeasureTheory.Measure.isRenyiDP_const (ν : Measure Y) [IsProbabilityMeasure ν]
    (Adj : 𝒟 → 𝒟 → Prop) (α : ℝ) (ε : ℝ≥0) : IsRenyiDP Adj (fun _ ↦ ν) α ε :=
  fun _ _ _ ↦ by simp

/-- **Post-processing**: applying a Markov kernel to the release of an `(α, ε)`-Rényi
differentially private mechanism with probability measures as values preserves the parameters. -/
theorem IsRenyiDP.postProcess [∀ D, IsProbabilityMeasure (M D)] (h : IsRenyiDP Adj M α ε)
    (κ : Kernel Y Z) [IsMarkovKernel κ] : IsRenyiDP Adj (fun D ↦ κ ∘ₘ M D) α ε :=
  fun D D' hD ↦ (renyiDiv_comp_right_le α (M D) (M D') κ).trans (h.renyiDiv_le hD)

/-- Rényi differential privacy at an order `β ≠ 1` implies it, with the same budget, at every order
`α ∈ [0, β]`. -/
theorem IsRenyiDP.mono_order [∀ D, IsProbabilityMeasure (M D)] (h : IsRenyiDP Adj M β ε)
    (hα : 0 ≤ α) (hβ : β ≠ 1) (hαβ : α ≤ β) : IsRenyiDP Adj M α ε :=
  fun _ _ hD ↦ (renyiDiv_le_renyiDiv_of_le hα hβ hαβ).trans (h.renyiDiv_le hD)

/-- **From Rényi to `(ε, δ)` differential privacy** (Mironov, Proposition 3): if `M` is
`(α, ε)`-Rényi differentially private with `α > 1` and has probability measures as values, then for
adjacent `D`, `D'`, every `δ > 0` and every set `A`,
`(M D)(A) ≤ exp (ε + log (1/δ) / (α - 1)) (M D')(A) + δ`. -/
theorem IsRenyiDP.measureReal_le [∀ D, IsProbabilityMeasure (M D)] (h : IsRenyiDP Adj M α ε)
    (hα : 1 < α) {D D' : 𝒟} (hD : Adj D D') {δ : ℝ} (hδ : 0 < δ) (A : Set Y) :
    (M D).real A ≤ exp (ε + log (1 / δ) / (α - 1)) * (M D').real A + δ :=
  measureReal_le_of_renyiDiv_le hα (h.renyiDiv_le hD) hδ A

/-- On data sets of `n` records, with adjacency given by a change of at most one record,
`(α, ε)`-Rényi differential privacy with `α > 1` implies
`(ε + log (1/δ) / (α - 1), δ)`-differential privacy for every `δ > 0`. -/
theorem IsRenyiDP.isDifferentiallyPrivate {X : Type*} [DecidableEq X] {n : ℕ}
    {M : (Fin n → X) → Measure Y} [∀ D, IsProbabilityMeasure (M D)]
    (h : IsRenyiDP (fun D D' ↦ hammingDist D D' ≤ 1) M α ε) (hα : 1 < α) {δ : ℝ} (hδ : 0 < δ) :
    IsDifferentiallyPrivate M (ε + log (1 / δ) / (α - 1)) δ :=
  isDifferentiallyPrivate_iff.2 fun _ _ hD A _ ↦ h.measureReal_le hα hD hδ A

/-- **Adaptive composition** (Mironov, Proposition 1). Let `M` be an `(α, ε₁)`-Rényi
differentially private mechanism of order `α > 0` with σ-finite measures as values, and let `K`
assign to each data set a Markov kernel from first releases to second releases, such that
`D ↦ K D y` is `(α, ε₂)`-private for every first release `y`. Then the joint release
`D ↦ M D ⊗ₘ K D` is `(α, ε₁ + ε₂)`-private. -/
theorem isRenyiDP_compProd [∀ D, SigmaFinite (M D)] {K : 𝒟 → Kernel Y Z}
    [∀ D, IsMarkovKernel (K D)] (hα : 0 < α) {ε₁ ε₂ : ℝ≥0} (hM : IsRenyiDP Adj M α ε₁)
    (hK : ∀ y, IsRenyiDP Adj (fun D ↦ K D y) α ε₂) :
    IsRenyiDP Adj (fun D ↦ M D ⊗ₘ K D) α (ε₁ + ε₂) := fun D D' hD ↦ by
  rw [ENNReal.coe_add]
  refine (renyiDiv_compProd_le hα (M D) (M D') (K D) (K D')
    (.of_forall fun y ↦ (hK y).renyiDiv_le hD)).trans ?_
  exact add_le_add_left (hM.renyiDiv_le hD) _

/-- The Rényi divergence of order `α ≠ 1` between the releases of the Gaussian mechanism with
standard deviation `s ≠ 0` at two data sets is `α d² / (2 s²)`, where `d` is the Euclidean distance
between the two values of the query. At negative orders both sides are `0`. -/
theorem renyiDiv_gaussianMechanism {ι : Type*} [Fintype ι] (f : 𝒟 → ι → ℝ) {s : ℝ≥0} (hs : s ≠ 0)
    (hα : α ≠ 1) (D D' : 𝒟) :
    renyiDiv α (gaussianMechanism f s D) (gaussianMechanism f s D') =
      ENNReal.ofReal (α * (∑ j, (f D j - f D' j) ^ 2) / (2 * s ^ 2)) := by
  rw [gaussianMechanism_def, gaussianMechanism_def, renyiDiv_pi]
  simp only [renyiDiv_gaussianReal hα _ _ (pow_ne_zero 2 hs), NNReal.coe_pow]
  rcases le_or_gt 0 α with hα₀ | hα₀
  · rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.mul_sum, Finset.sum_div]
  -- At a negative order every term is truncated to `0`.
  have h (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (α * x / (2 * s ^ 2)) = 0 :=
    ENNReal.ofReal_of_nonpos <| div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hα₀.le hx) (by positivity)
  rw [h _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_eq_zero fun _ _ ↦ h _ (sq_nonneg _)

/-- **The Gaussian mechanism** (Mironov, Corollary 3). If the Euclidean sensitivity of the query
`f` over adjacent data sets is at most `Δ`, then the Gaussian mechanism with standard deviation
`s ≠ 0` is `(α, α Δ² / (2 s²))`-Rényi differentially private. The order `α` is arbitrary; as
for `TauCeti.IsRenyiDP`, this is a privacy guarantee for `α > 0`, `α ≠ 1`. -/
theorem isRenyiDP_gaussianMechanism {ι : Type*} [Fintype ι] (f : 𝒟 → ι → ℝ) {Δ : ℝ} {s : ℝ≥0}
    (hs : s ≠ 0) (hsens : ∀ D D', Adj D D' → √(∑ j, (f D j - f D' j) ^ 2) ≤ Δ) :
    IsRenyiDP Adj (gaussianMechanism f s) α (α * Δ ^ 2 / (2 * s ^ 2)).toNNReal := by
  intro D D' hD
  rcases eq_or_ne α 1 with rfl | hα
  · simp
  rw [renyiDiv_gaussianMechanism f hs hα]
  rcases le_or_gt 0 α with hα₀ | hα₀
  · refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact (sqrt_le_iff.1 (hsens D D' hD)).2
  rw [ENNReal.ofReal_of_nonpos]
  · exact zero_le
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hα₀.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity)

end TauCeti

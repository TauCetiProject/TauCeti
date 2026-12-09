/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Statistics.Learning.Privacy.Basic
import Mathlib.Probability.Kernel.Integral
import TauCeti.InformationTheory.KullbackLeibler.QuadraticBound
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# Contraction of the relative entropy under local privacy

An `ε`-locally private Markov kernel `Q` contracts the relative entropy: the release laws
`Q ∘ₘ P₁` and `Q ∘ₘ P₂` of two input laws satisfy
`klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) ≤ (e^ε - 1)² (tvDist P₁ P₂ / 2)²`, where
`tvDist P₁ P₂ / 2 = sup_B |P₁ B - P₂ B|`. However informative the inputs are, one private
release carries relative entropy of order `ε²` only.

The proof is eventwise. For a measurable `A` the release probabilities `q x = Q x A` lie in
`[m, e^ε m]` with `m = inf q`, so their integrals against `P₁` and `P₂` differ by at most
`(e^ε - 1) m (tvDist P₁ P₂ / 2)`, and `m ≤ (Q ∘ₘ P₂) A`. Hence the density of `Q ∘ₘ P₁` with
respect to `Q ∘ₘ P₂` lies within `δ = (e^ε - 1) (tvDist P₁ P₂ / 2)` of `1`, and the relative
entropy is at most `δ²`.

## Main results

* `ProbabilityTheory.Kernel.abs_measureReal_comp_sub_le_of_isLocallyPrivate`: the eventwise bound
  `|(Q ∘ₘ P₁) A - (Q ∘ₘ P₂) A| ≤ (e^ε - 1) (tvDist P₁ P₂ / 2) (Q ∘ₘ P₂) A`.
* `ProbabilityTheory.Kernel.klDiv_comp_le_of_isLocallyPrivate`: the one-sided contraction.
* `ProbabilityTheory.Kernel.klDiv_add_klDiv_le_two_mul_of_isLocallyPrivate`:
  the symmetrized relative entropy is at most `2 (e^ε - 1)² (tvDist P₁ P₂ / 2)²`.
* `ProbabilityTheory.Kernel.klDiv_add_klDiv_le_of_isLocallyPrivate`:
  the same with the constant `4` of Duchi, Jordan and Wainwright.

## References

* J. C. Duchi, M. I. Jordan and M. J. Wainwright, *Local privacy and statistical minimax rates*,
  FOCS 2013, Theorem 1.

The proofs are adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/Privacy/Basic.lean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti

namespace ProbabilityTheory.Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ε : ℝ}

/-- For an `ε`-locally private Markov kernel `Q`, the release laws `Q ∘ₘ P₁` and `Q ∘ₘ P₂` differ
on each event `A` by at most `(e^ε - 1) (tvDist P₁ P₂ / 2)` times the probability of `A` under
`Q ∘ₘ P₂`. -/
theorem abs_measureReal_comp_sub_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {A : Set Y} (hA : MeasurableSet A) :
    |(Q ∘ₘ P₁).real A - (Q ∘ₘ P₂).real A| ≤
      (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * (Q ∘ₘ P₂).real A := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure P₁
  have he1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.2 <|
    hQ.one_le_exp (x := Classical.arbitrary X) MeasurableSet.univ (by simp)
  set q : X → ℝ := fun x ↦ (Q x).real A
  have hqm : Measurable q := (Q.measurable_coe hA).ennreal_toReal
  -- the infimum `m` of the release probabilities of `A`, which all lie in `[m, e^ε m]`
  set m : ℝ := ⨅ x, q x
  have hbdd : BddBelow (range q) := ⟨0, by rintro _ ⟨x, rfl⟩; exact measureReal_nonneg⟩
  have hmq (x : X) : m ≤ q x := ciInf_le hbdd x
  have hqm' (x : X) : q x ≤ Real.exp ε * m := by
    have : q x / Real.exp ε ≤ m := le_ciInf fun x' ↦ by
      rw [div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact hQ.measureReal_le x x' hA
    rwa [div_le_iff₀ (Real.exp_pos _), mul_comm] at this
  have hreal (P : Measure X) [IsProbabilityMeasure P] : (Q ∘ₘ P).real A = ∫ x, q x ∂P := by
    rw [measureReal_def, Measure.bind_apply hA Q.aemeasurable,
      ← integral_toReal (Q.measurable_coe hA).aemeasurable (ae_of_all _ fun x ↦ by finiteness)]
    simp only [q, measureReal_def]
  have hint (P : Measure X) [IsProbabilityMeasure P] : Integrable q P :=
    IsMarkovKernel.integrable P Q hA
  -- centre `q` at the midpoint of `[m, e^ε m]` and apply the total variation bound
  set c : ℝ := (Real.exp ε - 1) * m / 2
  have hbd (x : X) : |q x - (m + c)| ≤ c :=
    abs_le.2 ⟨by linarith [hmq x], by simp only [c]; linarith [hqm' x]⟩
  have hψ := norm_integral_sub_integral_le_mul_tvDist (μ := P₁) (ν := P₂)
    (f := fun x ↦ q x - (m + c)) (C := c) (hqm.sub_const _).aestronglyMeasurable
    (hqm.sub_const _).aestronglyMeasurable
    (ae_of_all _ hbd) (ae_of_all _ hbd)
  have hsub (P : Measure X) [IsProbabilityMeasure P] :
      ∫ x, (q x - (m + c)) ∂P = ∫ x, q x ∂P - (m + c) := by
    rw [integral_sub (hint P) (integrable_const _)]
    simp
  rw [hsub, hsub, sub_sub_sub_cancel_right, Real.norm_eq_abs] at hψ
  have hmP : m ≤ ∫ x, q x ∂P₂ := by
    simpa using integral_mono (integrable_const m) (hint P₂) hmq
  rw [hreal, hreal]
  calc |∫ x, q x ∂P₁ - ∫ x, q x ∂P₂| ≤ c * tvDist P₁ P₂ := hψ
    _ = (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * m := by ring
    _ ≤ (Real.exp ε - 1) * (tvDist P₁ P₂ / 2) * ∫ x, q x ∂P₂ := by
      gcongr
      exact mul_nonneg he1 (div_nonneg tvDist_nonneg zero_le_two)

/-- **Contraction of the relative entropy under local privacy.** For an `ε`-locally private
Markov kernel `Q`, the relative entropy of the release laws is at most
`(e^ε - 1)² (tvDist P₁ P₂ / 2)²`. -/
theorem klDiv_comp_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) ≤
      ENNReal.ofReal ((Real.exp ε - 1) ^ 2 * (tvDist P₁ P₂ / 2) ^ 2) := by
  rw [← mul_pow]
  exact Measure.klDiv_le_ofReal_sq_of_abs_measureReal_sub_le _ _ fun A hA ↦
    abs_measureReal_comp_sub_le_of_isLocallyPrivate Q hQ P₁ P₂ hA

/-- **Contraction under local privacy**, with the constant `2`: for an `ε`-locally private Markov
kernel `Q`, the symmetrized relative entropy of the release laws is at most
`2 (e^ε - 1)² (tvDist P₁ P₂ / 2)²`. -/
theorem klDiv_add_klDiv_le_two_mul_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) + klDiv (Q ∘ₘ P₂) (Q ∘ₘ P₁) ≤
      ENNReal.ofReal (2 * (Real.exp ε - 1) ^ 2 * (tvDist P₁ P₂ / 2) ^ 2) := by
  have h1 := klDiv_comp_le_of_isLocallyPrivate Q hQ P₁ P₂
  have h2 := klDiv_comp_le_of_isLocallyPrivate Q hQ P₂ P₁
  rw [tvDist_comm P₂ P₁] at h2
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Contraction under local privacy** (Duchi, Jordan and Wainwright): for an `ε`-locally private
Markov kernel `Q`, the symmetrized relative entropy of the release laws is at most
`4 (e^ε - 1)² (tvDist P₁ P₂ / 2)²`, where `tvDist P₁ P₂ / 2 = sup_B |P₁ B - P₂ B|`. -/
theorem klDiv_add_klDiv_le_of_isLocallyPrivate (Q : Kernel X Y) [IsMarkovKernel Q]
    (hQ : IsLocallyPrivate (fun x ↦ Q x) ε) (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] :
    klDiv (Q ∘ₘ P₁) (Q ∘ₘ P₂) + klDiv (Q ∘ₘ P₂) (Q ∘ₘ P₁) ≤
      ENNReal.ofReal (4 * (Real.exp ε - 1) ^ 2 * (tvDist P₁ P₂ / 2) ^ 2) :=
  (klDiv_add_klDiv_le_two_mul_of_isLocallyPrivate Q hQ P₁ P₂).trans <|
    ENNReal.ofReal_le_ofReal (by gcongr; norm_num)

end ProbabilityTheory.Kernel

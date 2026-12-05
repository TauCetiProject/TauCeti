/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import TauCeti.Statistics.Experiments.Tests
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Least favorable mixtures

Let `P : Kernel Θ X` be a statistical model, `H₀` a set of null parameters and `Λ` a probability
prior carried by `H₀`, that is `Λ H₀ᶜ = 0`. A test `ψ` of level `α` on `H₀` has level `α` also under
the mixture `P ∘ₘ Λ`. When `ψ` is integrable under the mixture, its power under the mixture is
the `Λ`-average of its powers; the nonintegrable case is handled separately below. Hence a
test that is most powerful at level `α` for the simple null `P ∘ₘ Λ` against an alternative `Q`
is at least as powerful against `Q` as every test of level `α` on the composite null `H₀`
(Pfanzagl, Prop. 4.4.2). If moreover the test has level `α` on `H₀` and size `α` under the
mixture, its power equals `α` for `Λ`-almost every parameter: a least favorable prior is
concentrated where the power function attains the level. Such a test is also a competitor in
the problem of every other prior `Λ'` carried by `H₀`, so a most powerful test for `P ∘ₘ Λ'`
has at least its power against `Q`.

No finiteness of the kernel is assumed: an observable that is not integrable under the mixture
has the junk integral `0`, and the level `α` is then nonnegative because a probability prior
carried by `H₀` forces `H₀` to be nonempty.

## Main results

* `TauCeti.HasTestLevel.integral_comp_le`: a test of level `α` on `H₀` has level `α` under the
  mixture `P ∘ₘ Λ` of every probability prior `Λ` carried by `H₀`.
* `TauCeti.most_powerful_of_mixture_null`: a most powerful level-`α` test for the mixture null
  is at least as powerful against `Q` as every test of level `α` on `H₀`. If it also has level
  `α` on `H₀`, it is most powerful for the composite null against `Q`.
* `TauCeti.HasTestLevel.ae_testPower_eq`: a test of level `α` on `H₀` with size `α` under the
  mixture has power `α` for `Λ`-almost every parameter.
* `TauCeti.ae_testPower_eq_of_most_powerful_mixture`: this concentration, together with the
  comparison with the most powerful tests of the other priors carried by `H₀`.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter, 1994, Lemma 4.3.12, p. 135, and
  Proposition 4.4.2, p. 136.

The sufficiency part is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Inference/Testing.lean`
(`most_powerful_of_mixture_null`), where the level is required at every parameter.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X] {P : Kernel Θ X} {H₀ : Set Θ}
  {Λ : Measure Θ} {α : ℝ} {φ : X → ℝ}

/-- The power of a test of level `α` on `H₀` lies in `[0, α]` for almost every parameter of a
prior carried by `H₀`. -/
private theorem HasTestLevel.ae_mem_Icc (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    (hΛ : Λ H₀ᶜ = 0) : ∀ᵐ θ ∂Λ, ∫ x, φ x ∂P θ ∈ Icc 0 α := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hΛ] with θ hθ
  exact ⟨integral_nonneg hφ.isStatisticalTest.nonneg,
    (testPower_def _ φ θ).symm.trans_le (hφ.testPower_le (not_notMem.1 hθ))⟩

/-- **A level on the null set is a level under the mixture**: a test of level `α` on `H₀` has
level `α` under the mixture `P ∘ₘ Λ` of a probability prior `Λ` carried by `H₀`. -/
theorem HasTestLevel.integral_comp_le (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    [IsProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) : ∫ x, φ x ∂(P ∘ₘ Λ) ≤ α := by
  have h := hφ.ae_mem_Icc hΛ
  by_cases hint : Integrable φ (P ∘ₘ Λ)
  · rw [Measure.integral_bind P.aemeasurable hint]
    calc ∫ θ, ∫ x, φ x ∂P θ ∂Λ ≤ ∫ _, α ∂Λ :=
          integral_mono_of_nonneg (h.mono fun _ h ↦ h.1) (integrable_const α)
            (h.mono fun _ h ↦ h.2)
      _ = α := by simp
  · -- the junk value `0`; the level is nonnegative since `Λ`-almost every parameter is null
    obtain ⟨θ, hθ⟩ := h.exists
    rw [integral_undef hint]
    exact hθ.1.trans hθ.2

/-- **Least favorable mixtures, sufficiency** (Pfanzagl, Prop. 4.4.2): let `Λ` be a probability
prior carried by the null set `H₀`. A test `φ` that is most powerful at level `α` for the simple
null `P ∘ₘ Λ` against `Q` is at least as powerful against `Q` as every test of level `α` on the
composite null `H₀`. -/
theorem most_powerful_of_mixture_null (P : Kernel Θ X) (H₀ : Set Θ) (Λ : Measure Θ)
    [IsProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (Q : Measure X) (α : ℝ) (φ : X → ℝ)
    (hmp : ∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂(P ∘ₘ Λ) ≤ α → ∫ x, ψ x ∂Q ≤ ∫ x, φ x ∂Q) :
    ∀ ψ, HasTestLevel (fun θ ↦ P θ) H₀ α ψ → ∫ x, ψ x ∂Q ≤ ∫ x, φ x ∂Q :=
  fun ψ hψ ↦ hmp ψ hψ.isStatisticalTest (hψ.integral_comp_le hΛ)

/-- **Least favorable priors concentrate where the power attains the level** (Pfanzagl,
Prop. 4.4.2): if a test `φ` has level `α` on the null set `H₀` and size `α` under the mixture
`P ∘ₘ Λ` of a prior `Λ` carried by `H₀`, then its power is `α` for `Λ`-almost every parameter.
The prior may also be the zero measure, where the statement is empty. -/
theorem HasTestLevel.ae_testPower_eq (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ)
    [IsZeroOrProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (hsize : ∫ x, φ x ∂(P ∘ₘ Λ) = α) :
    ∀ᵐ θ ∂Λ, testPower (fun θ ↦ P θ) φ θ = α := by
  rcases eq_zero_or_isProbabilityMeasure Λ with rfl | _
  · simp
  have h := hφ.ae_mem_Icc hΛ
  simp only [testPower_def]
  by_cases hint : Integrable φ (P ∘ₘ Λ) ∧ Integrable (fun θ ↦ ∫ x, φ x ∂P θ) Λ
  · -- the nonnegative function `α - testPower` has integral `0`
    rw [Measure.integral_bind P.aemeasurable hint.1] at hsize
    have h0 : ∫ θ, (α - ∫ x, φ x ∂P θ) ∂Λ = 0 := by
      rw [integral_sub (integrable_const α) hint.2, integral_const, probReal_univ, one_smul]
      exact sub_eq_zero.2 hsize.symm
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ h ↦ sub_nonneg.2 h.2)
      ((integrable_const α).sub hint.2)).1 h0] with θ hθ
    exact (sub_eq_zero.1 hθ).symm
  · -- a junk integral `0` forces `α = 0`, and the power is squeezed between `0` and `α`
    have hα : α = 0 := by
      rw [← hsize]
      by_cases h₁ : Integrable φ (P ∘ₘ Λ)
      · rw [Measure.integral_bind P.aemeasurable h₁]
        exact integral_undef fun h₂ ↦ hint ⟨h₁, h₂⟩
      · exact integral_undef h₁
    filter_upwards [h] with θ hθ
    exact le_antisymm hθ.2 (hα ▸ hθ.1)

/-- **Least favorable mixtures, concentration** (Pfanzagl, Prop. 4.4.2): if a test `φ` has level
`α` on the null set `H₀` and size `α` under the mixture `P ∘ₘ Λ` of a prior `Λ` carried by `H₀`,
then its power is `α` for `Λ`-almost every parameter, and for every probability prior `Λ'`
carried by `H₀`, a most powerful level-`α` test `φ'` for `P ∘ₘ Λ'` against `Q` is at least as
powerful against `Q` as `φ`. When `φ` is also most powerful for `P ∘ₘ Λ`, the second part says
that `Λ` is least favorable. -/
theorem ae_testPower_eq_of_most_powerful_mixture (P : Kernel Θ X) (H₀ : Set Θ) (Λ : Measure Θ)
    [IsZeroOrProbabilityMeasure Λ] (hΛ : Λ H₀ᶜ = 0) (Q : Measure X) (α : ℝ) (φ : X → ℝ)
    (hφ : HasTestLevel (fun θ ↦ P θ) H₀ α φ) (hsize : ∫ x, φ x ∂(P ∘ₘ Λ) = α) :
    (∀ᵐ θ ∂Λ, testPower (fun θ ↦ P θ) φ θ = α) ∧
      ∀ Λ' : ProbabilityMeasure Θ, (Λ' : Measure Θ) H₀ᶜ = 0 → ∀ φ', IsStatisticalTest φ' →
        ∫ x, φ' x ∂(P ∘ₘ (Λ' : Measure Θ)) ≤ α →
        (∀ ψ, IsStatisticalTest ψ → ∫ x, ψ x ∂(P ∘ₘ (Λ' : Measure Θ)) ≤ α →
          ∫ x, ψ x ∂Q ≤ ∫ x, φ' x ∂Q) →
        ∫ x, φ x ∂Q ≤ ∫ x, φ' x ∂Q :=
  ⟨hφ.ae_testPower_eq hΛ hsize, fun _ hΛ' _ _ _ hmp' ↦
    hmp' φ hφ.isStatisticalTest (hφ.integral_comp_le hΛ')⟩

end TauCeti

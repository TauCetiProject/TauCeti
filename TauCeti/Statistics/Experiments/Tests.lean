/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Randomized tests and their power

A randomized test on an observation space `X` is a measurable function `φ : X → [0, 1]`, the
probability of rejecting the null hypothesis at the observation `x`. For a family of laws
`P : Θ → Measure X`, its power function is `θ ↦ ∫ φ dP θ`. A test has level `α` on the null
hypothesis `H₀` when its power is at most `α` at every `θ ∈ H₀`; this is stated pointwise, so no
supremum over a possibly empty `H₀` is taken. A test is similar of size `α` on `B` when its power
is `α` on `B`. Uniformly most powerful tests maximize the power on the alternative `H₁` among all
level-`α` tests; uniformly most powerful unbiased tests do so among the unbiased level-`α` tests,
those with power at least `α` on `H₁`.

The one-sided threshold test rejects when a statistic exceeds a constant, the two-sided
interval test rejects inside an interval, and the two-tail test rejects outside an interval,
each with randomization at the endpoints.

## Main definitions

* `TauCeti.IsStatisticalTest φ`: `φ` is a measurable `[0, 1]`-valued function.
* `TauCeti.testPower P φ θ`: the power `∫ φ dP θ`.
* `TauCeti.HasTestLevel P H₀ α φ`: `φ` is a test of level `α` on `H₀`.
* `TauCeti.IsSimilarTest P B α φ`: `φ` is a test of power `α` at every `θ ∈ B`.
* `TauCeti.IsUniformlyMostPowerfulTest P H₀ H₁ α φ`,
  `TauCeti.IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ`: optimal tests.
* `TauCeti.thresholdTest T c γ`, `TauCeti.intervalTest t c₁ c₂ γ₁ γ₂`,
  `TauCeti.twoTailTest t c₁ c₂ γ₁ γ₂`: the one-sided, interval, and two-tail randomized tests.

The predicates are not exposed: each has a characteristic lemma (`isStatisticalTest_iff`,
`hasTestLevel_iff`, ...), a constructor `mk` and accessors such as `HasTestLevel.testPower_le`,
`IsSimilarTest.testPower_eq` and `IsUniformlyMostPowerfulUnbiasedTest.le_testPower`. The
threshold, interval, and two-tail tests are evaluated by `simp` lemmas such as
`thresholdTest_of_lt`, `intervalTest_left`, and `twoTailTest_of_lt_or_gt`.

## Main results

* `TauCeti.IsStatisticalTest.const`, `TauCeti.IsStatisticalTest.one_sub`: constants in `[0, 1]`
  and complements of tests are tests.
* `TauCeti.IsStatisticalTest.integrable`, `TauCeti.IsStatisticalTest.integrable_mul`,
  `TauCeti.IsStatisticalTest.integrable_sub_mul`,
  `TauCeti.IsStatisticalTest.integral_sub_mul_eq`: a test is integrable for every finite
  measure, as are its products and test-difference products with an integrable function.
* `TauCeti.IsStatisticalTest.integral_mem_Icc`: the integral of a test under a probability
  measure lies in `[0, 1]`.
* `TauCeti.isStatisticalTest_indicator_one_iff`, `TauCeti.testPower_indicator_one`: the
  nonrandomized test rejecting on `s` is a test iff `s` is measurable, and its power at `θ` is
  the probability of `s` under `P θ`.
* `TauCeti.isStatisticalTest_toReal_kernel_apply`: a Markov (or zero) kernel `ψ` gives the
  randomized test `x ↦ ψ x s` for every measurable set `s`.
* `TauCeti.IsUniformlyMostPowerfulTest.hasTestLevel`,
  `TauCeti.IsUniformlyMostPowerfulUnbiasedTest.hasTestLevel`: optimal tests have the level.
* `TauCeti.IsSimilarTest.hasTestLevel`, `TauCeti.isSimilarTest_const`: a similar test has the
  level, and a constant in `[0, 1]` is similar of its own size under probability laws.
* `TauCeti.measurable_thresholdTest`, `TauCeti.thresholdTest_mem_Icc`,
  `TauCeti.isStatisticalTest_thresholdTest`, `TauCeti.isStatisticalTest_intervalTest`,
  `TauCeti.isStatisticalTest_twoTailTest`: threshold, interval, and two-tail tests in measurable
  statistics (with measurable cutoffs and randomizations for the two-sided tests) are tests.
* `TauCeti.integral_thresholdTest`: the integral `P(T > c) + γ P(T = c)` of a threshold test, when
  the two events have finite measure and are null-measurable.

## References

* M. J. Schervish, *Theory of Statistics*, Springer (1995), Definitions 4.4, 4.34 and 4.91.

The definitions and lemmas are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Inference/Basic.lean`,
`CKSD/Inference/Model.lean`, `CKSD/Inference/Testing.lean` and
`CKSD/Inference/NeymanPearson.lean`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {Θ X : Type*} [MeasurableSpace X]

/-- A **randomized test**: a measurable function `φ : X → [0, 1]`, the probability of rejecting
the null hypothesis at each observation. -/
def IsStatisticalTest (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x ∈ Icc 0 1

/-- The **power function** `θ ↦ ∫ φ dP θ` of a test `φ` in the family `P`. -/
def testPower (P : Θ → Measure X) (φ : X → ℝ) (θ : Θ) : ℝ := ∫ x, φ x ∂P θ

theorem testPower_def (P : Θ → Measure X) (φ : X → ℝ) (θ : Θ) :
    testPower P φ θ = ∫ x, φ x ∂P θ := (rfl)

/-- `φ` is a test of **level** `α` for the null hypothesis `H₀`: its power is at most `α` at every
`θ ∈ H₀`. This is stated pointwise, so that no supremum over a possibly empty `H₀` is taken. -/
def HasTestLevel (P : Θ → Measure X) (H₀ : Set Θ) (α : ℝ) (φ : X → ℝ) : Prop :=
  IsStatisticalTest φ ∧ ∀ θ ∈ H₀, testPower P φ θ ≤ α

/-- `φ` is a test **similar** of size `α` on `B`: its power is `α` at every `θ ∈ B`. -/
def IsSimilarTest (P : Θ → Measure X) (B : Set Θ) (α : ℝ) (φ : X → ℝ) : Prop :=
  IsStatisticalTest φ ∧ ∀ θ ∈ B, testPower P φ θ = α

/-- `φ` is a **uniformly most powerful** test of level `α` for `H₀` against `H₁`: it has level `α`
and at every `θ ∈ H₁` its power is at least that of every test of level `α`. -/
def IsUniformlyMostPowerfulTest (P : Θ → Measure X) (H₀ H₁ : Set Θ) (α : ℝ) (φ : X → ℝ) :
    Prop :=
  HasTestLevel P H₀ α φ ∧ ∀ ψ, HasTestLevel P H₀ α ψ → ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ

/-- `φ` is a **uniformly most powerful unbiased** test of level `α` for `H₀` against `H₁`: it has
level `α`, power at least `α` on `H₁`, and at every `θ ∈ H₁` power at least that of every test of
level `α` with power at least `α` on `H₁`. -/
def IsUniformlyMostPowerfulUnbiasedTest (P : Θ → Measure X) (H₀ H₁ : Set Θ) (α : ℝ)
    (φ : X → ℝ) : Prop :=
  HasTestLevel P H₀ α φ ∧ (∀ θ ∈ H₁, α ≤ testPower P φ θ) ∧
    ∀ ψ, HasTestLevel P H₀ α ψ → (∀ θ ∈ H₁, α ≤ testPower P ψ θ) →
      ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ

section API

variable {P : Θ → Measure X} {H₀ H₁ B : Set Θ} {α : ℝ} {φ ψ : X → ℝ} {θ : Θ}

theorem isStatisticalTest_iff : IsStatisticalTest φ ↔ Measurable φ ∧ ∀ x, φ x ∈ Icc 0 1 :=
  Iff.rfl

namespace IsStatisticalTest

theorem mk (hm : Measurable φ) (h : ∀ x, φ x ∈ Icc 0 1) : IsStatisticalTest φ := ⟨hm, h⟩

theorem measurable (hφ : IsStatisticalTest φ) : Measurable φ := hφ.1

theorem mem_Icc (hφ : IsStatisticalTest φ) (x : X) : φ x ∈ Icc 0 1 := hφ.2 x

theorem nonneg (hφ : IsStatisticalTest φ) (x : X) : 0 ≤ φ x := (hφ.mem_Icc x).1

theorem le_one (hφ : IsStatisticalTest φ) (x : X) : φ x ≤ 1 := (hφ.mem_Icc x).2

theorem abs_le_one (hφ : IsStatisticalTest φ) (x : X) : |φ x| ≤ 1 :=
  abs_le.2 ⟨by linarith [hφ.nonneg x], hφ.le_one x⟩

/-- A constant in `[0, 1]` is a test. -/
theorem const {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : IsStatisticalTest fun _ : X ↦ c :=
  .mk measurable_const fun _ ↦ hc

/-- The complement `1 - φ` of a test is a test. -/
theorem one_sub (hφ : IsStatisticalTest φ) : IsStatisticalTest fun x ↦ 1 - φ x :=
  .mk (measurable_const.sub hφ.measurable) fun x ↦
    ⟨by linarith [hφ.le_one x], by linarith [hφ.nonneg x]⟩

/-- A test is integrable for every finite measure. -/
theorem integrable (hφ : IsStatisticalTest φ) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable φ μ :=
  Integrable.of_bound hφ.measurable.aestronglyMeasurable 1 (ae_of_all _ hφ.abs_le_one)

/-- The product of a test with an integrable function is integrable. -/
theorem integrable_mul (hφ : IsStatisticalTest φ) {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : Integrable (fun x ↦ φ x * f x) μ :=
  hf.bdd_mul hφ.measurable.aestronglyMeasurable (ae_of_all _ hφ.abs_le_one)

/-- The product of the difference `φ - ψ` of two tests with an integrable function is
integrable. -/
theorem integrable_sub_mul (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ (φ x - ψ x) * f x) μ := by
  have h : (fun x ↦ (φ x - ψ x) * f x) = (fun x ↦ φ x * f x) - fun x ↦ ψ x * f x :=
    funext fun x ↦ sub_mul _ _ _
  rw [h]
  exact (hφ.integrable_mul hf).sub (hψ.integrable_mul hf)

/-- The integral of `(φ - ψ) * f` splits as `∫ φ * f - ∫ ψ * f` for tests `φ`, `ψ` and
integrable `f`. -/
theorem integral_sub_mul_eq (hφ : IsStatisticalTest φ) (hψ : IsStatisticalTest ψ)
    (μ : Measure X) {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, (φ x - ψ x) * f x ∂μ = ∫ x, φ x * f x ∂μ - ∫ x, ψ x * f x ∂μ := by
  simp_rw [sub_mul]
  exact integral_sub (hφ.integrable_mul hf) (hψ.integrable_mul hf)

/-- The integral of a test under a probability measure, or the zero measure, lies in `[0, 1]`. -/
theorem integral_mem_Icc (hφ : IsStatisticalTest φ) (μ : Measure X)
    [IsZeroOrProbabilityMeasure μ] : ∫ x, φ x ∂μ ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg hφ.nonneg, (integral_mono (hφ.integrable μ) (integrable_const 1)
    hφ.le_one).trans (by simp)⟩

/-- The integral of the complementary test `1 - φ` under a probability measure. -/
theorem integral_one_sub (hφ : IsStatisticalTest φ) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∫ x, (1 - φ x) ∂μ = 1 - ∫ x, φ x ∂μ := by
  rw [integral_sub (integrable_const 1) (hφ.integrable μ)]
  simp

end IsStatisticalTest

/-- The nonrandomized test `s.indicator 1`, rejecting exactly on `s`, is a test iff its rejection
region `s` is measurable. -/
@[simp]
theorem isStatisticalTest_indicator_one_iff {s : Set X} :
    IsStatisticalTest (s.indicator (1 : X → ℝ)) ↔ MeasurableSet s := by
  rw [isStatisticalTest_iff, Pi.one_def, measurable_indicator_const_iff]
  exact and_iff_left_of_imp fun _ x ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) x,
    indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) x⟩

/-- The power at `θ` of the nonrandomized test with measurable rejection region `s` is the
probability `(P θ).real s` of rejecting. -/
@[simp]
theorem testPower_indicator_one {s : Set X} (hs : MeasurableSet s) :
    testPower P (s.indicator 1) θ = (P θ).real s := by
  rw [testPower_def, integral_indicator_one hs]

open ProbabilityTheory in
/-- A Markov kernel `ψ`, or the zero kernel, gives the randomized test `x ↦ ψ x s` for every
measurable set `s`. -/
theorem isStatisticalTest_toReal_kernel_apply {Y : Type*} [MeasurableSpace Y] {ψ : Kernel X Y}
    [IsZeroOrMarkovKernel ψ] {s : Set Y} (hs : MeasurableSet s) :
    IsStatisticalTest fun x ↦ (ψ x s).toReal :=
  .mk (ψ.measurable_coe hs).ennreal_toReal fun x ↦
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])⟩

/-! ### Tests of a given level -/

theorem hasTestLevel_iff :
    HasTestLevel P H₀ α φ ↔ IsStatisticalTest φ ∧ ∀ θ ∈ H₀, testPower P φ θ ≤ α :=
  Iff.rfl

theorem HasTestLevel.mk (hφ : IsStatisticalTest φ) (h : ∀ θ ∈ H₀, testPower P φ θ ≤ α) :
    HasTestLevel P H₀ α φ :=
  ⟨hφ, h⟩

theorem HasTestLevel.isStatisticalTest (h : HasTestLevel P H₀ α φ) : IsStatisticalTest φ :=
  h.1

theorem HasTestLevel.testPower_le (h : HasTestLevel P H₀ α φ) (hθ : θ ∈ H₀) :
    testPower P φ θ ≤ α :=
  h.2 θ hθ

/-! ### Similar tests -/

theorem isSimilarTest_iff :
    IsSimilarTest P B α φ ↔ IsStatisticalTest φ ∧ ∀ θ ∈ B, testPower P φ θ = α :=
  Iff.rfl

theorem IsSimilarTest.mk (hφ : IsStatisticalTest φ) (h : ∀ θ ∈ B, testPower P φ θ = α) :
    IsSimilarTest P B α φ :=
  ⟨hφ, h⟩

theorem IsSimilarTest.isStatisticalTest (h : IsSimilarTest P B α φ) : IsStatisticalTest φ :=
  h.1

theorem IsSimilarTest.testPower_eq (h : IsSimilarTest P B α φ) (hθ : θ ∈ B) :
    testPower P φ θ = α :=
  h.2 θ hθ

/-- A test similar of size `α` on `B` has level `α` for the null hypothesis `B`. -/
theorem IsSimilarTest.hasTestLevel (h : IsSimilarTest P B α φ) : HasTestLevel P B α φ :=
  .mk h.isStatisticalTest fun _ hθ ↦ (h.testPower_eq hθ).le

/-- A constant test `c ∈ [0, 1]` is similar of size `c` on every set `B` of parameters whose
laws are probability measures. -/
theorem isSimilarTest_const (hP : ∀ θ ∈ B, IsProbabilityMeasure (P θ)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : IsSimilarTest P B c fun _ ↦ c :=
  .mk (.const hc) fun θ hθ ↦ by
    have := hP θ hθ
    simp [testPower_def]

/-! ### Uniformly most powerful tests -/

theorem isUniformlyMostPowerfulTest_iff : IsUniformlyMostPowerfulTest P H₀ H₁ α φ ↔
    HasTestLevel P H₀ α φ ∧
      ∀ ψ, HasTestLevel P H₀ α ψ → ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ :=
  Iff.rfl

theorem IsUniformlyMostPowerfulTest.mk (hφ : HasTestLevel P H₀ α φ)
    (h : ∀ ψ, HasTestLevel P H₀ α ψ → ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ) :
    IsUniformlyMostPowerfulTest P H₀ H₁ α φ :=
  ⟨hφ, h⟩

/-- A uniformly most powerful test of level `α` has level `α`. -/
theorem IsUniformlyMostPowerfulTest.hasTestLevel (h : IsUniformlyMostPowerfulTest P H₀ H₁ α φ) :
    HasTestLevel P H₀ α φ :=
  h.1

/-- At every alternative, a uniformly most powerful test is at least as powerful as every test
of the same level. -/
theorem IsUniformlyMostPowerfulTest.testPower_le (h : IsUniformlyMostPowerfulTest P H₀ H₁ α φ)
    (hψ : HasTestLevel P H₀ α ψ) (hθ : θ ∈ H₁) : testPower P ψ θ ≤ testPower P φ θ :=
  h.2 ψ hψ θ hθ

theorem isUniformlyMostPowerfulUnbiasedTest_iff :
    IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ ↔
      HasTestLevel P H₀ α φ ∧ (∀ θ ∈ H₁, α ≤ testPower P φ θ) ∧
        ∀ ψ, HasTestLevel P H₀ α ψ → (∀ θ ∈ H₁, α ≤ testPower P ψ θ) →
          ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ :=
  Iff.rfl

theorem IsUniformlyMostPowerfulUnbiasedTest.mk (hφ : HasTestLevel P H₀ α φ)
    (hu : ∀ θ ∈ H₁, α ≤ testPower P φ θ)
    (h : ∀ ψ, HasTestLevel P H₀ α ψ → (∀ θ ∈ H₁, α ≤ testPower P ψ θ) →
      ∀ θ ∈ H₁, testPower P ψ θ ≤ testPower P φ θ) :
    IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ :=
  ⟨hφ, hu, h⟩

/-- A uniformly most powerful unbiased test of level `α` has level `α`. -/
theorem IsUniformlyMostPowerfulUnbiasedTest.hasTestLevel
    (h : IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ) : HasTestLevel P H₀ α φ :=
  h.1

/-- A uniformly most powerful unbiased test is unbiased: its power is at least `α` on `H₁`. -/
theorem IsUniformlyMostPowerfulUnbiasedTest.le_testPower
    (h : IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ) (hθ : θ ∈ H₁) :
    α ≤ testPower P φ θ :=
  h.2.1 θ hθ

/-- At every alternative, a uniformly most powerful unbiased test is at least as powerful as
every unbiased test of the same level. -/
theorem IsUniformlyMostPowerfulUnbiasedTest.testPower_le
    (h : IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ) (hψ : HasTestLevel P H₀ α ψ)
    (hψu : ∀ θ ∈ H₁, α ≤ testPower P ψ θ) (hθ : θ ∈ H₁) : testPower P ψ θ ≤ testPower P φ θ :=
  h.2.2 ψ hψ hψu θ hθ

/-- If a test is uniformly most powerful unbiased after pulling back the experiment and both
hypotheses along a surjective parameter map, it is so in the original experiment. -/
theorem IsUniformlyMostPowerfulUnbiasedTest.of_comp_surjective {Θ' : Type*} {f : Θ' → Θ}
    (h : IsUniformlyMostPowerfulUnbiasedTest (P ∘ f) (f ⁻¹' H₀) (f ⁻¹' H₁) α φ)
    (hf : Function.Surjective f) : IsUniformlyMostPowerfulUnbiasedTest P H₀ H₁ α φ := by
  simpa only [isUniformlyMostPowerfulUnbiasedTest_iff, hasTestLevel_iff, hf.forall,
    Set.mem_preimage, testPower_def, Function.comp_apply] using h

end API

section ThresholdTest

variable {α : Type*} [LinearOrder α]

/-- The one-sided **threshold test** in a statistic `T`: reject when `c < T x`, reject with
probability `γ` when `T x = c`, and accept otherwise. -/
def thresholdTest (T : X → α) (c : α) (γ : ℝ) (x : X) : ℝ :=
  if c < T x then 1 else if T x = c then γ else 0

omit [MeasurableSpace X] in
theorem thresholdTest_apply (T : X → α) (c : α) (γ : ℝ) (x : X) :
    thresholdTest T c γ x = if c < T x then 1 else if T x = c then γ else 0 := (rfl)

omit [MeasurableSpace X] in
@[simp]
theorem thresholdTest_of_lt {T : X → α} {c : α} {x : X} (h : c < T x) (γ : ℝ) :
    thresholdTest T c γ x = 1 := by
  simp [thresholdTest_apply, h]

omit [MeasurableSpace X] in
@[simp]
theorem thresholdTest_of_eq {T : X → α} {c : α} {x : X} (h : T x = c) (γ : ℝ) :
    thresholdTest T c γ x = γ := by
  simp [thresholdTest_apply, h]

omit [MeasurableSpace X] in
@[simp]
theorem thresholdTest_of_gt {T : X → α} {c : α} {x : X} (h : T x < c) (γ : ℝ) :
    thresholdTest T c γ x = 0 := by
  simp [thresholdTest_apply, h.not_gt, h.ne]

omit [MeasurableSpace X] in
/-- A threshold test with randomization `γ ∈ [0, 1]` takes values in `[0, 1]`. -/
theorem thresholdTest_mem_Icc {T : X → α} {c : α} {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) (x : X) :
    thresholdTest T c γ x ∈ Icc (0 : ℝ) 1 := by
  rcases lt_trichotomy (T x) c with h | h | h <;> simp [h, hγ]

/-- A threshold test in a measurable statistic is measurable for every boundary weight `γ`. -/
@[fun_prop]
theorem measurable_thresholdTest [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {T : X → α} (hT : Measurable T) (c : α)
    (γ : ℝ) : Measurable (thresholdTest T c γ) := by
  simp_rw [funext (thresholdTest_apply T c γ)]
  exact Measurable.ite (hT measurableSet_Ioi) measurable_const
    (Measurable.ite (hT (measurableSet_singleton c)) measurable_const measurable_const)

/-- A threshold test in a measurable statistic, with randomization `γ ∈ [0, 1]`, is a test. -/
theorem isStatisticalTest_thresholdTest [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {T : X → α} (hT : Measurable T) (c : α)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) : IsStatisticalTest (thresholdTest T c γ) :=
  .mk (measurable_thresholdTest hT c γ) (thresholdTest_mem_Icc hγ)

/-- **The integral of a threshold test.** For a measure `P` under which the rejection region
`{T > c}` and the boundary `{T = c}` are null-measurable sets of finite measure, the integral of
`thresholdTest T c γ` is `P(T > c) + γ P(T = c)`. When `α` carries a measurable structure in
which `Ioi c` and `{c}` are measurable (such as the Borel σ-algebra of an order-closed topology),
an almost everywhere measurable `T` and a finite `P` satisfy these hypotheses. When moreover `P`
is a probability law, `T` is measurable and `γ ∈ [0, 1]`, the threshold test is a test
(`TauCeti.isStatisticalTest_thresholdTest`) and this integral is its rejection probability under
`P`. -/
@[simp]
theorem integral_thresholdTest {P : Measure X} {T : X → α} {c : α}
    (hs : NullMeasurableSet (T ⁻¹' Ioi c) P) (ht : NullMeasurableSet (T ⁻¹' {c}) P)
    (hs' : P (T ⁻¹' Ioi c) ≠ ⊤) (ht' : P (T ⁻¹' {c}) ≠ ⊤) (γ : ℝ) :
    ∫ x, thresholdTest T c γ x ∂P = P.real (T ⁻¹' Ioi c) + γ * P.real (T ⁻¹' {c}) := by
  -- The test is the indicator of the rejection region plus `γ` times that of the boundary.
  have hsplit (x : X) : thresholdTest T c γ x =
      (T ⁻¹' Ioi c).indicator (fun _ ↦ (1 : ℝ)) x + (T ⁻¹' {c}).indicator (fun _ ↦ γ) x := by
    rcases lt_trichotomy (T x) c with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.ne']
  have hi₁ : Integrable ((T ⁻¹' Ioi c).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_indicator_iff₀ hs).2 (integrableOn_const hs')
  have hi₂ : Integrable ((T ⁻¹' {c}).indicator fun _ ↦ γ) P :=
    (integrable_indicator_iff₀ ht).2 (integrableOn_const ht')
  calc ∫ x, thresholdTest T c γ x ∂P
      = ∫ x, (T ⁻¹' Ioi c).indicator (fun _ ↦ (1 : ℝ)) x ∂P +
          ∫ x, (T ⁻¹' {c}).indicator (fun _ ↦ γ) x ∂P := by
        simp_rw [hsplit]
        exact integral_add hi₁ hi₂
    _ = P.real (T ⁻¹' Ioi c) + γ * P.real (T ⁻¹' {c}) := by
        simp [integral_indicator₀ hs, integral_indicator₀ ht, mul_comm]

end ThresholdTest

/-- The two-sided **interval test** in a real statistic value `t`: reject when `c₁ < t < c₂`,
reject with probability `γ₁` at `t = c₁` and `γ₂` at `t = c₂`, and accept otherwise. For
`c₁ = c₂` the open interval is empty and the value at `c₁` is `γ₁`. -/
def intervalTest (t c₁ c₂ γ₁ γ₂ : ℝ) : ℝ :=
  if c₁ < t ∧ t < c₂ then 1 else if t = c₁ then γ₁ else if t = c₂ then γ₂ else 0

theorem intervalTest_def (t c₁ c₂ γ₁ γ₂ : ℝ) : intervalTest t c₁ c₂ γ₁ γ₂ =
    if c₁ < t ∧ t < c₂ then 1 else if t = c₁ then γ₁ else if t = c₂ then γ₂ else 0 := (rfl)

@[simp]
theorem intervalTest_of_mem_Ioo {t c₁ c₂ : ℝ} (h : t ∈ Ioo c₁ c₂) (γ₁ γ₂ : ℝ) :
    intervalTest t c₁ c₂ γ₁ γ₂ = 1 := by
  simp_all [intervalTest_def]

/-- At the left endpoint the interval test takes the value `γ₁`, also when `c₁ = c₂`. -/
@[simp]
theorem intervalTest_left (c₁ c₂ γ₁ γ₂ : ℝ) : intervalTest c₁ c₁ c₂ γ₁ γ₂ = γ₁ := by
  simp [intervalTest_def]

@[simp]
theorem intervalTest_right_of_ne {c₁ c₂ : ℝ} (h : c₂ ≠ c₁) (γ₁ γ₂ : ℝ) :
    intervalTest c₂ c₁ c₂ γ₁ γ₂ = γ₂ := by
  simp [intervalTest_def, h]

@[simp]
theorem intervalTest_of_notMem_Ioo {t c₁ c₂ : ℝ} (h : t ∉ Ioo c₁ c₂) (h₁ : t ≠ c₁)
    (h₂ : t ≠ c₂) (γ₁ γ₂ : ℝ) : intervalTest t c₁ c₂ γ₁ γ₂ = 0 := by
  simp_all [intervalTest_def]

/-- An interval test in a measurable real statistic with measurable cutoffs and randomizations in
`[0, 1]` is a test. -/
theorem isStatisticalTest_intervalTest {T c₁ c₂ γ₁ γ₂ : X → ℝ} (hT : Measurable T)
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) (hγ₁m : Measurable γ₁) (hγ₂m : Measurable γ₂)
    (hγ₁ : ∀ x, γ₁ x ∈ Icc (0 : ℝ) 1) (hγ₂ : ∀ x, γ₂ x ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest fun x ↦ intervalTest (T x) (c₁ x) (c₂ x) (γ₁ x) (γ₂ x) := by
  refine .mk ?_ fun x ↦ ?_
  · simp_rw [intervalTest_def]
    exact Measurable.ite ((measurableSet_lt hc₁ hT).inter (measurableSet_lt hT hc₂))
      measurable_const (Measurable.ite (measurableSet_eq_fun hT hc₁) hγ₁m
        (Measurable.ite (measurableSet_eq_fun hT hc₂) hγ₂m measurable_const))
  · simp only [intervalTest_def]
    split_ifs
    exacts [⟨zero_le_one, le_rfl⟩, hγ₁ x, hγ₂ x, ⟨le_rfl, zero_le_one⟩]

/-- The two-sided **two-tail test** in a real statistic value `t`: for `c₁ ≤ c₂`, the complement
`1 - intervalTest t c₁ c₂ (1 - γ₁) (1 - γ₂)` (rejecting when `t < c₁` or `c₂ < t`, accepting when
`c₁ < t < c₂`, and randomizing with `γ₁` at `c₁` and `γ₂` at `c₂`); for `c₂ < c₁`, identically
`1`. -/
def twoTailTest (t c₁ c₂ γ₁ γ₂ : ℝ) : ℝ :=
  if c₁ ≤ c₂ then 1 - intervalTest t c₁ c₂ (1 - γ₁) (1 - γ₂) else 1

theorem twoTailTest_def (t c₁ c₂ γ₁ γ₂ : ℝ) : twoTailTest t c₁ c₂ γ₁ γ₂ =
    if c₁ ≤ c₂ then 1 - intervalTest t c₁ c₂ (1 - γ₁) (1 - γ₂) else 1 := (rfl)

@[simp]
theorem twoTailTest_of_lt_or_gt {t c₁ c₂ : ℝ} (h : t < c₁ ∨ c₂ < t) (γ₁ γ₂ : ℝ) :
    twoTailTest t c₁ c₂ γ₁ γ₂ = 1 := by
  rw [twoTailTest_def]
  split_ifs with hc
  · have hnot : t ∉ Ioo c₁ c₂ := fun ht ↦ h.elim ht.1.not_gt ht.2.not_gt
    have h₁ : t ≠ c₁ := h.elim ne_of_lt fun h₂ ↦ (hc.trans_lt h₂).ne'
    have h₂ : t ≠ c₂ := h.elim (fun h₁ ↦ (h₁.trans_le hc).ne) ne_of_gt
    simp [intervalTest_of_notMem_Ioo hnot h₁ h₂]
  · rfl

@[simp]
theorem twoTailTest_of_mem_Ioo {t c₁ c₂ : ℝ} (h : t ∈ Ioo c₁ c₂) (γ₁ γ₂ : ℝ) :
    twoTailTest t c₁ c₂ γ₁ γ₂ = 0 := by
  simp [twoTailTest_def, (h.1.trans h.2).le, intervalTest_of_mem_Ioo h]

/-- At the left endpoint, when `c₁ ≤ c₂`, the two-tail test takes the value `γ₁` (including when
`c₁ = c₂`). -/
@[simp]
theorem twoTailTest_left_of_le {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) (γ₁ γ₂ : ℝ) :
    twoTailTest c₁ c₁ c₂ γ₁ γ₂ = γ₁ := by
  simp [twoTailTest_def, h]

@[simp]
theorem twoTailTest_right_of_lt {c₁ c₂ : ℝ} (h : c₁ < c₂) (γ₁ γ₂ : ℝ) :
    twoTailTest c₂ c₁ c₂ γ₁ γ₂ = γ₂ := by
  simp [twoTailTest_def, h.le, h.ne']

@[simp]
theorem twoTailTest_of_right_lt_left {c₁ c₂ : ℝ} (h : c₂ < c₁) (t γ₁ γ₂ : ℝ) :
    twoTailTest t c₁ c₂ γ₁ γ₂ = 1 := by
  simp [twoTailTest_def, h.not_ge]

/-- A two-tail test in a measurable real statistic with measurable cutoffs and randomizations in
`[0, 1]` is a test. -/
theorem isStatisticalTest_twoTailTest {T c₁ c₂ γ₁ γ₂ : X → ℝ} (hT : Measurable T)
    (hc₁ : Measurable c₁) (hc₂ : Measurable c₂) (hγ₁m : Measurable γ₁) (hγ₂m : Measurable γ₂)
    (hγ₁ : ∀ x, γ₁ x ∈ Icc (0 : ℝ) 1) (hγ₂ : ∀ x, γ₂ x ∈ Icc (0 : ℝ) 1) :
    IsStatisticalTest fun x ↦ twoTailTest (T x) (c₁ x) (c₂ x) (γ₁ x) (γ₂ x) := by
  have hcomp : IsStatisticalTest fun x ↦
      1 - intervalTest (T x) (c₁ x) (c₂ x) (1 - γ₁ x) (1 - γ₂ x) :=
    (isStatisticalTest_intervalTest hT hc₁ hc₂ (measurable_const.sub hγ₁m)
      (measurable_const.sub hγ₂m)
      (fun x ↦ ⟨sub_nonneg.2 (hγ₁ x).2, sub_le_self _ (hγ₁ x).1⟩)
      (fun x ↦ ⟨sub_nonneg.2 (hγ₂ x).2, sub_le_self _ (hγ₂ x).1⟩)).one_sub
  refine .mk ?_ fun x ↦ ?_
  · simp_rw [twoTailTest_def]
    exact Measurable.ite (measurableSet_le hc₁ hc₂) hcomp.measurable measurable_const
  · rw [twoTailTest_def]
    split_ifs
    exacts [hcomp.mem_Icc x, ⟨zero_le_one, le_rfl⟩]

end TauCeti

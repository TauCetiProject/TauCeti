/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Function.ConditionalExpectation
public import TauCeti.Probability.Independence.Conditional

/-!
# Missingness at random

One full observation of a missing-data problem is a triple `w = (r, x, y) : Bool × X × ℝ`: a
covariate `x`, a real response `y`, and an indicator `r`, equal to `true` when the response is
observed. The observed part of `w` is `observe w = (r, x, if r then y else 0)`; the indicator is
kept, so the placeholder `0` of a missing response is never confused with an observed `0`.

A law `Q` of full observations is missing at random with propensity `π : X → ℝ` when `π` is
measurable with values in `[0, 1]` and `Q(R = 1, (X, Y) ∈ A) = ∫_{(X, Y) ∈ A} π(X) dQ` for every
measurable set `A` of covariate–response pairs (Little–Rubin, (6.51), p. 134, in set-function
form): the probability of observing the response depends on the covariate only.

## Main definitions

* `TauCeti.observe`: the observed part `(R, X, R Y)` of a full observation.
* `TauCeti.IsMissingAtRandom Q π`: `Q` is missing at random with propensity `π`.

## Main results

* `TauCeti.measurable_observe`: `observe` is measurable.
* `TauCeti.cond_map_observe`: conditioning on observation removes the observation map.
* `TauCeti.isMissingAtRandom_iff`: the defining conditions of missingness at random.
* `TauCeti.IsMissingAtRandom.integral_ite_eq`: under missingness at random,
  `E[1{R = 1} g(X, Y)] = E[π(X) g(X, Y)]`.
* `TauCeti.IsMissingAtRandom.toNNReal_smul_integral_cond_eq` and
  `TauCeti.IsMissingAtRandom.integrable_cond_iff`: transfer integrals and integrability of a
  function of `(X, Y)` with values in a real normed space from the conditional law given
  observation to the full law weighted by the propensity.
* `TauCeti.IsMissingAtRandom.measure_true_eq_setLIntegral`,
  `TauCeti.IsMissingAtRandom.measure_false_eq_setLIntegral`: under missingness at random,
  `Q(R = 1, (X, Y) ∈ A)` and `Q(R = 0, (X, Y) ∈ A)` are the integrals of `π(x)` and of `1 - π(x)`
  over `A` under the law of `(X, Y)`.
* `TauCeti.isMissingAtRandom_iff_condExp`: for a measurable propensity with values in `[0, 1]`,
  missingness at random is `P(R = 1 | X, Y) = π(X)` almost surely.
* `TauCeti.IsMissingAtRandom.condExp_comap_fst_snd_ae_eq`: under missingness at random, `π(X)` is
  also a version of `P(R = 1 | X)`.
* `TauCeti.IsMissingAtRandom.condIndepFun`: under missingness at random, `R` and `Y` are
  conditionally independent given `X`; `TauCeti.IsMissingAtRandom.condExp_and_condIndepFun`
  combines the last two.
* `TauCeti.isMissingAtRandom_of_indepFun`: data missing completely at random, with `R`
  independent of `(X, Y)`, are missing at random with the constant propensity `P(R = 1)`.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019.

The transfer lemma `IsMissingAtRandom.integral_ite_eq` is adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Asymptotics/CrossFitting/FoldBounds.lean`
(`integral_ite_observed_eq`, there stated on rectangles). The reduction of the indicator of an
event of `R` to an affine function of `1{R = 1}` follows `CKSD.condIndepFun_propensityScore` in
`CKSD/LinearModels/Causal/Efficiency.lean` of the same project.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace TauCeti

variable {X : Type*}

/-- The observed part `(R, X, R Y)` of a full observation `(R, X, Y)`: the response is replaced
by the placeholder `0` when it is missing. -/
def observe (w : Bool × X × ℝ) : Bool × X × ℝ :=
  (w.1, w.2.1, if w.1 then w.2.2 else 0)

/-- The defining formula of `observe`. -/
theorem observe_def (w : Bool × X × ℝ) : observe w = (w.1, w.2.1, if w.1 then w.2.2 else 0) := by
  rw [observe]

/-- An observed response is kept. -/
@[simp]
theorem observe_true (x : X) (y : ℝ) : observe (true, x, y) = (true, x, y) := by
  simp [observe_def]

/-- A missing response is replaced by the placeholder `0`. -/
@[simp]
theorem observe_false (x : X) (y : ℝ) : observe (false, x, y) = (false, x, 0) := by
  simp [observe_def]

variable [MeasurableSpace X]

/-- The observed part of a full observation is a measurable function of it. -/
@[fun_prop]
theorem measurable_observe : Measurable (observe : Bool × X × ℝ → Bool × X × ℝ) := by
  have hS : MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
    measurable_fst (measurableSet_singleton true)
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (Measurable.ite hS (measurable_snd.comp measurable_snd) measurable_const))

private theorem measurableSet_fst_eq_true :
    MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
  measurable_fst (measurableSet_singleton true)

/-- The observed law conditioned on `R = 1` is the full-data law conditioned on `R = 1`: on that
event `observe` is the identity. -/
theorem cond_map_observe (Q : Measure (Bool × X × ℝ)) :
    (Q.map observe)[|{o | o.1 = true}] = Q[|{w : Bool × X × ℝ | w.1 = true}] := by
  have hS := measurableSet_fst_eq_true (X := X)
  have hpre : observe ⁻¹' {o : Bool × X × ℝ | o.1 = true} = {w | w.1 = true} := by
    ext w
    simp [observe_def]
  rw [← map_cond_preimage measurable_observe.aemeasurable hS.nullMeasurableSet, hpre]
  refine (Measure.map_congr (ae_cond_of_forall_mem hS ?_)).trans Measure.map_id
  rintro ⟨r, x, y⟩ (hr : r = true)
  simp [hr]

/-- Missingness at random with propensity `π`, in set-function form: `π` is measurable with
values in `[0, 1]`, and for every measurable set `A` of covariate–response pairs,
`Q(R = 1, (X, Y) ∈ A) = ∫_{(X, Y) ∈ A} π(X) dQ`. -/
def IsMissingAtRandom (Q : Measure (Bool × X × ℝ)) (π : X → ℝ) : Prop :=
  Measurable π ∧ (∀ x, π x ∈ Icc 0 1) ∧ ∀ A : Set (X × ℝ), MeasurableSet A →
    Q.real {w | w.1 = true ∧ w.2 ∈ A} = ∫ w in {w | w.2 ∈ A}, π w.2.1 ∂Q

/-- The defining conditions of missingness at random with propensity `π`. -/
theorem isMissingAtRandom_iff {Q : Measure (Bool × X × ℝ)} {π : X → ℝ} :
    IsMissingAtRandom Q π ↔ Measurable π ∧ (∀ x, π x ∈ Icc 0 1) ∧
      ∀ A : Set (X × ℝ), MeasurableSet A →
        Q.real {w | w.1 = true ∧ w.2 ∈ A} = ∫ w in {w | w.2 ∈ A}, π w.2.1 ∂Q :=
  Iff.rfl

/-- A measurable propensity with values in `[0, 1]`, read on the covariate, is integrable. -/
private theorem integrable_propensity (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    {π : X → ℝ} (hπ : Measurable π) (hπ01 : ∀ x, π x ∈ Icc 0 1) :
    Integrable (fun w : Bool × X × ℝ ↦ π w.2.1) Q :=
  .of_mem_Icc 0 1 (hπ.comp (by fun_prop)).aemeasurable (ae_of_all _ fun w ↦ hπ01 w.2.1)

/-- The observation indicator `1{R = 1}` is integrable. -/
private theorem integrable_ite_one (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q] :
    Integrable (fun w : Bool × X × ℝ ↦ if w.1 then (1 : ℝ) else 0) Q :=
  .of_mem_Icc 0 1 (measurable_const.ite (measurable_fst (measurableSet_singleton true))
    measurable_const).aemeasurable (ae_of_all _ fun w ↦ by split_ifs <;> simp)

omit [MeasurableSpace X] in
/-- The preimage of `A` under `w ↦ w.2` is the event `{(X, Y) ∈ A}`, by the definition of
`Set.preimage`. -/
private theorem preimage_snd_eq_setOf (A : Set (X × ℝ)) :
    (fun w : Bool × X × ℝ ↦ w.2) ⁻¹' A = {w | w.2 ∈ A} :=
  rfl

/-- The integral of the observation indicator over the event `{(X, Y) ∈ A}` is
`Q(R = 1, (X, Y) ∈ A)`. -/
private theorem setIntegral_indicator_fst_eq (Q : Measure (Bool × X × ℝ)) (A : Set (X × ℝ)) :
    ∫ w in {w : Bool × X × ℝ | w.2 ∈ A}, {w : Bool × X × ℝ | w.1 = true}.indicator
      (fun _ ↦ (1 : ℝ)) w ∂Q = Q.real {w | w.1 = true ∧ w.2 ∈ A} := by
  rw [setIntegral_indicator (measurableSet_eq_fun measurable_fst measurable_const),
    setIntegral_const,
    smul_eq_mul, mul_one]
  congr 1
  ext w
  simp [and_comm]

/-- The σ-algebra of `(X, Y)` is a sub-σ-algebra of the σ-algebra of full observations. -/
private theorem comap_snd_le :
    MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × X × ℝ)) :=
  (measurable_snd : Measurable fun w : Bool × X × ℝ ↦ w.2).comap_le

/-- The σ-algebra of `X` is a sub-σ-algebra of the σ-algebra of `(X, Y)`. -/
private theorem comap_fst_snd_le_comap_snd :
    MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance ≤
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance :=
  (measurable_fst.comp (comap_measurable _)).comap_le

namespace IsMissingAtRandom

variable {Q : Measure (Bool × X × ℝ)} {π : X → ℝ}

/-- Missingness at random from its defining conditions. -/
theorem of_measureReal_eq (hπ : Measurable π) (hπ01 : ∀ x, π x ∈ Icc 0 1)
    (hA : ∀ A : Set (X × ℝ), MeasurableSet A →
      Q.real {w | w.1 = true ∧ w.2 ∈ A} = ∫ w in {w | w.2 ∈ A}, π w.2.1 ∂Q) :
    IsMissingAtRandom Q π :=
  ⟨hπ, hπ01, hA⟩

/-- The propensity of missingness at random is measurable. -/
theorem measurable (h : IsMissingAtRandom Q π) : Measurable π := h.1

/-- The propensity of missingness at random is nonnegative. -/
theorem nonneg (h : IsMissingAtRandom Q π) (x : X) : 0 ≤ π x := (h.2.1 x).1

/-- The propensity of missingness at random is at most `1`. -/
theorem le_one (h : IsMissingAtRandom Q π) (x : X) : π x ≤ 1 := (h.2.1 x).2

/-- The defining identity of missingness at random:
`Q(R = 1, (X, Y) ∈ A) = ∫_{(X, Y) ∈ A} π(X) dQ` for every measurable `A`. -/
theorem measureReal_eq (h : IsMissingAtRandom Q π) {A : Set (X × ℝ)} (hA : MeasurableSet A) :
    Q.real {w | w.1 = true ∧ w.2 ∈ A} = ∫ w in {w | w.2 ∈ A}, π w.2.1 ∂Q :=
  h.2.2 A hA

/-- **Transfer from the observed event to the propensity.** Under missingness at random,
`E[1{R = 1} g(X, Y)] = E[π(X) g(X, Y)]` for every measurable `g` for which the left side is
integrable. -/
theorem integral_ite_eq [IsFiniteMeasure Q] (h : IsMissingAtRandom Q π) {g : X × ℝ → ℝ}
    (hg : Measurable g) (hgi : Integrable (fun w ↦ if w.1 then g w.2 else 0) Q) :
    ∫ w, (if w.1 then g w.2 else 0) ∂Q = ∫ w, π w.2.1 * g w.2 ∂Q := by
  set S : Set (Bool × X × ℝ) := {w | w.1 = true} with hSdef
  have hS : MeasurableSet S := measurable_fst (measurableSet_singleton true)
  have hsnd : Measurable[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance]
      fun w : Bool × X × ℝ ↦ w.2 := comap_measurable _
  have hite : ∀ w : Bool × X × ℝ,
      (if w.1 then g w.2 else 0) = g w.2 * S.indicator (fun _ ↦ (1 : ℝ)) w := by
    intro w; by_cases hw : w.1 = true <;> simp [hSdef, hw]
  have hπi := integrable_propensity Q h.measurable fun x ↦ ⟨h.nonneg x, h.le_one x⟩
  simp_rw [hite]
  have key := MeasureTheory.integral_mul_eq_of_forall_setIntegral_eq (μ := Q)
    (measurable_snd.comap_le) (f := S.indicator fun _ ↦ (1 : ℝ))
    (g := fun w ↦ π w.2.1) (h := fun w ↦ g w.2) ((integrable_const 1).indicator hS) hπi
    ((h.measurable.comp measurable_fst).comp hsnd).stronglyMeasurable ?_
    (hg.comp hsnd).stronglyMeasurable (by simpa only [hite] using hgi)
  · rw [key]; simp_rw [mul_comm]
  · rintro _ ⟨A, hA, rfl⟩
    rw [preimage_snd_eq_setOf, setIntegral_indicator_fst_eq, h.measureReal_eq hA]

end IsMissingAtRandom

/-- **Missingness at random as a conditional expectation.** For a measurable propensity `π` with
values in `[0, 1]`, `Q` is missing at random with propensity `π` iff `π(X)` is a version of the
conditional probability `P(R = 1 | X, Y)`. -/
theorem isMissingAtRandom_iff_condExp (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π : X → ℝ) (hπ : Measurable π) (hπ01 : ∀ x, π x ∈ Icc 0 1) :
    IsMissingAtRandom Q π ↔
      Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2) inferInstance]
        =ᵐ[Q] fun w ↦ π w.2.1 := by
  have hm := comap_snd_le (X := X)
  have hgm : StronglyMeasurable[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance]
      (fun w : Bool × X × ℝ ↦ π w.2.1) :=
    ((hπ.comp measurable_fst).comp (comap_measurable _)).stronglyMeasurable
  have hf : (fun w : Bool × X × ℝ ↦ if w.1 then (1 : ℝ) else 0) =
      {w | w.1 = true}.indicator fun _ ↦ 1 := by
    ext w; by_cases hw : w.1 = true <;> simp [hw]
  have hset (A : Set (X × ℝ)) :
      ∫ w in {w : Bool × X × ℝ | w.2 ∈ A}, (if w.1 then (1 : ℝ) else 0) ∂Q =
        Q.real {w | w.1 = true ∧ w.2 ∈ A} := by
    rw [hf, setIntegral_indicator_fst_eq]
  constructor
  · intro h
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_ite_one Q)
      (fun _ _ _ ↦ (integrable_propensity Q hπ hπ01).integrableOn) ?_
      hgm.aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ _
    rw [preimage_snd_eq_setOf, hset A]
    exact (h.measureReal_eq hA).symm
  · intro h
    refine IsMissingAtRandom.of_measureReal_eq hπ hπ01 fun A hA ↦ ?_
    have hs : MeasurableSet[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance]
        {w : Bool × X × ℝ | w.2 ∈ A} := ⟨A, hA, preimage_snd_eq_setOf A⟩
    rw [← hset A, ← setIntegral_condExp hm (integrable_ite_one Q) hs]
    exact setIntegral_congr_ae (hm _ hs) (h.mono fun w hw _ ↦ hw)

namespace IsMissingAtRandom

variable {Q : Measure (Bool × X × ℝ)} [IsFiniteMeasure Q] {π : X → ℝ}

/-- Under missingness at random, `π(X)` is a version of `P(R = 1 | X, Y)`. -/
theorem condExp_comap_snd_ae_eq (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2) inferInstance]
      =ᵐ[Q] fun w ↦ π w.2.1 :=
  (isMissingAtRandom_iff_condExp Q π h.measurable fun x ↦ ⟨h.nonneg x, h.le_one x⟩).1 h

/-- Under missingness at random, `π(X)` is a version of `P(R = 1 | X)`. -/
theorem condExp_comap_fst_snd_ae_eq (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2.1) inferInstance]
      =ᵐ[Q] fun w ↦ π w.2.1 :=
  -- the tower property applied to `P(R = 1 | X, Y) = π(X)`
  MeasureTheory.condExp_ae_eq_of_le_of_condExp_ae_eq comap_fst_snd_le_comap_snd comap_snd_le
    (h.measurable.comp (comap_measurable _)).stronglyMeasurable h.condExp_comap_snd_ae_eq

/-- Under missingness at random, for every set `s` of indicator values,
`P(R ∈ s | X, Y) = c₀ + (c₁ - c₀) π(X)` almost surely, where `c₀ = 1{false ∈ s}` and
`c₁ = 1{true ∈ s}`. -/
private theorem condExp_indicator_preimage_fst_ae_eq (h : IsMissingAtRandom Q π) (s : Set Bool) :
    Q[((fun w : Bool × X × ℝ ↦ w.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance] =ᵐ[Q]
        fun w ↦ s.indicator (fun _ ↦ (1 : ℝ)) false +
          (s.indicator (fun _ ↦ (1 : ℝ)) true - s.indicator (fun _ ↦ (1 : ℝ)) false) * π w.2.1 := by
  set c₀ : ℝ := s.indicator (fun _ ↦ (1 : ℝ)) false
  set c₁ : ℝ := s.indicator (fun _ ↦ (1 : ℝ)) true
  -- `R` takes two values, so `1{R ∈ s} = c₀ + (c₁ - c₀) 1{R = 1}`
  have hfun : ((fun w : Bool × X × ℝ ↦ w.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ c₀) + (c₁ - c₀) • fun w ↦ if w.1 then (1 : ℝ) else 0 := by
    funext w
    cases hw : w.1 <;> by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s <;>
      simp [Set.indicator, hw, h0, h1, c₀, c₁]
  rw [hfun]
  filter_upwards [condExp_add (integrable_const c₀) ((integrable_ite_one Q).smul (c₁ - c₀))
    (MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance),
    condExp_smul (μ := Q) (c₁ - c₀) (fun w ↦ if w.1 then (1 : ℝ) else 0)
      (MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance),
    h.condExp_comap_snd_ae_eq] with w h1 h2 h3
  rw [h1, Pi.add_apply, h2, condExp_const measurable_snd.comap_le, Pi.smul_apply, h3,
    smul_eq_mul]

/-- Under missingness at random, the indicator `R` and the response `Y` are conditionally
independent given the covariate `X`. -/
theorem condIndepFun [StandardBorelSpace X] (h : IsMissingAtRandom Q π) :
    CondIndepFun (MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance)
      (measurable_fst.comp measurable_snd).comap_le (fun w ↦ w.1) (fun w ↦ w.2.2) Q := by
  have hsup : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.2) inferInstance ⊔
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance =
        MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance := by
    -- the pair `(w.2.1, w.2.2)` is `w.2` (product eta), so the comaps agree
    have hpair : (fun w : Bool × X × ℝ ↦ (w.2.1, w.2.2)) = fun w ↦ w.2 :=
      funext fun w ↦ Prod.mk.eta
    rw [sup_comm, ← MeasurableSpace.comap_prodMk, hpair]
    -- what remains is the product σ-algebra of `X × ℝ` against the instance, equal by definition
    rfl
  rw [condIndepFun_iff_condIndep]
  refine CondIndep.symm (Probability.condIndep_of_indicator_condExp_eq
    (mF := MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.2) inferInstance)
    (mH := MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.1) inferInstance)
    (measurable_snd.comp measurable_snd).comap_le _ measurable_fst.comap_le ?_)
  rintro _ ⟨s, -, rfl⟩
  rw [hsup]
  have hU := condExp_indicator_preimage_fst_ae_eq h s
  -- the version given `(X, Y)` is a function of `X`, so it is also the version given `X`
  exact hU.trans (MeasureTheory.condExp_ae_eq_of_le_of_condExp_ae_eq comap_fst_snd_le_comap_snd
    comap_snd_le (measurable_const.add (measurable_const.mul
      (h.measurable.comp (comap_measurable _)))).stronglyMeasurable hU).symm

/-- **Consequences of missingness at random.** `π(X)` is a version of `P(R = 1 | X)`, and `R` and
`Y` are conditionally independent given `X`. -/
theorem condExp_and_condIndepFun [StandardBorelSpace X] (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2.1) inferInstance]
        =ᵐ[Q] (fun w ↦ π w.2.1) ∧
      CondIndepFun (MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance)
        (measurable_fst.comp measurable_snd).comap_le (fun w ↦ w.1) (fun w ↦ w.2.2) Q :=
  ⟨h.condExp_comap_fst_snd_ae_eq, h.condIndepFun⟩

/-- Under missingness at random, the probability that the response is observed and
`(X, Y) ∈ A` is the integral of `π(x)` over `A` under the law of `(X, Y)`. -/
theorem measure_true_eq_setLIntegral (h : IsMissingAtRandom Q π) {A : Set (X × ℝ)}
    (hA : MeasurableSet A) :
    Q {w | w.1 = true ∧ w.2 ∈ A} = ∫⁻ z in A, ENNReal.ofReal (π z.1) ∂Q.map Prod.snd := by
  have hπi := integrable_propensity Q h.measurable fun x ↦ ⟨h.nonneg x, h.le_one x⟩
  rw [setLIntegral_map (f := fun z ↦ ENNReal.ofReal (π z.1)) hA
    (h.measurable.comp measurable_fst).ennreal_ofReal measurable_snd, ← ofReal_measureReal,
    h.measureReal_eq hA, ofReal_integral_eq_lintegral_ofReal hπi.integrableOn
      (ae_of_all _ fun w ↦ h.nonneg w.2.1)]
  rw [← preimage_snd_eq_setOf]

/-- Under missingness at random, `Q` on the observation event is the copy on `{true} × X × ℝ` of
the measure with density `π(x)` with respect to the law of `(X, Y)`. -/
private theorem restrict_eq_map_withDensity (h : IsMissingAtRandom Q π) :
    Q.restrict {w | w.1 = true} =
      ((Q.map Prod.snd).withDensity fun z ↦ ENNReal.ofReal (π z.1)).map (Prod.mk true) := by
  have hsnd : (Q.restrict {w | w.1 = true}).map Prod.snd =
      (Q.map Prod.snd).withDensity fun z ↦ ENNReal.ofReal (π z.1) := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      inter_comm, withDensity_apply _ hA]
    exact h.measure_true_eq_setLIntegral hA
  rw [← hsnd, Measure.map_map measurable_prodMk_left measurable_snd]
  refine (Measure.map_id.symm.trans (Measure.map_congr ?_))
  refine (ae_restrict_mem measurableSet_fst_eq_true).mono ?_
  rintro ⟨r, z⟩ (hr : r = true)
  simp [hr]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `π(x) g(x, y)` is almost everywhere strongly measurable for the law of `(X, Y)` as
soon as `π(X) g(X, Y)` is for `Q`: on the observation event, which has density `π`, the latter
determines `g` where `π` is positive. -/
private theorem aestronglyMeasurable_smul_iff (h : IsMissingAtRandom Q π) (g : X × ℝ → E) :
    AEStronglyMeasurable (fun z ↦ π z.1 • g z) (Q.map Prod.snd) ↔
      AEStronglyMeasurable (fun w ↦ π w.2.1 • g w.2) Q := by
  have hπ : Measurable fun z : X × ℝ ↦ π z.1 := h.measurable.comp measurable_fst
  refine ⟨fun hF ↦ hF.comp_measurable measurable_snd, fun hF ↦ ?_⟩
  have hF' := hF.restrict (s := {w | w.1 = true})
  rw [h.restrict_eq_map_withDensity,
    (measurableEmbedding_prodMk_left true).aestronglyMeasurable_map_iff] at hF'
  have hF'' := (aestronglyMeasurable_withDensity_iff hπ.real_toNNReal).1 hF'
  refine (hπ.inv.aestronglyMeasurable.smul hF'').congr (ae_of_all _ fun z ↦ ?_)
  rcases eq_or_ne (π z.1) 0 with h0 | h0
  · simp [h0]
  · simp [h0, h.nonneg z.1]

/-- Integrability given observation is equivalent to integrability after weighting by the
propensity under the full law. -/
theorem integrable_cond_iff (h : IsMissingAtRandom Q π) (g : X × ℝ → E) :
    Integrable (fun w ↦ g w.2) (Q[|{w | w.1 = true}]) ↔
      Integrable (fun w ↦ π w.2.1 • g w.2) Q := by
  have hπ : Measurable fun z : X × ℝ ↦ π z.1 := h.measurable.comp measurable_fst
  rw [ProbabilityTheory.integrable_cond_iff (measure_ne_top Q _), IntegrableOn,
    h.restrict_eq_map_withDensity, (measurableEmbedding_prodMk_left true).integrable_map_iff,
    integrable_withDensity_iff_integrable_smul' hπ.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _)]
  refine ⟨fun hF ↦ hF.comp_measurable measurable_snd, fun hF ↦ ?_⟩
  exact (integrable_map_measure ((h.aestronglyMeasurable_smul_iff g).2 hF.1)
    measurable_snd.aemeasurable).2 hF

/-- Under missingness at random, the mass of the observation event times the conditional mean of
`g(X, Y)` on that event equals the integral of `π(X) g(X, Y)` under the full law. No measurability
or integrability of `g` is needed. -/
theorem toNNReal_smul_integral_cond_eq (h : IsMissingAtRandom Q π) (g : X × ℝ → E) :
    (Q {w | w.1 = true}).toNNReal • ∫ w, g w.2 ∂(Q[|{w | w.1 = true}]) =
      ∫ w, π w.2.1 • g w.2 ∂Q := by
  have hπ : Measurable fun z : X × ℝ ↦ π z.1 := h.measurable.comp measurable_fst
  rw [Q.toNNReal_smul_integral_cond_eq_setIntegral _ _ (measure_ne_top Q _),
    h.restrict_eq_map_withDensity, (measurableEmbedding_prodMk_left true).integral_map,
    integral_withDensity_eq_integral_toReal_smul hπ.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _)]
  by_cases hF : AEStronglyMeasurable (fun z ↦ π z.1 • g z) (Q.map Prod.snd)
  · exact integral_map measurable_snd.aemeasurable hF
  · rw [integral_non_aestronglyMeasurable hF,
      integral_non_aestronglyMeasurable (mt (h.aestronglyMeasurable_smul_iff g).2 hF)]

end Transfer

/-- Under missingness at random, the probability that the response is missing and
`(X, Y) ∈ A` is the integral of `1 - π(x)` over `A` under the law of `(X, Y)`. -/
theorem measure_false_eq_setLIntegral (h : IsMissingAtRandom Q π) {A : Set (X × ℝ)}
    (hA : MeasurableSet A) :
    Q {w | w.1 = false ∧ w.2 ∈ A} = ∫⁻ z in A, ENNReal.ofReal (1 - π z.1) ∂Q.map Prod.snd := by
  have hπ : Measurable fun z : X × ℝ ↦ π z.1 := h.measurable.comp measurable_fst
  -- both sides add `Q(R = 1, (X, Y) ∈ A)` up to `Q((X, Y) ∈ A)`, which is finite
  refine (ENNReal.add_right_inj (measure_ne_top Q {w | w.1 = true ∧ w.2 ∈ A})).1 ?_
  have hunion : {w : Bool × X × ℝ | w.1 = true ∧ w.2 ∈ A} ∪ {w | w.1 = false ∧ w.2 ∈ A} =
      Prod.snd ⁻¹' A := by
    ext ⟨r, z⟩
    cases r <;> simp
  have hmeas : MeasurableSet {w : Bool × X × ℝ | w.1 = false ∧ w.2 ∈ A} :=
    (measurable_fst (measurableSet_singleton false)).inter (measurable_snd hA)
  rw [← measure_union _ hmeas, hunion, ← Measure.map_apply measurable_snd hA,
    h.measure_true_eq_setLIntegral hA, ← lintegral_add_left hπ.ennreal_ofReal]
  · rw [← setLIntegral_one]
    refine setLIntegral_congr_fun hA fun z _ ↦ ?_
    rw [← ENNReal.ofReal_add (h.nonneg z.1) (sub_nonneg.2 (h.le_one z.1)), add_sub_cancel,
      ENNReal.ofReal_one]
  · rw [Set.disjoint_left]
    rintro ⟨r, z⟩ h1 h2
    simp_all

end IsMissingAtRandom

/-- **Missing completely at random.** If the indicator `R` is independent of `(X, Y)`, the data are
missing at random with the constant propensity `P(R = 1)`. -/
theorem isMissingAtRandom_of_indepFun (Q : Measure (Bool × X × ℝ)) [IsProbabilityMeasure Q]
    (h : IndepFun (fun w : Bool × X × ℝ ↦ w.1) (fun w ↦ w.2) Q) :
    IsMissingAtRandom Q (fun _ ↦ Q.real {w | w.1 = true}) := by
  refine .of_measureReal_eq measurable_const (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    fun A hA ↦ ?_
  have := h.measure_inter_preimage_eq_mul {true} A (measurableSet_singleton _) hA
  -- the events of the independence statement, written as set-builder events
  have hinter : (fun w : Bool × X × ℝ ↦ w.1) ⁻¹' {true} ∩ (fun w ↦ w.2) ⁻¹' A =
      {w | w.1 = true ∧ w.2 ∈ A} := by
    ext w
    simp
  have htrue : (fun w : Bool × X × ℝ ↦ w.1) ⁻¹' {true} = {w | w.1 = true} := by
    ext w
    simp
  rw [hinter, htrue, preimage_snd_eq_setOf] at this
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  simp only [Measure.real, ← ENNReal.toReal_mul, this]
end TauCeti

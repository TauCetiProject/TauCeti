/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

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
* `TauCeti.isMissingAtRandom_iff`: the defining conditions of missingness at random.
* `TauCeti.IsMissingAtRandom.integral_ite_eq`: under missingness at random,
  `E[1{R = 1} g(X, Y)] = E[π(X) g(X, Y)]`.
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
  have hπi : Integrable (fun w : Bool × X × ℝ ↦ π w.2.1) Q :=
    (integrable_const (1 : ℝ)).mono' (h.measurable.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg _)]; exact h.le_one _)
  simp_rw [hite]
  have key := MeasureTheory.integral_mul_eq_of_forall_setIntegral_eq (μ := Q)
    (measurable_snd.comap_le) (f := S.indicator fun _ ↦ (1 : ℝ))
    (g := fun w ↦ π w.2.1) (h := fun w ↦ g w.2) ((integrable_const 1).indicator hS) hπi
    ((h.measurable.comp measurable_fst).comp hsnd).stronglyMeasurable ?_
    (hg.comp hsnd).stronglyMeasurable (by simpa only [hite] using hgi)
  · rw [key]; simp_rw [mul_comm]
  · rintro _ ⟨A, hA, rfl⟩
    -- The event `{(X, Y) ∈ A} ∩ {R = 1}` is the event of the defining identity.
    have hset : Prod.snd ⁻¹' A ∩ S = {w | w.1 = true ∧ w.2 ∈ A} := by
      ext
      simp [hSdef, and_comm]
    rw [setIntegral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, hset]
    exact (h.measureReal_eq hA).symm

end IsMissingAtRandom

/-- The observation indicator `1{R = 1}` is integrable. -/
private theorem integrable_ite_one (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q] :
    Integrable (fun w : Bool × X × ℝ ↦ if w.1 then (1 : ℝ) else 0) Q :=
  (integrable_const (1 : ℝ)).mono'
    ((measurable_const.ite (measurable_fst (measurableSet_singleton true))
      measurable_const).aestronglyMeasurable)
    (ae_of_all _ fun w ↦ by split_ifs <;> simp)

/-- A measurable propensity with values in `[0, 1]`, read on the covariate, is integrable. -/
private theorem integrable_propensity (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    {π : X → ℝ} (hπ : Measurable π) (hπ01 : ∀ x, π x ∈ Icc 0 1) :
    Integrable (fun w : Bool × X × ℝ ↦ π w.2.1) Q :=
  (integrable_const (1 : ℝ)).mono' (hπ.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hπ01 _).1]; exact (hπ01 _).2)

/-- **Missingness at random as a conditional expectation.** For a measurable propensity `π` with
values in `[0, 1]`, `Q` is missing at random with propensity `π` iff `π(X)` is a version of the
conditional probability `P(R = 1 | X, Y)`. -/
theorem isMissingAtRandom_iff_condExp (Q : Measure (Bool × X × ℝ)) [IsFiniteMeasure Q]
    (π : X → ℝ) (hπ : Measurable π) (hπ01 : ∀ x, π x ∈ Icc 0 1) :
    IsMissingAtRandom Q π ↔
      Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2) inferInstance]
        =ᵐ[Q] fun w ↦ π w.2.1 := by
  have hm : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) (inferInstance : MeasurableSpace
      (X × ℝ)) ≤ (inferInstance : MeasurableSpace (Bool × X × ℝ)) :=
    measurable_snd.comap_le
  have hgm : StronglyMeasurable[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance]
      (fun w : Bool × X × ℝ ↦ π w.2.1) :=
    ((hπ.comp measurable_fst).comp (comap_measurable _)).stronglyMeasurable
  have hset (A : Set (X × ℝ)) :
      ∫ w in {w : Bool × X × ℝ | w.2 ∈ A}, (if w.1 then (1 : ℝ) else 0) ∂Q =
        Q.real {w | w.1 = true ∧ w.2 ∈ A} := by
    have hS : MeasurableSet {w : Bool × X × ℝ | w.1 = true} :=
      measurable_fst (measurableSet_singleton true)
    have hf : (fun w : Bool × X × ℝ ↦ if w.1 then (1 : ℝ) else 0) =
        {w | w.1 = true}.indicator 1 := by
      ext w; by_cases hw : w.1 = true <;> simp [hw]
    rw [hf, setIntegral_indicator hS, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one]
    congr 1
    ext w
    simp [and_comm]
  constructor
  · intro h
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_ite_one Q)
      (fun _ _ _ ↦ (integrable_propensity Q hπ hπ01).integrableOn) ?_
      hgm.aestronglyMeasurable).symm
    rintro _ ⟨A, hA, rfl⟩ _
    rw [show (fun w : Bool × X × ℝ ↦ w.2) ⁻¹' A = {w | w.2 ∈ A} from rfl, hset A]
    exact (h.measureReal_eq hA).symm
  · intro h
    refine IsMissingAtRandom.of_measureReal_eq hπ hπ01 fun A hA ↦ ?_
    have hs : MeasurableSet[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance]
        {w : Bool × X × ℝ | w.2 ∈ A} := ⟨A, hA, rfl⟩
    rw [← hset A, ← setIntegral_condExp hm (integrable_ite_one Q) hs]
    exact setIntegral_congr_ae (hm _ hs) (h.mono fun w hw _ ↦ hw)

namespace IsMissingAtRandom

variable {Q : Measure (Bool × X × ℝ)} [IsFiniteMeasure Q] {π : X → ℝ}

/-- Under missingness at random, `π(X)` is a version of `P(R = 1 | X, Y)`. -/
theorem condExp_comap_snd_ae_eq (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2) inferInstance]
      =ᵐ[Q] fun w ↦ π w.2.1 :=
  (isMissingAtRandom_iff_condExp Q π h.measurable h.2.1).1 h

/-- Under missingness at random, `π(X)` is a version of `P(R = 1 | X)`: the tower property
applied to `P(R = 1 | X, Y) = π(X)`. -/
theorem condExp_comap_fst_snd_ae_eq (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2.1) inferInstance]
      =ᵐ[Q] fun w ↦ π w.2.1 := by
  have hXY : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × X × ℝ)) :=
    (measurable_snd : Measurable fun w : Bool × X × ℝ ↦ w.2).comap_le
  have hXXY : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance ≤
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance :=
    (measurable_fst.comp (comap_measurable _)).comap_le
  have hπX : StronglyMeasurable[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1)
      inferInstance] (fun w : Bool × X × ℝ ↦ π w.2.1) :=
    (h.measurable.comp (comap_measurable _)).stronglyMeasurable
  refine (condExp_condExp_of_le hXXY hXY).symm.trans
    ((condExp_congr_ae h.condExp_comap_snd_ae_eq).trans ?_)
  rw [condExp_of_stronglyMeasurable (hXXY.trans hXY) hπX
    (integrable_propensity Q h.measurable h.2.1)]

/-- Under missingness at random, the conditional probability given `(X, Y)` of any event of the
indicator `R` is a function of `X`: `R` takes two values, so `1{R ∈ s} = c₀ + (c₁ - c₀) 1{R = 1}`
with constants `c₀ = 1{false ∈ s}` and `c₁ = 1{true ∈ s}`. -/
private theorem condExp_indicator_preimage_fst_ae_eq (h : IsMissingAtRandom Q π) (s : Set Bool) :
    Q[((fun w : Bool × X × ℝ ↦ w.1) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance] =ᵐ[Q]
        fun w ↦ s.indicator (fun _ ↦ (1 : ℝ)) false +
          (s.indicator (fun _ ↦ (1 : ℝ)) true - s.indicator (fun _ ↦ (1 : ℝ)) false) * π w.2.1 := by
  set c₀ : ℝ := s.indicator (fun _ ↦ (1 : ℝ)) false
  set c₁ : ℝ := s.indicator (fun _ ↦ (1 : ℝ)) true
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
  have hXY : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance ≤
      (inferInstance : MeasurableSpace (Bool × X × ℝ)) :=
    (measurable_snd : Measurable fun w : Bool × X × ℝ ↦ w.2).comap_le
  have hXXY : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance ≤
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance :=
    (measurable_fst.comp (comap_measurable _)).comap_le
  have hsup : MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.2) inferInstance ⊔
      MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance =
        MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2) inferInstance := by
    rw [sup_comm, ← MeasurableSpace.comap_prodMk]
    rfl
  rw [condIndepFun_iff_condIndep]
  refine CondIndep.symm (Probability.condIndep_of_indicator_condExp_eq
    (mF := MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.2) inferInstance)
    (mH := MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.1) inferInstance)
    (measurable_snd.comp measurable_snd).comap_le _ measurable_fst.comap_le ?_)
  rintro _ ⟨s, -, rfl⟩
  rw [hsup]
  have hU := condExp_indicator_preimage_fst_ae_eq h s
  refine hU.trans
    (((condExp_condExp_of_le hXXY hXY).symm.trans (condExp_congr_ae hU)).trans ?_).symm
  have hm : StronglyMeasurable[MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1)
      inferInstance] fun w : Bool × X × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) false +
        (s.indicator (fun _ ↦ (1 : ℝ)) true - s.indicator (fun _ ↦ (1 : ℝ)) false) * π w.2.1 :=
    (measurable_const.add (measurable_const.mul
      (h.measurable.comp (comap_measurable _)))).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (hXXY.trans hXY) hm
    ((integrable_const _).add ((integrable_propensity Q h.measurable h.2.1).const_mul _))]

/-- **Consequences of missingness at random.** `π(X)` is a version of `P(R = 1 | X)`, and `R` and
`Y` are conditionally independent given `X`. -/
theorem condExp_and_condIndepFun [StandardBorelSpace X] (h : IsMissingAtRandom Q π) :
    Q[(fun w ↦ if w.1 then (1 : ℝ) else 0) | MeasurableSpace.comap (fun w ↦ w.2.1) inferInstance]
        =ᵐ[Q] (fun w ↦ π w.2.1) ∧
      CondIndepFun (MeasurableSpace.comap (fun w : Bool × X × ℝ ↦ w.2.1) inferInstance)
        (measurable_fst.comp measurable_snd).comap_le (fun w ↦ w.1) (fun w ↦ w.2.2) Q :=
  ⟨h.condExp_comap_fst_snd_ae_eq, h.condIndepFun⟩

end IsMissingAtRandom

/-- **Missing completely at random.** If the indicator `R` is independent of `(X, Y)`, the data are
missing at random with the constant propensity `P(R = 1)`. -/
theorem isMissingAtRandom_of_indepFun (Q : Measure (Bool × X × ℝ)) [IsProbabilityMeasure Q]
    (h : IndepFun (fun w : Bool × X × ℝ ↦ w.1) (fun w ↦ w.2) Q) :
    IsMissingAtRandom Q (fun _ ↦ Q.real {w | w.1 = true}) := by
  refine .of_measureReal_eq measurable_const (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    fun A hA ↦ ?_
  have := h.measure_inter_preimage_eq_mul {true} A (measurableSet_singleton _) hA
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  simp only [Measure.real, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal this
end TauCeti

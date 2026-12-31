/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Statistics.Completeness.Basic

import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.Probability.Kernel.Disintegration.Map

/-!
# Boundedly complete statistics

A statistic `T : X → S` is **boundedly complete** for a family of laws `P : Θ → Measure X` when
every bounded measurable `g : S → ℝ` such that `g ∘ T` has mean `0` under every `P θ` vanishes
`P θ`-almost everywhere on the values of `T`, for every `θ`. For finite laws and a measurable `T`
this is completeness restricted to bounded test functions. It is the hypothesis of Basu's theorem
and of the Neyman structure of similar tests.

For a bounded measurable `g`, a finite measure and an almost everywhere measurable `T` the
integrability of `g ∘ T` is automatic, so, unlike `TauCeti.IsCompleteStatistic`, the definition
carries no integrability condition. The definition is meant for that case: a `g ∘ T` that is not
integrable has integral `0` by convention.

## Main definitions

* `TauCeti.IsBoundedlyCompleteStatistic P T`: the statistic `T` is boundedly complete for `P`.

## Main results

* `TauCeti.IsBoundedlyCompleteStatistic.ae_eq_zero`: the elimination rule.
* `TauCeti.IsCompleteStatistic.isBoundedlyCompleteStatistic`: for a family of finite measures,
  a complete measurable statistic is boundedly complete.
* `TauCeti.isBoundedlyCompleteStatistic_map_id_iff`: a measurable `T` is boundedly complete for
  `P` iff the identity is boundedly complete for the laws `(P θ).map T`.
* `TauCeti.IsBoundedlyCompleteStatistic.comp`: a measurable function of a boundedly complete
  statistic is boundedly complete.
* `TauCeti.isBoundedlyCompleteStatistic_dirac`: the identity is boundedly complete for the family
  of all Dirac laws.
* `TauCeti.IsBoundedlyCompleteStatistic.ae_integral_kernel_eq`: if the measurable `T` is boundedly
  complete for a family of probability measures and the finite kernel `K` disintegrates every joint
  law of `(T, id)`, then a bounded measurable `φ` with mean `α` under every `P θ` has conditional
  mean `∫ φ dK(T) = α` almost everywhere under every `P θ`.
* `TauCeti.IsBoundedlyCompleteStatistic.ae_kernel_eq`: two Markov kernels whose averages over the
  laws of a boundedly complete `T` agree are equal almost everywhere at the values of `T`.

The result on conditional means is adapted from
`ae_integral_kernel_eq_of_isBoundedlyCompleteStatistic` in `CKSD/Inference/Sufficiency.lean` of
lean-CKSD (<https://github.com/bjbraams/lean-CKSD>), the one on Markov kernels from
`ae_eq_kernel_of_bounded_complete` in `CKSD/Asymptotics/LAN/ConvolutionKernel.lean`, and the
definition from `CKSD.IsBoundedlyCompleteStatistic` in `CKSD/Inference/Basic.lean`.

## References

* J. Pfanzagl, *Parametric Statistical Theory*, de Gruyter (1994), Definition 1.5.1, pp. 17–18.
* M. J. Schervish, *Theory of Statistics*, Springer (1995), Definition 2.34, p. 94.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {Θ X S S' : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace S']
  {P : Θ → Measure X} {T : X → S}

/-- The statistic `T : X → S` is **boundedly complete** for the family of laws
`P : Θ → Measure X`: every bounded measurable `g : S → ℝ` such that `g ∘ T` has mean `0` under
every `P θ` has `g ∘ T = 0` almost everywhere under every `P θ`. -/
def IsBoundedlyCompleteStatistic (P : Θ → Measure X) (T : X → S) : Prop :=
  ∀ g : S → ℝ, Measurable g → (∃ C, ∀ s, |g s| ≤ C) →
    (∀ θ, ∫ x, g (T x) ∂P θ = 0) → ∀ θ, ∀ᵐ x ∂P θ, g (T x) = 0

/-- Unfolding `TauCeti.IsBoundedlyCompleteStatistic`. -/
theorem isBoundedlyCompleteStatistic_iff :
    IsBoundedlyCompleteStatistic P T ↔ ∀ g : S → ℝ, Measurable g → (∃ C, ∀ s, |g s| ≤ C) →
      (∀ θ, ∫ x, g (T x) ∂P θ = 0) → ∀ θ, ∀ᵐ x ∂P θ, g (T x) = 0 :=
  Iff.rfl

/-- **Elimination rule for bounded completeness.** A bounded measurable function of a boundedly
complete statistic with mean `0` under every law of the family vanishes almost everywhere under
every law of the family. -/
theorem IsBoundedlyCompleteStatistic.ae_eq_zero (h : IsBoundedlyCompleteStatistic P T)
    {g : S → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ s, |g s| ≤ C)
    (hzero : ∀ θ, ∫ x, g (T x) ∂P θ = 0) (θ : Θ) : ∀ᵐ x ∂P θ, g (T x) = 0 :=
  h g hg hgb hzero θ

/-- For a family of finite measures, a complete measurable statistic is boundedly complete. -/
theorem IsCompleteStatistic.isBoundedlyCompleteStatistic [∀ θ, IsFiniteMeasure (P θ)]
    (h : IsCompleteStatistic P T) (hT : Measurable T) : IsBoundedlyCompleteStatistic P T :=
  fun _ hg ⟨C, hC⟩ hzero ↦ h.ae_eq_zero hg (fun _ ↦ Integrable.of_bound
    (hg.comp hT).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC (T x)))) hzero

/-- Bounded completeness of a measurable statistic `T` is bounded completeness of the identity
statistic for the family of laws of `T`. -/
theorem isBoundedlyCompleteStatistic_map_id_iff (hT : Measurable T) :
    IsBoundedlyCompleteStatistic (fun θ ↦ (P θ).map T) id ↔ IsBoundedlyCompleteStatistic P T := by
  refine forall₃_congr fun g hg _ ↦ ?_
  have hset : MeasurableSet {s | g s = 0} := measurableSet_eq_fun hg measurable_const
  simp only [id_eq, integral_map hT.aemeasurable hg.aestronglyMeasurable,
    ae_map_iff hT.aemeasurable hset]

/-- A measurable function of a boundedly complete statistic is boundedly complete. -/
theorem IsBoundedlyCompleteStatistic.comp (h : IsBoundedlyCompleteStatistic P T) {φ : S → S'}
    (hφ : Measurable φ) : IsBoundedlyCompleteStatistic P (φ ∘ T) :=
  fun g hg ⟨C, hC⟩ hzero ↦ h (g ∘ φ) (hg.comp hφ) ⟨C, fun s ↦ hC (φ s)⟩ hzero

/-- The identity statistic is boundedly complete for the family of all Dirac laws. -/
theorem isBoundedlyCompleteStatistic_dirac :
    IsBoundedlyCompleteStatistic (fun x : X ↦ Measure.dirac x) id :=
  isCompleteStatistic_dirac.isBoundedlyCompleteStatistic measurable_id

/-- **Constant conditional means under bounded completeness.** Let the measurable statistic `T` be
boundedly complete for a family of probability measures `P`, and let the finite kernel `K`
disintegrate every joint law of `(T, id)`, that is `(P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K`
for every `θ`. If a bounded measurable `φ : X → ℝ` has mean `α` under every `P θ`, then its
conditional mean `∫ y, φ y ∂K (T x)` equals `α` for `P θ`-almost every `x`, for every `θ`. -/
theorem IsBoundedlyCompleteStatistic.ae_integral_kernel_eq [∀ θ, IsProbabilityMeasure (P θ)]
    (h : IsBoundedlyCompleteStatistic P T) (hT : Measurable T) {K : Kernel S X}
    [IsFiniteKernel K] (hK : ∀ θ, (P θ).map (fun x ↦ (T x, x)) = (P θ).map T ⊗ₘ K)
    {φ : X → ℝ} (hφ : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) {α : ℝ}
    (hα : ∀ θ, ∫ x, φ x ∂P θ = α) (θ : Θ) :
    ∀ᵐ x ∂P θ, ∫ y, φ y ∂K (T x) = α := by
  obtain ⟨C, hC⟩ := hφb
  let r : S → ℝ := fun s ↦ ∫ y, φ y ∂K s
  have hr : Measurable r := hφ.stronglyMeasurable.integral_kernel.measurable
  have hrb (s : S) : |r s| ≤ |C| * K.bound.toReal := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    · exact (Real.norm_eq_abs _).trans_le ((hC y).trans (le_abs_self C))
    · exact ENNReal.toReal_mono K.bound_ne_top (K.measure_le_bound s univ)
  have hmean (θ : Θ) : ∫ x, (r (T x) - α) ∂P θ = 0 := by
    have hint : Integrable (fun x ↦ r (T x)) (P θ) := Integrable.of_bound
      (hr.comp hT).aestronglyMeasurable _ (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
        (hrb (T x)))
    have hrφ : ∫ x, r (T x) ∂P θ = α := by
      rw [← hα θ]
      exact (integral_eq_integral_integral_of_map_prodMk_eq_compProd (f := fun p ↦ φ p.2) hT
        (hK θ) (hφ.comp measurable_snd).aestronglyMeasurable
        (Integrable.of_bound hφ.aestronglyMeasurable C
          (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hC x)))).symm
    simp [integral_sub hint (integrable_const α), hrφ]
  have hzero := h.ae_eq_zero (g := fun s ↦ r s - α) (hr.sub measurable_const)
    ⟨|C| * K.bound.toReal + |α|, fun s ↦ (abs_sub _ _).trans (by linarith [hrb s])⟩ hmean θ
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

/-- **Bounded completeness identifies Markov kernels.** Let the measurable statistic `T` be
boundedly complete for a family of finite measures `P`. If two Markov kernels `K` and `J` have the
same average `K ∘ₘ (P θ).map T = J ∘ₘ (P θ).map T` for every `θ`, then `K (T x) = J (T x)` for
`P θ`-almost every `x`, for every `θ`. -/
theorem IsBoundedlyCompleteStatistic.ae_kernel_eq [∀ θ, IsFiniteMeasure (P θ)]
    [MeasurableSpace.CountablyGenerated S'] (h : IsBoundedlyCompleteStatistic P T)
    (hT : Measurable T) {K J : Kernel S S'} [IsMarkovKernel K] [IsMarkovKernel J]
    (hKJ : ∀ θ, K ∘ₘ (P θ).map T = J ∘ₘ (P θ).map T) (θ : Θ) :
    ∀ᵐ x ∂P θ, K (T x) = J (T x) := by
  have hmeas (η : Kernel S S') {A : Set S'} (hA : MeasurableSet A) :
      Measurable fun s ↦ (η s).real A := (η.measurable_coe hA).ennreal_toReal
  have hint (η : Kernel S S') [IsMarkovKernel η] {A : Set S'} (hA : MeasurableSet A) (θ : Θ) :
      Integrable (fun x ↦ (η (T x)).real A) (P θ) :=
    .of_bound ((hmeas η hA).comp hT).aestronglyMeasurable 1
      (.of_forall fun x ↦ by simp [abs_of_nonneg])
  have hmean (η : Kernel S S') [IsMarkovKernel η] {A : Set S'} (hA : MeasurableSet A) (θ : Θ) :
      ∫ x, (η (T x)).real A ∂P θ = (η ∘ₘ (P θ).map T).real A := by
    rw [← integral_map hT.aemeasurable (hmeas η hA).aestronglyMeasurable, measureReal_def,
      Measure.bind_apply hA η.aemeasurable]
    exact integral_toReal (η.measurable_coe hA).aemeasurable (.of_forall fun s ↦ measure_lt_top _ _)
  have hmass {A : Set S'} (hA : MeasurableSet A) : ∀ᵐ x ∂P θ, K (T x) A = J (T x) A := by
    have hzero := h.ae_eq_zero (g := fun s ↦ (K s).real A - (J s).real A)
      ((hmeas K hA).sub (hmeas J hA)) ⟨1, fun s ↦ abs_sub_le_of_nonneg_of_le measureReal_nonneg
        measureReal_le_one measureReal_nonneg measureReal_le_one⟩
      (fun θ ↦ by rw [integral_sub (hint K hA θ) (hint J hA θ), hmean K hA, hmean J hA, hKJ θ,
        sub_self]) θ
    filter_upwards [hzero] with x hx
    exact (measureReal_eq_measureReal_iff).1 (sub_eq_zero.1 hx)
  filter_upwards [ProbabilityMeasure.ae_eq_of_forall_apply_ae_eq
    (ν := fun x ↦ ⟨K (T x), inferInstance⟩) (ν' := fun x ↦ ⟨J (T x), inferInstance⟩)
    fun A hA ↦ hmass hA] with x hx
  exact congrArg ProbabilityMeasure.toMeasure hx

end TauCeti

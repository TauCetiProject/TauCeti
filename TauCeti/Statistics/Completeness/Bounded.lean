/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Statistics.Completeness.Basic

import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.CompProdEqIff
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
* `TauCeti.IsBoundedlyCompleteStatistic.ae_kernel_eq`: finite kernels with equal averages under the
  laws of a boundedly complete, almost everywhere measurable statistic agree almost surely if
  the statistic space is countable or the target is countably generated.

The result on conditional means is adapted from
`ae_integral_kernel_eq_of_isBoundedlyCompleteStatistic` in `CKSD/Inference/Sufficiency.lean` of
lean-CKSD (<https://github.com/bjbraams/lean-CKSD>), the one on finite kernels from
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

/-- **Bounded completeness identifies finite kernels.** Suppose `T` is boundedly complete and
almost everywhere measurable under each finite law `P θ`. Assume that the statistic space is
countable or the kernel target is countably generated. If finite kernels `K` and `J` have the
same average `K ∘ₘ (P θ).map T = J ∘ₘ (P θ).map T` for every `θ`, then `K (T x) = J (T x)` for
`P θ`-almost every `x`, for every `θ`. -/
theorem IsBoundedlyCompleteStatistic.ae_kernel_eq [∀ θ, IsFiniteMeasure (P θ)]
    [MeasurableSpace.CountableOrCountablyGenerated S S'] (h : IsBoundedlyCompleteStatistic P T)
    (hT : ∀ θ, AEMeasurable T (P θ)) {K J : Kernel S S'} [IsFiniteKernel K] [IsFiniteKernel J]
    (hKJ : ∀ θ, K ∘ₘ (P θ).map T = J ∘ₘ (P θ).map T) (θ : Θ) :
    ∀ᵐ x ∂P θ, K (T x) = J (T x) := by
  have hmeas (η : Kernel S S') {A : Set S'} (hA : MeasurableSet A) :
      Measurable fun s ↦ (η s).real A := (η.measurable_coe hA).ennreal_toReal
  have hbound (η : Kernel S S') [IsFiniteKernel η] (A : Set S') (s : S) :
      |(η s).real A| ≤ η.bound.toReal := by
    rw [abs_of_nonneg measureReal_nonneg]
    exact ENNReal.toReal_mono η.bound_ne_top (η.measure_le_bound s A)
  have hint (η : Kernel S S') [IsFiniteKernel η] {A : Set S'} (hA : MeasurableSet A) (θ : Θ) :
      Integrable (fun x ↦ (η (T x)).real A) (P θ) :=
    .of_bound ((hmeas η hA).comp_aemeasurable (hT θ)).aestronglyMeasurable η.bound.toReal
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbound η A _)
  have hmean (η : Kernel S S') [IsFiniteKernel η] {A : Set S'} (hA : MeasurableSet A) (θ : Θ) :
      ∫ x, (η (T x)).real A ∂P θ = (η ∘ₘ (P θ).map T).real A := by
    rw [← integral_map (hT θ) (hmeas η hA).aestronglyMeasurable, measureReal_def,
      Measure.bind_apply hA η.aemeasurable]
    exact integral_toReal (η.measurable_coe hA).aemeasurable (.of_forall fun s ↦ measure_lt_top _ _)
  have hmass {A : Set S'} (hA : MeasurableSet A) : ∀ᵐ x ∂P θ, K (T x) A = J (T x) A := by
    have hzero := h.ae_eq_zero (g := fun s ↦ (K s).real A - (J s).real A)
      ((hmeas K hA).sub (hmeas J hA)) ⟨K.bound.toReal + J.bound.toReal, fun s ↦
        (abs_sub _ _).trans (add_le_add (hbound K A s) (hbound J A s))⟩
      (fun θ ↦ by rw [integral_sub (hint K hA θ) (hint J hA θ), hmean K hA, hmean J hA, hKJ θ,
        sub_self]) θ
    filter_upwards [hzero] with x hx
    exact (measureReal_eq_measureReal_iff).1 (sub_eq_zero.1 hx)
  refine ae_of_ae_map (hT θ) (Kernel.ae_eq_of_compProd_eq (κ := K) (η := J) ?_)
  refine Measure.ext_prod fun hs ht ↦ ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((ae_map_iff (hT θ) (measurableSet_eq_fun (K.measurable_coe ht)
      (J.measurable_coe ht))).2 (hmass ht)))

/-- For a complete family of probability laws, a kernel whose averages are probability
measures has mass one almost surely under every law in the family. -/
theorem IsCompleteStatistic.ae_kernel_univ_eq_one [∀ θ, IsProbabilityMeasure (P θ)]
    (hc : IsCompleteStatistic P id) (K : Kernel X S)
    (hK : ∀ θ, IsProbabilityMeasure (K ∘ₘ P θ)) (θ : Θ) : ∀ᵐ x ∂P θ, K x univ = 1 := by
  have hm : Measurable fun x ↦ K x Set.univ := K.measurable_coe .univ
  have hmass (h) : ∫⁻ x, K x Set.univ ∂P h = 1 := by
    have := (hK h).measure_univ
    rwa [Measure.bind_apply .univ K.aemeasurable] at this
  have hfin (h) : ∫⁻ x, K x Set.univ ∂P h ≠ ⊤ := by simp [hmass]
  have hzero := isCompleteStatistic_iff.1 hc
    (fun x ↦ (K x Set.univ).toReal - 1) (by fun_prop) (fun h ↦ by
      have hint := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hfin h)
      refine ⟨hint.sub (integrable_const 1), ?_⟩
      simp only [id]
      rw [integral_sub hint (integrable_const 1),
        integral_toReal hm.aemeasurable (ae_lt_top hm (hfin h)), hmass]
      simp) θ
  filter_upwards [hzero, ae_lt_top hm (hfin θ)] with x hx hx'
  have h1 : (K x Set.univ).toReal = 1 := sub_eq_zero.1 hx
  rw [← ENNReal.ofReal_toReal hx'.ne, h1, ENNReal.ofReal_one]

end TauCeti

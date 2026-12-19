/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Arclength factorization of rectifiable metric curves

A continuous curve of bounded variation on a compact real interval factors through cumulative
variation. The resulting curve is 1-Lipschitz on its length interval and has variation equal to
the parameter difference on every subinterval. The construction collapses constant pieces;
it does not require an inverse to cumulative variation. It also applies to constant curves,
whose length interval is a singleton.
On the unit interval, the cumulative variation of a finite-length path is continuous and factors
through a `1`-Lipschitz map (`TauCeti.continuous_variationOnFromTo_unitInterval`,
`TauCeti.exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval`).
For curves injective on the interior of their parameter interval, cumulative variation induces
an increasing homeomorphism between the original parameter interval and the length interval.
This includes injective arcs and simple closed curves.
On its length interval, the factor is Mathlib's `naturalParameterization`. For any curve of
locally bounded variation on a set `s`, the natural parameterization is `1`-Lipschitz on the image
of `s` under cumulative variation, where it has unit speed
(`LocallyBoundedVariationOn.lipschitzOnWith_naturalParameterization`), since a curve of constant
speed is Lipschitz (`HasConstantSpeedOnWith.lipschitzOnWith`). For a curve continuous on `[a, b]`
that image is the length interval, on which the natural parameterization is therefore
`1`-Lipschitz, hence continuous (`ContinuousOn.lipschitzOnWith_naturalParameterization`,
`ContinuousOn.continuousOn_naturalParameterization`). Where every point of a
set `T` is the cumulative variation of a point of `t ⊆ s`, the natural parameterization is, on `T`,
the curve composed with `Function.invFunOn` of cumulative variation on `t`, which picks for each
point of `T` a preimage in `t`; cumulative variation need not be injective on `t`
(`LocallyBoundedVariationOn.eqOn_naturalParameterization_comp_invFunOn`).

Without injectivity, the variation clock `t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)` is
still strictly increasing and maps `[a, b]` onto `[0, L + (b - a)]`, where `L` is the length of
the curve; its inverse and the curve read through that inverse are 1-Lipschitz.

We use Mathlib's `variationOnFromTo`, its continuity criterion, and the exact variation formula
for composition with a monotone map. Length is always `eVariationOn`; its conversion to a real
parameter is justified by the bounded-variation hypothesis.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows*, second edition, §1.1
  (arclength parametrization of metric curves).
-/

public section

open Set
open scoped ENNReal NNReal

/-- A curve with constant speed is Lipschitz with that speed as its Lipschitz constant. -/
theorem HasConstantSpeedOnWith.lipschitzOnWith {E : Type*} [PseudoEMetricSpace E]
    {f : ℝ → E} {s : Set ℝ} {l : ℝ≥0} (hf : HasConstantSpeedOnWith f s l) :
    LipschitzOnWith l f s := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [edist_comm] using this hy hx (le_of_not_ge hxy)
  have hdist := eVariationOn.edist_le f (s := s ∩ Icc x y)
    ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
  rw [hf hx hy] at hdist
  have hmul : ENNReal.ofReal ((l : ℝ) * (y - x)) =
      (l : ENNReal) * ENNReal.ofReal (y - x) := by
    exact (ENNReal.ofReal_mul l.val_nonneg).trans (by simp)
  simpa only [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    using hdist.trans_eq hmul

/-- The natural parameterization of a curve of locally bounded variation on `s` recovers the
curve at the cumulative variation of each point of `s`. -/
theorem LocallyBoundedVariationOn.naturalParameterization_variationOnFromTo {α E : Type*}
    [LinearOrder α] [TopologicalSpace E] [WeakEMetricSpace E] {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    naturalParameterization f s a (variationOnFromTo f s a b) = f b :=
  edist_eq_zero.mp (edist_naturalParameterization_eq_zero hf ha hb)

/-- The natural parameterization of a curve of locally bounded variation on `s` is `1`-Lipschitz on
the set of cumulative variations from a base point `a ∈ s`, on which it has unit speed. -/
theorem LocallyBoundedVariationOn.lipschitzOnWith_naturalParameterization {α E : Type*}
    [LinearOrder α] [PseudoEMetricSpace E] {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) {a : α} (ha : a ∈ s) :
    LipschitzOnWith 1 (naturalParameterization f s a) (variationOnFromTo f s a '' s) :=
  (has_unit_speed_naturalParameterization f hf ha).lipschitzOnWith

/-- The natural parameterization of a curve of locally bounded variation has the same trace
when restricted to the set of cumulative variations from a base point. -/
@[simp]
theorem LocallyBoundedVariationOn.image_naturalParameterization {α E : Type*}
    [LinearOrder α] [TopologicalSpace E] [WeakEMetricSpace E] {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) {a : α} (ha : a ∈ s) :
    naturalParameterization f s a '' (variationOnFromTo f s a '' s) = f '' s := by
  rw [image_image]
  exact image_congr fun x hx ↦ hf.naturalParameterization_variationOnFromTo ha hx

/-- The natural parameterization of a curve of locally bounded variation on `s` starts, at
parameter `0`, at the value of the curve at the base point. -/
theorem LocallyBoundedVariationOn.naturalParameterization_zero {α E : Type*}
    [LinearOrder α] [TopologicalSpace E] [WeakEMetricSpace E] {f : α → E} {s : Set α}
    (hf : LocallyBoundedVariationOn f s) {a : α} (ha : a ∈ s) :
    naturalParameterization f s a 0 = f a := by
  simpa only [variationOnFromTo.self] using hf.naturalParameterization_variationOnFromTo ha ha

/-- Where every point of `T` is the cumulative variation from `a ∈ s` of a point of `t ⊆ s`, the
natural parameterization of a curve of locally bounded variation on `s` is, on `T`, the curve
composed with `Function.invFunOn` of cumulative variation on `t`, which picks for each point of `T`
a preimage in `t`. Cumulative variation need not be injective on `t`: on a pause of the curve the
chosen preimage may differ from the original parameter, but the curve takes the same value there. -/
theorem LocallyBoundedVariationOn.eqOn_naturalParameterization_comp_invFunOn {α E : Type*}
    [LinearOrder α] [Nonempty α] [TopologicalSpace E] [WeakEMetricSpace E] {f : α → E}
    {s t : Set α} (hf : LocallyBoundedVariationOn f s) {a : α} (ha : a ∈ s) (hts : t ⊆ s)
    {T : Set ℝ} (hsurj : SurjOn (variationOnFromTo f s a) t T) :
    EqOn (naturalParameterization f s a) (f ∘ Function.invFunOn (variationOnFromTo f s a) t) T :=
  fun σ hσ ↦ by
    conv_lhs => rw [← hsurj.rightInvOn_invFunOn hσ]
    exact hf.naturalParameterization_variationOnFromTo ha (hts (hsurj.mapsTo_invFunOn hσ))

namespace BoundedVariationOn

/-- Cumulative variation maps the parameter interval of a continuous rectifiable curve onto its
length interval. -/
theorem image_variationOnFromTo_Icc {X : Type*} [PseudoEMetricSpace X]
    {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
    [TopologicalSpace α] [OrderTopology α] {γ : α → X} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    variationOnFromTo γ (Icc a b) a '' Icc a b = Icc 0 (eVariationOn γ (Icc a b)).toReal := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  rw [ContinuousOn.image_Icc_of_monotoneOn hab
      (hγ.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc
        (left_mem_Icc.mpr hab) subset_rfl hcont)
      (variationOnFromTo.monotoneOn hγ.locallyBoundedVariationOn ha),
    variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab, inter_self]

variable {X : Type*} [MetricSpace X]

/-- The natural parameterization of a curve of bounded variation on `[a, b]` ends, at the length
`L` of the curve, at `γ b`. -/
theorem naturalParameterization_toReal_eVariationOn {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hab : a ≤ b) :
    naturalParameterization γ (Icc a b) a (eVariationOn γ (Icc a b)).toReal = γ b := by
  simpa only [variationOnFromTo.eq_of_le _ _ hab, inter_self] using
    hγ.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo (left_mem_Icc.2 hab)
      (right_mem_Icc.2 hab)

/-- If a curve of bounded variation on `[a, b]` (`a ≤ b`) has equal endpoint values `γ a = γ b`,
then its natural parameterization takes equal values at `0` and at the length of the curve. -/
theorem naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
    {γ : ℝ → X} {a b : ℝ} (hγ : BoundedVariationOn γ (Icc a b)) (hab : a ≤ b)
    (hclosed : γ a = γ b) :
    naturalParameterization γ (Icc a b) a 0 =
      naturalParameterization γ (Icc a b) a (eVariationOn γ (Icc a b)).toReal :=
  (hγ.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.mpr hab)).trans
    (hclosed.trans (hγ.naturalParameterization_toReal_eVariationOn hab).symm)

/-- A continuous rectifiable curve factors through a 1-Lipschitz curve on its length interval.
The factor has exactly the parameter difference as variation on every subinterval, including
when the original curve has pauses or zero length. Values of the factor outside its length
interval are unspecified. -/
theorem exists_arclength_factorization {α : Type*} [ConditionallyCompleteLinearOrder α]
    [DenselyOrdered α] [TopologicalSpace α] [OrderTopology α]
    {γ : α → X} {a b : α} (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    ∃ g : ℝ → X,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn γ (Icc a b)).toReal) ∧
      EqOn (g ∘ variationOnFromTo γ (Icc a b) a) γ (Icc a b) ∧
      ∀ u ∈ Icc 0 (eVariationOn γ (Icc a b)).toReal,
        ∀ v ∈ Icc 0 (eVariationOn γ (Icc a b)).toReal, u ≤ v →
          eVariationOn g (Icc u v) = ENNReal.ofReal (v - u) := by
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hs : ContinuousOn s (Icc a b) :=
    hγ.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc
      (left_mem_Icc.mpr hab) subset_rfl hcont
  have hm : MonotoneOn s (Icc a b) :=
    variationOnFromTo.monotoneOn hγ.locallyBoundedVariationOn ha
  have himage : s '' Icc a b = Icc 0 L := hγ.image_variationOnFromTo_Icc hcont hab
  -- The general variation factorization collapses each constant fibre.
  obtain ⟨g, hg, hfactor⟩ :=
    hγ.locallyBoundedVariationOn.exists_lipschitzOnWith_comp_variationOnFromTo_eqOn ha
  rw [himage] at hg
  -- A monotone right inverse is used only to compare variation on subintervals.
  let ψ := s.invFunOn (Icc a b)
  have hsurj : SurjOn s (Icc a b) (Icc 0 L) := by
    rw [SurjOn, himage]
  have hψs : MapsTo ψ (Icc 0 L) (Icc a b) := hsurj.mapsTo_invFunOn
  have hsψ : RightInvOn ψ s (Icc 0 L) := hsurj.rightInvOn_invFunOn
  have hψmono : MonotoneOn ψ (Icc 0 L) :=
    Function.monotoneOn_of_rightInvOn_of_mapsTo hm hsψ hψs
  refine ⟨g, hg, hfactor, ?_⟩
  intro u hu v hv huv
  have hpu := hψs hu
  have hpv := hψs hv
  have hp := hψmono hu hv huv
  have hsub : Icc (ψ u) (ψ v) ⊆ Icc a b := Icc_subset_Icc hpu.1 hpv.2
  have hsmall : s '' Icc (ψ u) (ψ v) = Icc u v := by
    rw [(hs.mono hsub).image_Icc_of_monotoneOn hp (hm.mono hsub), hsψ hu, hsψ hv]
  have hvar : eVariationOn γ (Icc (ψ u) (ψ v)) = eVariationOn g (Icc u v) := by
    rw [← hsmall, ← eVariationOn.comp_eq_of_monotoneOn g s (hm.mono hsub)]
    exact (eVariationOn.eq_of_eqOn (hfactor.mono hsub)).symm
  have hdiff : v - u = (eVariationOn γ (Icc (ψ u) (ψ v))).toReal := by
    calc
      v - u = s (ψ v) - s (ψ u) := by rw [hsψ hu, hsψ hv]
      _ = variationOnFromTo γ (Icc a b) (ψ u) (ψ v) :=
        variationOnFromTo.sub_right hγ.locallyBoundedVariationOn ha hpv hpu
      _ = (eVariationOn γ (Icc (ψ u) (ψ v))).toReal := by
        rw [variationOnFromTo.eq_of_le _ _ hp, inter_eq_right.mpr hsub]
  rw [hdiff, ENNReal.ofReal_toReal (hγ.mono hsub), hvar]

/-- The arclength factor of a continuous rectifiable curve is unique on its length interval:
a curve `g` with `g ∘ variationOnFromTo γ (Icc a b) a = γ` on `[a, b]` agrees there with the
natural parameterization. -/
theorem eqOn_naturalParameterization {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) {g : ℝ → X}
    (hg : EqOn (g ∘ variationOnFromTo γ (Icc a b) a) γ (Icc a b)) :
    EqOn g (naturalParameterization γ (Icc a b) a) (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  rintro _ ⟨t, ht, rfl⟩
  exact (hg ht).trans <| .symm <|
    hγ.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo (left_mem_Icc.2 hab) ht

/-- The natural parameterization of a curve continuous on `[a, b]` is `1`-Lipschitz on its length
interval. When the curve has unbounded variation on `[a, b]` or `b < a`, the length interval is the
point `0`. -/
theorem _root_.ContinuousOn.lipschitzOnWith_naturalParameterization {γ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  by_cases h : BoundedVariationOn γ (Icc a b) ∧ a ≤ b
  · rw [← h.1.image_variationOnFromTo_Icc hcont h.2]
    exact h.1.locallyBoundedVariationOn.lipschitzOnWith_naturalParameterization
      (left_mem_Icc.2 h.2)
  have hL : (eVariationOn γ (Icc a b)).toReal = 0 := by
    rcases not_and_or.1 h with hγ | hba
    · rw [BoundedVariationOn, not_ne_iff] at hγ
      rw [hγ, ENNReal.toReal_top]
    · rw [eVariationOn.subsingleton γ (by simp [Icc_eq_empty hba]), ENNReal.toReal_zero]
  rw [hL, Icc_self]
  intro x hx y hy
  simp [mem_singleton_iff.1 hx, mem_singleton_iff.1 hy]

/-- The natural parameterization of a curve continuous on `[a, b]` is continuous on its length
interval, being `1`-Lipschitz there (`ContinuousOn.lipschitzOnWith_naturalParameterization`). -/
theorem _root_.ContinuousOn.continuousOn_naturalParameterization {γ : ℝ → X} {a b : ℝ}
    (hcont : ContinuousOn γ (Icc a b)) :
    ContinuousOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
  hcont.lipschitzOnWith_naturalParameterization.continuousOn

/-- The natural parameterization of a continuous rectifiable curve traces, on its length
interval, the same set as the curve on its parameter interval. -/
theorem image_naturalParameterization_Icc {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    naturalParameterization γ (Icc a b) a '' Icc 0 (eVariationOn γ (Icc a b)).toReal =
      γ '' Icc a b := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  exact hγ.locallyBoundedVariationOn.image_naturalParameterization (left_mem_Icc.2 hab)

/-- The natural parameterization of a continuous rectifiable curve traces, on its length
interval written as `[[0, L]]`, the same set as the curve on `[[a, b]]`. -/
theorem image_naturalParameterization_uIcc {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    naturalParameterization γ (Icc a b) a '' uIcc 0 (eVariationOn γ (Icc a b)).toReal =
      γ '' uIcc a b := by
  rw [uIcc_of_le ENNReal.toReal_nonneg, uIcc_of_le hab]
  exact hγ.image_naturalParameterization_Icc hcont hab

/-- The natural parameterization of a continuous rectifiable curve has unit speed on its length
interval. -/
theorem hasUnitSpeedOn_naturalParameterization {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    HasUnitSpeedOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  exact has_unit_speed_naturalParameterization γ hγ.locallyBoundedVariationOn (left_mem_Icc.2 hab)

/-- The natural parameterization of a continuous rectifiable curve has, on its length interval,
the same length as the curve. -/
theorem eVariationOn_naturalParameterization {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    eVariationOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) = eVariationOn γ (Icc a b) := by
  have h := hγ.hasUnitSpeedOn_naturalParameterization hcont hab
    (left_mem_Icc.2 ENNReal.toReal_nonneg) (right_mem_Icc.2 ENNReal.toReal_nonneg)
  rwa [inter_self, NNReal.coe_one, one_mul, sub_zero, ENNReal.ofReal_toReal hγ] at h

/-- For a continuous rectifiable curve injective on the interior of its parameter interval,
cumulative variation is an increasing homeomorphism onto the length interval. The endpoint
values may coincide, and the singleton interval case is included. -/
theorem exists_arclength_homeomorph {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Ioo a b)) (hab : a ≤ b) :
    ∃ e : Icc a b ≃ₜ Icc 0 (eVariationOn γ (Icc a b)).toReal,
      StrictMono e ∧ ∀ t, (e t : ℝ) = variationOnFromTo γ (Icc a b) a t := by
  let s := variationOnFromTo γ (Icc a b) a
  let L := (eVariationOn γ (Icc a b)).toReal
  have hm : StrictMonoOn s (Icc a b) :=
    hγ.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_injOn_Ioo hinj
  have himage : s '' Icc a b = Icc 0 L := hγ.image_variationOnFromTo_Icc hcont hab
  let S : Icc a b → Icc 0 L := fun t ↦ ⟨s t, himage ▸ mem_image_of_mem s t.property⟩
  have hS : StrictMono S := fun t u htu ↦ hm t.property u.property htu
  have hsurj : Function.Surjective S := by
    intro u
    obtain ⟨t, ht, htu⟩ := (himage.symm ▸ u.property : (u : ℝ) ∈ s '' Icc a b)
    exact ⟨⟨t, ht⟩, Subtype.ext htu⟩
  let e := hS.orderIsoOfSurjective S hsurj
  refine ⟨e.toHomeomorph, e.strictMono, ?_⟩
  intro t
  rw [OrderIso.coe_toHomeomorph, StrictMono.coe_orderIsoOfSurjective]

/-- A rectifiable curve injective on the open interval `(a, b)` with `a < b` has strictly positive
total variation. -/
theorem toReal_eVariationOn_pos_of_injOn_Ioo {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hab : a < b) (hinj : InjOn γ (Ioo a b)) :
    0 < (eVariationOn γ (Icc a b)).toReal := by
  have hm := hγ.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_injOn_Ioo
    (c := a) hinj
  simpa only [variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab.le, inter_self] using
    hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

/-- Composing a continuous rectifiable curve with an increasing continuous map onto `[a, b]`
leaves its natural parameterization unchanged on the length interval. -/
theorem eqOn_naturalParameterization_comp_of_monotoneOn {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) {c d : ℝ} {φ : ℝ → ℝ} (hcd : c ≤ d)
    (hφ : ContinuousOn φ (Icc c d)) (hφm : MonotoneOn φ (Icc c d))
    (hφc : φ c = a) (hφd : φ d = b) :
    EqOn (naturalParameterization (γ ∘ φ) (Icc c d) c) (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have hab : a ≤ b := hφc ▸ hφd ▸ hφm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  have himage : φ '' Icc c d = Icc a b := by
    rw [hφ.image_Icc_of_monotoneOn hcd hφm, hφc, hφd]
  have hL : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn _ _ hφm, himage]
  have hγφ : BoundedVariationOn (γ ∘ φ) (Icc c d) := by rwa [BoundedVariationOn, hL]
  have hcontφ : ContinuousOn (γ ∘ φ) (Icc c d) :=
    hcont.comp hφ (himage ▸ mapsTo_image φ (Icc c d))
  rw [← hL]
  refine (hγφ.eqOn_naturalParameterization hcontφ hcd fun t ht ↦ ?_).symm
  have hφt : φ t ∈ Icc a b := himage ▸ mem_image_of_mem φ ht
  rw [Function.comp_apply,
    variationOnFromTo.comp_eq_of_monotoneOn γ φ hφm (left_mem_Icc.2 hcd) ht, himage, hφc,
    hγ.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo (left_mem_Icc.2 hab) hφt,
    Function.comp_apply]

/-- Composing a continuous rectifiable curve with a decreasing continuous map onto `[a, b]`
reverses its natural parameterization on the length interval. -/
theorem eqOn_naturalParameterization_comp_of_antitoneOn {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) {c d : ℝ} {φ : ℝ → ℝ} (hcd : c ≤ d)
    (hφ : ContinuousOn φ (Icc c d)) (hφm : AntitoneOn φ (Icc c d))
    (hφc : φ c = b) (hφd : φ d = a) :
    EqOn (naturalParameterization (γ ∘ φ) (Icc c d) c)
      (fun u ↦ naturalParameterization γ (Icc a b) a ((eVariationOn γ (Icc a b)).toReal - u))
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  have hab : a ≤ b := hφc ▸ hφd ▸ hφm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  have himage : φ '' Icc c d = Icc a b := by
    rw [hφ.image_Icc_of_antitoneOn hcd hφm, hφc, hφd]
  have hL : eVariationOn (γ ∘ φ) (Icc c d) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_antitoneOn _ _ hφm, himage]
  have hγφ : BoundedVariationOn (γ ∘ φ) (Icc c d) := by rwa [BoundedVariationOn, hL]
  have hcontφ : ContinuousOn (γ ∘ φ) (Icc c d) :=
    hcont.comp hφ (himage ▸ mapsTo_image φ (Icc c d))
  rw [← hL]
  refine (hγφ.eqOn_naturalParameterization hcontφ hcd fun t ht ↦ ?_).symm
  have hφt : φ t ∈ Icc a b := himage ▸ mem_image_of_mem φ ht
  have hvar : variationOnFromTo (γ ∘ φ) (Icc c d) c t =
      (eVariationOn γ (Icc a b)).toReal - variationOnFromTo γ (Icc a b) a (φ t) := by
    rw [variationOnFromTo.comp_eq_of_antitoneOn γ φ hφm (left_mem_Icc.2 hcd) ht, himage, hφc,
      ← variationOnFromTo.sub_right hγ.locallyBoundedVariationOn (left_mem_Icc.2 hab)
        (right_mem_Icc.2 hab) hφt, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  rw [Function.comp_apply, hL, hvar, sub_sub_cancel]
  exact hγ.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
    (left_mem_Icc.2 hab) hφt

end BoundedVariationOn

namespace MonotoneOn

/-- If `γ = g ∘ s` on `[a, b]` with `s` monotone, then the values of `γ` on the intervals where
`s` is constant form a countable set: each such interval contains a rational parameter. For
example, the values a curve takes while its cumulative arclength pauses form a countable set. -/
theorem countable_setOf_eq_comp {X : Type*} {γ g : ℝ → X} {s : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn s (Icc a b)) (hfac : EqOn (g ∘ s) γ (Icc a b)) :
    {y | ∃ t ∈ Icc a b, ∃ t' ∈ Icc a b, t < t' ∧ s t = s t' ∧ γ t = y}.Countable := by
  refine (countable_range fun q : ℚ ↦ γ q).mono ?_
  rintro _ ⟨t, ht, t', ht', htt', hst, rfl⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn htt'
  have hqI : (q : ℝ) ∈ Icc a b := ⟨ht.1.trans hq.le, hq'.le.trans ht'.2⟩
  have hsq : s q = s t := le_antisymm (hst ▸ hm hqI ht' hq'.le) (hm ht hqI hq.le)
  exact ⟨q, (hfac hqI).symm.trans ((congrArg g hsq).trans (hfac ht))⟩

end MonotoneOn

/-! ### The variation clock

The strictly increasing clock `t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)`
(`LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_add_sub`) can be inverted on `[a, b]`
even when `γ` is not injective, and both its inverse and the curve read in the new parameter are
1-Lipschitz. -/

namespace BoundedVariationOn

variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {a b : ℝ}

/-- The variation clock of a continuous rectifiable curve maps `[a, b]` onto `[0, L + (b - a)]`,
where `L` is the length of the curve. Both sides are empty when `b < a`. -/
theorem image_variationOnFromTo_add_sub_Icc {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) :
    (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)) '' Icc a b =
      Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba, image_empty, eVariationOn.subsingleton γ subsingleton_empty,
      ENNReal.toReal_zero, zero_add, Icc_eq_empty (by linarith)]
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hV : ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := fun t ht ↦
    (hγ.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff ha ht).mpr (hcont t ht)
  have hτ : ContinuousOn (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)) (Icc a b) :=
    hV.add (continuousOn_id.sub continuousOn_const)
  rw [hτ.image_Icc_of_monotoneOn hab
      (hγ.locallyBoundedVariationOn.strictMonoOn_variationOnFromTo_add_sub ha).monotoneOn,
    variationOnFromTo.self, variationOnFromTo.eq_toReal_eVariationOn_Icc, sub_self, add_zero]

/-- **Lipschitz reparameterization by the variation clock.** Let `γ` be a continuous curve of
bounded variation on `[a, b]` with length `L`, and let `τ t = variationOnFromTo γ (Icc a b) a t +
(t - a)`. Then `τ` has an inverse `σ : [0, L + (b - a)] → [a, b]`, and both `σ` and the
reparameterized curve `γ ∘ σ` are 1-Lipschitz. -/
theorem exists_lipschitzOnWith_one_comp_inverse_variationOnFromTo_add_sub {γ : ℝ → X} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b)) :
    ∃ σ : ℝ → ℝ,
      MapsTo σ (Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a))) (Icc a b) ∧
      LeftInvOn σ (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)) (Icc a b) ∧
      RightInvOn σ (fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a))
        (Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a))) ∧
      LipschitzOnWith 1 σ (Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a))) ∧
      LipschitzOnWith 1 (γ ∘ σ) (Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a))) := by
  set τ := fun t ↦ variationOnFromTo γ (Icc a b) a t + (t - a)
  set J := Icc 0 ((eVariationOn γ (Icc a b)).toReal + (b - a))
  have hγ' := hγ.locallyBoundedVariationOn
  -- Every point of `[a, b]` certifies `a ∈ [a, b]`, the base point of cumulative variation.
  have ha {x : ℝ} (hx : x ∈ Icc a b) : a ∈ Icc a b := left_mem_Icc.mpr (hx.1.trans hx.2)
  have hsurj : SurjOn τ (Icc a b) J := by
    rw [SurjOn, hγ.image_variationOnFromTo_add_sub_Icc hcont]
  have hσ : MapsTo (τ.invFunOn (Icc a b)) J (Icc a b) := hsurj.mapsTo_invFunOn
  have hτσ : RightInvOn (τ.invFunOn (Icc a b)) τ J := hsurj.rightInvOn_invFunOn
  have hinj : InjOn τ (Icc a b) := fun x hx y hy ↦
    (hγ'.strictMonoOn_variationOnFromTo_add_sub (ha hx)).injOn hx hy
  -- Read through `σ`, a parameter increment is a variation increment plus a time increment.
  have hτ {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) : |u - v| =
      |variationOnFromTo γ (Icc a b) a (τ.invFunOn (Icc a b) u) -
        variationOnFromTo γ (Icc a b) a (τ.invFunOn (Icc a b) v)| +
      |τ.invFunOn (Icc a b) u - τ.invFunOn (Icc a b) v| := by
    -- `τ` is a local abbreviation, so the helper's statement is a statement about `τ`.
    have h : |τ (τ.invFunOn (Icc a b) u) - τ (τ.invFunOn (Icc a b) v)| = _ :=
      hγ'.abs_sub_variationOnFromTo_add_sub (ha (hσ hu)) (hσ hu) (hσ hv)
    rwa [hτσ hu, hτσ hv] at h
  refine ⟨τ.invFunOn (Icc a b), hσ, hinj.leftInvOn_invFunOn, hτσ,
    LipschitzOnWith.mk_one fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [Real.dist_eq, Real.dist_eq u v, hτ hu hv]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · -- Bound the extended distance by the increment of cumulative variation, in either order.
    rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, hτ hu hv]
    refine (?_ : _ ≤ ENNReal.ofReal |variationOnFromTo γ (Icc a b) a (τ.invFunOn (Icc a b) u) -
      variationOnFromTo γ (Icc a b) a (τ.invFunOn (Icc a b) v)|).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (abs_nonneg _)))
    rcases le_total (τ.invFunOn (Icc a b) u) (τ.invFunOn (Icc a b) v) with huv | hvu
    · exact (hγ'.edist_le_ofReal_variationOnFromTo_sub (ha (hσ hu)) (hσ hu) (hσ hv) huv).trans
        (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_sub_comm _ _).le))
    · rw [Function.comp_apply, Function.comp_apply, edist_comm]
      exact (hγ'.edist_le_ofReal_variationOnFromTo_sub (ha (hσ hu)) (hσ hv) (hσ hu) hvu).trans
        (ENNReal.ofReal_le_ofReal (le_abs_self _))

end BoundedVariationOn

namespace TauCeti

open scoped unitInterval

/-- A finite-length unit-interval path has bounded variation on `[0, 1]`. -/
private lemma boundedVariationOn_Icc_unitInterval {M : Type*} [PseudoEMetricSpace M]
    {f : I → M} (hfin : eVariationOn f univ < ⊤) :
    BoundedVariationOn f (Icc (0 : I) 1) := by
  rw [← unitInterval.univ_eq_Icc]
  exact ne_of_lt hfin

/-- The cumulative variation of a finite-length unit-interval path is continuous. -/
theorem continuous_variationOnFromTo_unitInterval {M : Type*} [PseudoEMetricSpace M]
    {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) : Continuous (variationOnFromTo p univ 0) := by
  have hbv : BoundedVariationOn p univ := by
    simpa only [unitInterval.univ_eq_Icc] using boundedVariationOn_Icc_unitInterval hfin
  have hcont : ContinuousOn (variationOnFromTo p univ 0) (Icc (0 : I) 1) :=
    hbv.locallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc (mem_univ 0) (subset_univ _)
      p.continuous.continuousOn
  have hcont' : ContinuousOn (variationOnFromTo p univ 0) univ := by
    simpa only [unitInterval.univ_eq_Icc] using hcont
  simpa only [continuousOn_univ] using hcont'

/-- A finite-length unit-interval path factors through its cumulative variation by a `1`-Lipschitz
map, with the endpoint values of the path. -/
theorem exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval {M : Type*}
    [MetricSpace M] {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    ∃ g : ℝ → M,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) ∧
      g 0 = p 0 ∧ g (eVariationOn p univ).toReal = p 1 ∧
      ∀ t : I, g (variationOnFromTo p univ 0 t) = p t := by
  have hbv : BoundedVariationOn p (Icc (0 : I) 1) := boundedVariationOn_Icc_unitInterval hfin
  obtain ⟨g, hgLip, hgEq, -⟩ :=
    BoundedVariationOn.exists_arclength_factorization hbv p.continuous.continuousOn (by simp)
  have hE : (eVariationOn p (Icc (0 : I) 1)).toReal = (eVariationOn p univ).toReal := by
    rw [unitInterval.univ_eq_Icc]
  have hgLip' : LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) := by
    simpa only [hE] using hgLip
  have h0 : variationOnFromTo p (Icc (0 : I) 1) 0 0 = 0 := variationOnFromTo.self p _ 0
  have h1 : variationOnFromTo p (Icc (0 : I) 1) 0 1 = (eVariationOn p univ).toReal := by
    rw [variationOnFromTo.eq_of_le p _ (by simp), inter_self, hE]
  have h0mem : (0 : I) ∈ Icc (0 : I) 1 := left_mem_Icc.mpr (by simp)
  have h1mem : (1 : I) ∈ Icc (0 : I) 1 := right_mem_Icc.mpr (by simp)
  have hg0 : g 0 = p 0 := by simpa [h0] using hgEq h0mem
  have hgL : g (eVariationOn p univ).toReal = p 1 := by simpa [h1] using hgEq h1mem
  refine ⟨g, hgLip', hg0, hgL, ?_⟩
  intro t
  have h := hgEq ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
  rw [← unitInterval.univ_eq_Icc] at h
  exact h

end TauCeti

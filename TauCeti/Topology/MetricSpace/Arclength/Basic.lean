/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import TauCeti.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Normed.MulAction

/-!
# Arclength factorization of rectifiable metric curves

A continuous curve of bounded variation on an interval of a conditionally complete, densely
ordered linear order factors through cumulative variation. The resulting curve is 1-Lipschitz on
its real length interval and has variation equal to the parameter difference on every subinterval.
The construction collapses constant pieces; it does not require an inverse to cumulative variation.
It also applies to constant curves, whose length interval is a singleton.
On the unit interval, a finite-length path factors through a `1`-Lipschitz map
(`BoundedVariationOn.exists_arclength_factorization` with `a = 0`, `b = 1`); cumulative variation
itself is studied in `TauCeti/Topology/EMetricSpace/VariationOnFromTo.lean`. Rescaling such a
factor on `[0, L]` by `L` yields an `L`-Lipschitz map on the unit interval
(`TauCeti.lipschitzWith_comp_mul_unitInterval`).
For curves injective on the interior of their parameter interval, cumulative variation induces
an increasing homeomorphism between the original parameter interval and the length interval.
This includes injective arcs and simple closed curves.
On the length interval the factor is Mathlib's `naturalParameterization`. For any curve of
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

We use Mathlib's `variationOnFromTo`, the continuity criterion
`LocallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc` from
`TauCeti/Topology/EMetricSpace/VariationOnFromTo.lean`, and the exact variation formula for
composition with a monotone map. Length is always `eVariationOn`; its conversion to a real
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

section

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

end

variable {X : Type*} [EMetricSpace X]

section

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α] {Y : Type*} [PseudoEMetricSpace Y]

/-- The arclength factor of a continuous rectifiable curve is unique on its length interval:
a curve `g` with `g ∘ variationOnFromTo γ (Icc a b) a = γ` on `[a, b]` agrees there with the
natural parameterization. -/
theorem eqOn_naturalParameterization {γ : α → Y} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) {g : ℝ → Y}
    (hg : EqOn (g ∘ variationOnFromTo γ (Icc a b) a) γ (Icc a b)) :
    EqOn g (naturalParameterization γ (Icc a b) a) (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  have : Nonempty α := ⟨a⟩
  intro u hu
  unfold naturalParameterization
  simpa only [Function.comp_apply, Function.invFunOn_eq hu] using hg (Function.invFunOn_mem hu)

/-- Curves agreeing on the parameter interval have the same natural parametrization
on the length interval. -/
theorem eqOn_naturalParameterization_of_eqOn {γ γ' : α → Y} {a b : α}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hab : a ≤ b) (h : EqOn γ γ' (Icc a b)) :
    EqOn (naturalParameterization γ (Icc a b) a) (naturalParameterization γ' (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  intro u hu
  rw [← hbv.image_variationOnFromTo_Icc hc hab] at hu
  unfold naturalParameterization
  rw [← variationOnFromTo.eq_of_eqOn h]
  exact h (Function.invFunOn_mem hu)

/-- Even without separation, the natural parametrization takes values in the original trace
throughout the length interval. -/
theorem mapsTo_naturalParameterization_Icc {γ : α → Y} {a b : α}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    MapsTo (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) (γ '' Icc a b) := by
  rw [← hbv.image_variationOnFromTo_Icc hc hab]
  exact fun _ hu ↦ mem_image_of_mem γ (Function.invFunOn_mem hu)

/-- The natural parametrization of a subarc starts at the cumulative length already
traversed when the subarc begins. -/
theorem eqOn_naturalParameterization_Icc {γ : α → X} {a b c d : α}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc c d))
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    EqOn (fun u ↦ naturalParameterization γ (Icc a b) a (variationOnFromTo γ (Icc a b) a c + u))
      (naturalParameterization γ (Icc c d) c) (Icc 0 (eVariationOn γ (Icc c d)).toReal) := by
  have hca := hsub (left_mem_Icc.2 hcd)
  have ha := left_mem_Icc.2 (hca.1.trans hca.2)
  refine (hbv.mono hsub).eqOn_naturalParameterization hc hcd fun t ht ↦ ?_
  have hst := hbv.locallyBoundedVariationOn.variationOnFromTo_eq_add_toReal_eVariationOn_Icc
    ha ((Icc_subset_Icc_right ht.2).trans hsub) ht.1
  simp only [Function.comp_apply, variationOnFromTo.eq_of_le γ (Icc c d) ht.1,
    inter_eq_right.2 (Icc_subset_Icc_right ht.2), ← hst]
  exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ha (hsub ht)

/-- Injectivity on the open interval passes to the interior of the length interval. -/
theorem injOn_naturalParameterization_Ioo {γ : α → Y} {a b : α}
    (hbv : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b))
    (hinj : InjOn γ (Ioo a b)) :
    InjOn (naturalParameterization γ (Icc a b) a) (Ioo 0 (eVariationOn γ (Icc a b)).toReal) := by
  rcases le_or_gt a b with hab | hba
  case inr => simp [Icc_eq_empty_of_lt hba]
  have : Nonempty α := ⟨a⟩
  have hi : Ioo 0 (eVariationOn γ (Icc a b)).toReal ⊆ variationOnFromTo γ (Icc a b) a '' Icc a b :=
    (hbv.image_variationOnFromTo_Icc hc hab).symm ▸ Ioo_subset_Icc_self
  unfold naturalParameterization
  refine hinj.comp ((Function.invFunOn_injOn_image _ _).mono hi) ?_
  intro u hu
  obtain ⟨ht, he⟩ := Function.invFunOn_pos (hi hu)
  refine ⟨ht.1.lt_of_ne fun h ↦ hu.1.ne ?_, ht.2.lt_of_ne fun h ↦ hu.2.ne ?_⟩
  · rwa [← h, variationOnFromTo.self] at he
  · rw [h, variationOnFromTo.eq_toReal_eVariationOn_Icc] at he
    exact he.symm

/-- The natural parameterization of a curve continuous on `[a, b]` is `1`-Lipschitz on its length
interval. When the curve has unbounded variation on `[a, b]` or `b < a`, the length interval is the
point `0`. -/
theorem _root_.ContinuousOn.lipschitzOnWith_naturalParameterization {γ : α → Y} {a b : α}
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
theorem _root_.ContinuousOn.continuousOn_naturalParameterization {γ : α → Y} {a b : α}
    (hcont : ContinuousOn γ (Icc a b)) :
    ContinuousOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) :=
  hcont.lipschitzOnWith_naturalParameterization.continuousOn

/-- The natural parameterization of a continuous rectifiable curve traces, on its length
interval, the same set as the curve on its parameter interval. -/
theorem image_naturalParameterization_Icc {γ : α → X} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    naturalParameterization γ (Icc a b) a '' Icc 0 (eVariationOn γ (Icc a b)).toReal =
      γ '' Icc a b := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  exact hγ.locallyBoundedVariationOn.image_naturalParameterization (left_mem_Icc.2 hab)

/-- The natural parameterization of a continuous rectifiable curve traces, on its length
interval written as `[[0, L]]`, the same set as the curve on `[[a, b]]`. -/
theorem image_naturalParameterization_uIcc {γ : α → X} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    naturalParameterization γ (Icc a b) a '' uIcc 0 (eVariationOn γ (Icc a b)).toReal =
      γ '' uIcc a b := by
  rw [uIcc_of_le ENNReal.toReal_nonneg, uIcc_of_le hab]
  exact hγ.image_naturalParameterization_Icc hcont hab

/-- The natural parameterization of a continuous rectifiable curve has unit speed on its length
interval. -/
theorem hasUnitSpeedOn_naturalParameterization {γ : α → Y} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    HasUnitSpeedOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  rw [← hγ.image_variationOnFromTo_Icc hcont hab]
  exact has_unit_speed_naturalParameterization γ hγ.locallyBoundedVariationOn (left_mem_Icc.2 hab)

/-- The natural parameterization of a continuous rectifiable curve has, on its length interval,
the same length as the curve. -/
theorem eVariationOn_naturalParameterization {γ : α → Y} {a b : α}
    (hγ : BoundedVariationOn γ (Icc a b))
    (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b) :
    eVariationOn (naturalParameterization γ (Icc a b) a)
      (Icc 0 (eVariationOn γ (Icc a b)).toReal) = eVariationOn γ (Icc a b) := by
  have h := hγ.hasUnitSpeedOn_naturalParameterization hcont hab
    (left_mem_Icc.2 ENNReal.toReal_nonneg) (right_mem_Icc.2 ENNReal.toReal_nonneg)
  rwa [inter_self, NNReal.coe_one, one_mul, sub_zero, ENNReal.ofReal_toReal hγ] at h

end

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

/-- Rescaling a `1`-Lipschitz map on the length interval `[0, L]` by `L` gives an `L`-Lipschitz
map on the unit interval, `t ↦ g (L * t)`. -/
theorem lipschitzWith_comp_mul_unitInterval {X : Type*} [PseudoEMetricSpace X] {g : ℝ → X}
    {L : ℝ} (hL : 0 ≤ L) (hg : LipschitzOnWith 1 g (Icc 0 L)) :
    LipschitzWith L.toNNReal (fun t : I ↦ g (L * (t : ℝ))) := by
  have harg : ∀ t : I, L * (t : ℝ) ∈ Icc 0 L := fun t =>
    ⟨mul_nonneg hL (unitInterval.nonneg t), mul_le_of_le_one_right hL (unitInterval.le_one t)⟩
  have hargLip : LipschitzWith L.toNNReal (fun t : I => L * (t : ℝ)) := by
    simpa [Function.comp_def, Real.toNNReal_eq_nnNorm_of_nonneg hL, smul_eq_mul] using
      (lipschitzWith_smul L).comp (LipschitzWith.subtypeVal (Icc (0 : ℝ) 1))
  have hcomp : LipschitzOnWith (1 * L.toNNReal) (g ∘ fun t : I => L * (t : ℝ)) univ :=
    hg.comp hargLip.lipschitzOnWith (by intro t _; exact harg t)
  simpa only [one_mul, Function.comp_def] using lipschitzOnWith_univ.mp hcomp

end TauCeti

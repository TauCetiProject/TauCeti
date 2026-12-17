/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Distance controlled by cumulative variation

Cumulative signed variation controls distances between values of a metric-valued function.
In particular, the function is constant on each fibre of cumulative variation, allowing an
arclength factorization even when the original curve has pauses: where cumulative variation takes
the same value at `x` and `y`, the function is constant on `s ∩ [x, y]`
(`LocallyBoundedVariationOn.eqOn_of_variationOnFromTo_eq`). For locally bounded-variation
functions, continuity of cumulative variation is equivalent to continuity of the function, and on a
closed interval `[c, d] ⊆ s` on which the function is continuous, cumulative variation is continuous
(`LocallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc`). On an interval `[c, x] ⊆ s`
cumulative variation at `x` is its value at `c` plus the variation on `[c, x]`
(`LocallyBoundedVariationOn.variationOnFromTo_eq_add_toReal_eVariationOn_Icc`).

The file also records that cumulative variation only depends on the function on `s`
(`variationOnFromTo.eq_of_eqOn`), and the antitone counterpart
`variationOnFromTo.comp_eq_of_antitoneOn` of Mathlib's `variationOnFromTo.comp_eq_of_monotoneOn`.
Any two lower (resp. upper) bounds of `s` give the same cumulative variation
(`variationOnFromTo.eq_of_mem_lowerBounds`, `variationOnFromTo.eq_of_mem_upperBounds`).

Cumulative variation on a subsingleton set vanishes (`variationOnFromTo.eq_zero_of_subsingleton`),
and on `Icc a b` the cumulative variation from `a` to `b` is the total variation
(`variationOnFromTo.eq_toReal_eVariationOn_Icc`).

On the unit interval, the cumulative variation of a finite-length path is continuous, its image is
`[0, L]`, and the path factors through it by a 1-Lipschitz map
(`TauCeti.variationOnFromTo_unitInterval_one`,
`TauCeti.continuous_variationOnFromTo_unitInterval`,
`TauCeti.variationOnFromTo_unitInterval_mem_Icc`,
`TauCeti.variationOnFromTo_unitInterval_image_eq_Icc` and
`TauCeti.exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval`).

For real-parameter curves, adding the parameter to cumulative variation gives the strictly
increasing variation clock `t ↦ variationOnFromTo γ s a t + (t - a)`
(`LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_add_sub`), whose increments split as
the increments of cumulative variation plus those of the parameter
(`LocallyBoundedVariationOn.abs_sub_variationOnFromTo_add_sub`).
-/

public section

open Filter Set

namespace variationOnFromTo

variable {α β E : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E]

/-- Cumulative signed variation only depends on the function on `s`. -/
protected theorem eq_of_eqOn {f f' : α → E} {s : Set α} (h : EqOn f f' s) :
    variationOnFromTo f s = variationOnFromTo f' s := by
  funext a b
  rcases le_total a b with hab | hba
  · rw [variationOnFromTo.eq_of_le _ _ hab, variationOnFromTo.eq_of_le _ _ hab,
      eVariationOn.eq_of_eqOn (h.mono inter_subset_left)]
  · rw [variationOnFromTo.eq_of_ge _ _ hba, variationOnFromTo.eq_of_ge _ _ hba,
      eVariationOn.eq_of_eqOn (h.mono inter_subset_left)]

/-- Composing with an antitone map reverses the endpoints of cumulative signed variation. -/
protected theorem comp_eq_of_antitoneOn (f : α → E) {t : Set β} (φ : β → α)
    (hφ : AntitoneOn φ t) {x y : β} (hx : x ∈ t) (hy : y ∈ t) :
    variationOnFromTo (f ∘ φ) t x y = variationOnFromTo f (φ '' t) (φ y) (φ x) := by
  rcases le_total x y with h | h
  · rw [variationOnFromTo.eq_of_le _ _ h, variationOnFromTo.eq_of_le _ _ (hφ hx hy h),
      eVariationOn.comp_inter_Icc_eq_of_antitoneOn f φ hφ hx hy]
  · rw [variationOnFromTo.eq_of_ge _ _ h, variationOnFromTo.eq_of_ge _ _ (hφ hy hx h),
      eVariationOn.comp_inter_Icc_eq_of_antitoneOn f φ hφ hy hx]

/-- For a function of bounded variation on `s`, two cumulative variations from the same base point
differ by at most the total variation on `s`. The base point and the two endpoints are arbitrary. -/
protected theorem abs_sub_le_eVariationOn {f : α → E} {s : Set α}
    (hf : BoundedVariationOn f s) {a x y : α} :
    |variationOnFromTo f s a x - variationOnFromTo f s a y| ≤ (eVariationOn f s).toReal := by
  -- every cumulative variation from `a` lies between minus the variation on the part of `s` below
  -- `a` and the variation on the part above `a`, and these two variations add up to at most the
  -- total
  have hLR : (eVariationOn f (s ∩ Iic a)).toReal + (eVariationOn f (s ∩ Ici a)).toReal ≤
      (eVariationOn f s).toReal := by
    rw [← ENNReal.toReal_add (hf.mono inter_subset_left) (hf.mono inter_subset_left)]
    exact ENNReal.toReal_mono hf <| (eVariationOn.add_le_union f (s := s ∩ Iic a)
      (t := s ∩ Ici a) fun _ hu _ hv ↦ hu.2.trans hv.2).trans <|
        eVariationOn.mono f (union_subset inter_subset_left inter_subset_left)
  have hmem (z : α) : -(eVariationOn f (s ∩ Iic a)).toReal ≤ variationOnFromTo f s a z ∧
      variationOnFromTo f s a z ≤ (eVariationOn f (s ∩ Ici a)).toReal := by
    rcases le_total a z with h | h
    · rw [variationOnFromTo.eq_of_le f s h]
      exact ⟨(neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg,
        ENNReal.toReal_mono (hf.mono inter_subset_left)
          (eVariationOn.mono f (inter_subset_inter_right s Icc_subset_Ici_self))⟩
    · rw [variationOnFromTo.eq_of_ge f s h]
      exact ⟨neg_le_neg (ENNReal.toReal_mono (hf.mono inter_subset_left)
          (eVariationOn.mono f (inter_subset_inter_right s Icc_subset_Iic_self))),
        (neg_nonpos.2 ENNReal.toReal_nonneg).trans ENNReal.toReal_nonneg⟩
  obtain ⟨hx₁, hx₂⟩ := hmem x
  obtain ⟨hy₁, hy₂⟩ := hmem y
  rw [abs_le]
  constructor <;> linarith

/-- The extended diameter of the set of cumulative variations from any base point is at most the
total variation on `s`. -/
protected theorem ediam_image_le (f : α → E) {s : Set α} (a : α) :
    Metric.ediam (variationOnFromTo f s a '' s) ≤ eVariationOn f s := by
  by_cases hf : BoundedVariationOn f s
  swap
  · rw [BoundedVariationOn, not_ne_iff] at hf
    exact hf ▸ le_top
  refine Metric.ediam_image_le_iff.2 fun x _ y _ ↦ ?_
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal (variationOnFromTo.abs_sub_le_eVariationOn hf)

/-- Replacing one lower bound `a` of `s` as base point by another lower bound `c` does not change
the cumulative signed variation. -/
protected theorem eq_of_mem_lowerBounds {f : α → E} {s : Set α} {a c : α}
    (ha : a ∈ lowerBounds s) (hc : c ∈ lowerBounds s) :
    variationOnFromTo f s a = variationOnFromTo f s c := by
  wlog h : c ≤ a generalizing a c
  · exact (this hc ha (le_of_not_ge h)).symm
  symm
  have hz : ∀ p q, q ≤ a → eVariationOn f (s ∩ Icc p q) = 0 := fun p q hq =>
    eVariationOn.subsingleton f fun y hy z hz =>
      (le_antisymm (hy.2.2.trans hq) (ha hy.1)).trans (le_antisymm (hz.2.2.trans hq) (ha hz.1)).symm
  funext x
  rcases le_or_gt a x with hx | hx
  · rw [variationOnFromTo.eq_of_le _ _ (h.trans hx), variationOnFromTo.eq_of_le _ _ hx]
    have hs : s ∩ Icc c x = s ∩ Icc a x := Set.ext fun y =>
      ⟨fun hy => ⟨hy.1, ha hy.1, hy.2.2⟩, fun hy => ⟨hy.1, h.trans hy.2.1, hy.2.2⟩⟩
    rw [hs]
  · rw [variationOnFromTo.eq_of_ge _ _ hx.le, hz _ _ le_rfl]
    rcases le_total c x with hcx | hxc
    · rw [variationOnFromTo.eq_of_le _ _ hcx, hz _ _ hx.le, ENNReal.toReal_zero, neg_zero]
    · rw [variationOnFromTo.eq_of_ge _ _ hxc, hz _ _ h]

/-- Replacing one upper bound `b` of `s` as base point by another upper bound `c` does not change
the cumulative signed variation. -/
protected theorem eq_of_mem_upperBounds {f : α → E} {s : Set α} {b c : α}
    (hb : b ∈ upperBounds s) (hc : c ∈ upperBounds s) :
    variationOnFromTo f s b = variationOnFromTo f s c := by
  wlog h : b ≤ c generalizing b c
  · exact (this hc hb (le_of_not_ge h)).symm
  symm
  have hz : ∀ p q, b ≤ p → eVariationOn f (s ∩ Icc p q) = 0 := fun p q hp =>
    eVariationOn.subsingleton f fun y hy z hz =>
      (le_antisymm (hb hy.1) (hp.trans hy.2.1)).trans (le_antisymm (hb hz.1) (hp.trans hz.2.1)).symm
  funext x
  rcases le_or_gt x b with hx | hx
  · rw [variationOnFromTo.eq_of_ge _ _ (hx.trans h), variationOnFromTo.eq_of_ge _ _ hx]
    have hs : s ∩ Icc x c = s ∩ Icc x b := Set.ext fun y =>
      ⟨fun hy => ⟨hy.1, hy.2.1, hb hy.1⟩, fun hy => ⟨hy.1, hy.2.1, hy.2.2.trans h⟩⟩
    rw [hs]
  · rw [variationOnFromTo.eq_of_le _ _ hx.le, hz _ _ le_rfl]
    rcases le_total c x with hcx | hxc
    · rw [variationOnFromTo.eq_of_le _ _ hcx, hz _ _ h]
    · rw [variationOnFromTo.eq_of_ge _ _ hxc, hz _ _ hx.le, ENNReal.toReal_zero, neg_zero]

/-- Cumulative signed variation on a subsingleton set vanishes. -/
protected theorem eq_zero_of_subsingleton (f : α → E) {s : Set α} (hs : s.Subsingleton)
    (a b : α) : variationOnFromTo f s a b = 0 := by
  rcases le_total a b with hab | hba
  · rw [variationOnFromTo.eq_of_le _ _ hab,
      eVariationOn.subsingleton f (hs.anti inter_subset_left), ENNReal.toReal_zero]
  · rw [variationOnFromTo.eq_of_ge _ _ hba,
      eVariationOn.subsingleton f (hs.anti inter_subset_left), ENNReal.toReal_zero, neg_zero]

/-- On `Icc a b`, the cumulative variation from `a` to `b` is the total variation on `Icc a b`;
both sides vanish when `b < a`. -/
protected theorem eq_toReal_eVariationOn_Icc (f : α → E) (a b : α) :
    variationOnFromTo f (Icc a b) a b = (eVariationOn f (Icc a b)).toReal := by
  rcases le_or_gt a b with hab | hba
  · rw [variationOnFromTo.eq_of_le _ _ hab, inter_self]
  · rw [Icc_eq_empty_of_lt hba, variationOnFromTo.eq_zero_of_subsingleton f subsingleton_empty,
      eVariationOn.subsingleton f subsingleton_empty, ENNReal.toReal_zero]

end variationOnFromTo

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [TopologicalSpace X] [WeakPseudoEMetricSpace X]
  {f : α → X} {s : Set α}

/-- The extended distance between two values at ordered points of `s` is at most the increase of
the cumulative signed variation between them. -/
theorem edist_le_ofReal_variationOnFromTo_sub (hf : LocallyBoundedVariationOn f s)
    {a x y : α} (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    edist (f x) (f y) ≤
      ENNReal.ofReal (variationOnFromTo f s a y - variationOnFromTo f s a x) := by
  rw [variationOnFromTo.sub_right hf ha hy hx, variationOnFromTo.eq_of_le _ _ hxy,
    ENNReal.ofReal_toReal (hf x y hx hy)]
  exact eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩

/-- On an interval `[c, x] ⊆ s`, `c ≤ x`, the cumulative variation from `a ∈ s` at `x` is its value
at `c` plus the variation on `[c, x]`. -/
theorem variationOnFromTo_eq_add_toReal_eVariationOn_Icc (hf : LocallyBoundedVariationOn f s)
    {a c x : α} (ha : a ∈ s) (hcx : Icc c x ⊆ s) (hle : c ≤ x) :
    variationOnFromTo f s a x = variationOnFromTo f s a c + (eVariationOn f (Icc c x)).toReal := by
  rw [← variationOnFromTo.add hf ha (hcx (left_mem_Icc.2 hle)) (hcx (right_mem_Icc.2 hle)),
    variationOnFromTo.eq_of_le _ _ hle, inter_eq_right.2 hcx]

end LocallyBoundedVariationOn

/-! ### The variation clock

Adding the parameter to cumulative variation gives the strictly increasing clock
`t ↦ variationOnFromTo γ s a t + (t - a)`. Unlike cumulative variation alone, it does not stop
while the curve pauses. -/

namespace LocallyBoundedVariationOn

variable {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X] {γ : ℝ → X} {s : Set ℝ}
  {a : ℝ}

/-- The variation clock `t ↦ variationOnFromTo γ s a t + (t - a)` of a curve of locally bounded
variation is strictly increasing on `s`. -/
theorem strictMonoOn_variationOnFromTo_add_sub (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) : StrictMonoOn (fun t ↦ variationOnFromTo γ s a t + (t - a)) s := by
  intro x hx y hy hxy
  have := variationOnFromTo.monotoneOn hγ ha hx hy hxy.le
  dsimp only
  linarith

/-- The increment of the variation clock is the increment of cumulative variation plus the
increment of the parameter, in absolute value. -/
theorem abs_sub_variationOnFromTo_add_sub (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    |(variationOnFromTo γ s a x + (x - a)) - (variationOnFromTo γ s a y + (y - a))| =
      |variationOnFromTo γ s a x - variationOnFromTo γ s a y| + |x - y| := by
  rcases le_total x y with hxy | hyx
  · have := variationOnFromTo.monotoneOn hγ ha hx hy hxy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have := variationOnFromTo.monotoneOn hγ ha hy hx hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

end LocallyBoundedVariationOn

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [PseudoMetricSpace X]
  {f : α → X} {s : Set α}

/-- Distances between values are bounded by the difference of cumulative signed variations. -/
theorem dist_le_abs_sub_variationOnFromTo (hf : LocallyBoundedVariationOn f s)
    {a x y : α} (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ |variationOnFromTo f s a x - variationOnFromTo f s a y| := by
  rw [variationOnFromTo.sub_right hf ha hx hy]
  rcases le_total x y with hxy | hyx
  · rw [variationOnFromTo.eq_of_ge _ _ hxy, abs_neg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact (hf x y hx hy).dist_le ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
  · rw [variationOnFromTo.eq_of_le _ _ hyx, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (hf y x hy hx).dist_le ⟨hx, hyx, le_rfl⟩ ⟨hy, le_rfl, hyx⟩

end LocallyBoundedVariationOn

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [PseudoEMetricSpace X] {f : α → X} {s : Set α}

/-- Cumulative variation of a locally bounded-variation function is continuous at exactly the
points where the original function is continuous, relative to the same set. -/
theorem continuousWithinAt_variationOnFromTo_iff
    (hf : LocallyBoundedVariationOn f s) {a x : α} (ha : a ∈ s) (hx : x ∈ s) :
    ContinuousWithinAt (variationOnFromTo f s a) s x ↔ ContinuousWithinAt f s x := by
  constructor
  · intro h
    simp only [ContinuousWithinAt, tendsto_iff_edist_tendsto_0] at h ⊢
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (by simp)
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [eDist_eq_eNorm_sub, variationOnFromTo.sub_right hf ha hy hx]
    rcases le_total x y with hxy | hyx
    · simpa [variationOnFromTo.eq_of_le _ _ hxy, Real.eNorm_toReal (hf x y hx hy)] using
        eVariationOn.edist_le f (s := s ∩ Icc x y) ⟨hy, hxy, le_rfl⟩ ⟨hx, le_rfl, hxy⟩
    · simpa [variationOnFromTo.eq_of_ge _ _ hyx, Real.eNorm_toReal (hf y x hy hx)] using
        eVariationOn.edist_le f (s := s ∩ Icc y x) ⟨hy, le_rfl, hyx⟩ ⟨hx, hyx, le_rfl⟩
  · intro h
    apply continuousWithinAt_iff_continuous_left'_right'.mpr
    constructor
    · have hv := hf.tendsto_eVariationOn_Icc_left (h.mono inter_subset_left) hx
      simp only [edist_self] at hv
      have H := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv).const_sub
        (variationOnFromTo f s a x)
      simp only [ENNReal.toReal_zero, sub_zero] at H
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply]
      rw [← variationOnFromTo.eq_of_le f s hy.2.le,
        variationOnFromTo.sub_left hf ha hx hy.1]
    · have hv := hf.tendsto_eVariationOn_Icc_right (h.mono inter_subset_left) hx
      simp only [edist_self] at hv
      have H := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv).const_add
        (variationOnFromTo f s a x)
      simp only [ENNReal.toReal_zero, add_zero] at H
      apply H.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [Function.comp_apply]
      rw [← variationOnFromTo.eq_of_le f s hy.2.le,
        variationOnFromTo.add hf ha hx hy.1]

/-- On a closed interval `[c, d] ⊆ s` on which a function of locally bounded variation on `s` is
continuous, its cumulative variation from a basepoint `a ∈ s` is continuous. Only continuity
within `[c, d]` is asked, not within `s`: on `[c, d]` the cumulative variation is its value at `c`
plus the cumulative variation within `[c, d]` from `c`. -/
theorem continuousOn_variationOnFromTo_Icc (hf : LocallyBoundedVariationOn f s) {a c d : α}
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hcont : ContinuousOn f (Icc c d)) :
    ContinuousOn (variationOnFromTo f s a) (Icc c d) := by
  intro x hx
  have hc : c ∈ Icc c d := left_mem_Icc.2 (hx.1.trans hx.2)
  have hf' : LocallyBoundedVariationOn f (Icc c d) := fun y z hy hz ↦
    (hf y z (hcd hy) (hcd hz)).mono (inter_subset_inter_left _ hcd)
  -- On `[c, d]` both cumulative variations add the variation on `[c, y]` to their value at `c`.
  have heq : EqOn (fun y ↦ variationOnFromTo f s a c + variationOnFromTo f (Icc c d) c y)
      (variationOnFromTo f s a) (Icc c d) := fun y hy ↦ by
    have hcy : Icc c y ⊆ Icc c d := Icc_subset_Icc_right hy.2
    dsimp only
    rw [hf.variationOnFromTo_eq_add_toReal_eVariationOn_Icc ha (hcy.trans hcd) hy.1,
      hf'.variationOnFromTo_eq_add_toReal_eVariationOn_Icc hc hcy hy.1, variationOnFromTo.self,
      zero_add]
  exact (continuousWithinAt_const.add ((hf'.continuousWithinAt_variationOnFromTo_iff hc hx).2
    (hcont x hx))).congr (fun y hy ↦ (heq hy).symm) (heq hx).symm

end LocallyBoundedVariationOn

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [MetricSpace X]
  {f : α → X} {s : Set α}

/-- A metric-valued function with locally bounded variation factors through its cumulative
signed variation by a 1-Lipschitz map on the image of that variation. -/
theorem exists_lipschitzOnWith_comp_variationOnFromTo_eqOn
    (hf : LocallyBoundedVariationOn f s) {a : α} (ha : a ∈ s) :
    ∃ g : ℝ → X,
      LipschitzOnWith 1 g (variationOnFromTo f s a '' s) ∧
      EqOn (g ∘ variationOnFromTo f s a) f s := by
  let : Nonempty α := ⟨a⟩
  let v := variationOnFromTo f s a
  let ψ := v.invFunOn s
  have hψ : MapsTo ψ (v '' s) s := (surjOn_image v s).mapsTo_invFunOn
  have hvψ : RightInvOn ψ v (v '' s) := (surjOn_image v s).rightInvOn_invFunOn
  have hbound {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
      dist (f x) (f y) ≤ |v x - v y| :=
    hf.dist_le_abs_sub_variationOnFromTo ha hx hy
  refine ⟨f ∘ ψ, LipschitzOnWith.mk_one ?_, ?_⟩
  · intro u hu w hw
    simpa only [Function.comp_apply, hvψ hu, hvψ hw, Real.dist_eq] using
      hbound (hψ hu) (hψ hw)
  · intro x hx
    have hvx : v x ∈ v '' s := mem_image_of_mem v hx
    have hdist := hbound (hψ hvx) hx
    rw [hvψ hvx, sub_self, abs_zero] at hdist
    exact dist_le_zero.mp hdist

end LocallyBoundedVariationOn

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [TopologicalSpace X] [WeakEMetricSpace X]
  {f : α → X} {s : Set α}

/-- Where its cumulative variation from `a ∈ s` takes the same value at `x ∈ s` and at `y ∈ s`, a
function of locally bounded variation on `s` is constant on `s ∩ [x, y]`. -/
theorem eqOn_of_variationOnFromTo_eq (hf : LocallyBoundedVariationOn f s) {a x y : α}
    (ha : a ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (h : variationOnFromTo f s a x = variationOnFromTo f s a y) :
    EqOn f (fun _ ↦ f x) (s ∩ Icc x y) := by
  rintro u ⟨hu, hxu, huy⟩
  have hm := variationOnFromTo.monotoneOn hf ha
  have hd := hf.edist_le_ofReal_variationOnFromTo_sub ha hx hu hxu
  rw [le_antisymm ((hm hu hy huy).trans_eq h.symm) (hm hx hu hxu), sub_self,
    ENNReal.ofReal_zero] at hd
  exact (edist_le_zero.mp hd).symm

/-- Cumulative signed variation is strictly increasing on a set where the original function
is injective. -/
theorem strictMonoOn_variationOnFromTo (hf : LocallyBoundedVariationOn f s)
    {a : α} (ha : a ∈ s) (hinj : InjOn f s) :
    StrictMonoOn (variationOnFromTo f s a) s := fun _ hx _ hy hxy ↦
  lt_of_le_of_ne (variationOnFromTo.monotoneOn hf ha hx hy hxy.le) fun heq ↦
    hxy.ne (hinj hx hy (hf.eqOn_of_variationOnFromTo_eq ha hx hy heq ⟨hy, hxy.le, le_rfl⟩).symm)

end LocallyBoundedVariationOn

namespace LocallyBoundedVariationOn

variable {α X : Type*} [LinearOrder α] [DenselyOrdered α] [TopologicalSpace X]
  [WeakEMetricSpace X] {f : α → X} {a b c : α}

/-- Injectivity on the interior of an interval makes cumulative variation strictly increasing
on the closed interval. Thus equal endpoint values do not obstruct the arclength coordinate. -/
theorem strictMonoOn_variationOnFromTo_of_injOn_Ioo
    (hf : LocallyBoundedVariationOn f (Icc a b)) (hinj : InjOn f (Ioo a b)) :
    StrictMonoOn (variationOnFromTo f (Icc a b) c) (Icc a b) := by
  rcases (Icc a b).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · intro x hx
    rw [h0] at hx
    exact hx.elim
  have hab : a ≤ b := hz.1.trans hz.2
  -- A base point outside `Icc a b` gives the same values as the nearest endpoint.
  obtain ⟨c', hc, hcc⟩ : ∃ c' ∈ Icc a b,
      variationOnFromTo f (Icc a b) c = variationOnFromTo f (Icc a b) c' := by
    rcases lt_or_ge c a with h | h
    · exact ⟨a, left_mem_Icc.2 hab,
        variationOnFromTo.eq_of_mem_lowerBounds (fun _ hy => h.le.trans hy.1) fun _ hy => hy.1⟩
    · rcases le_or_gt c b with h' | h'
      · exact ⟨c, ⟨h, h'⟩, rfl⟩
      · exact ⟨b, right_mem_Icc.2 hab,
          variationOnFromTo.eq_of_mem_upperBounds (fun _ hy => hy.2.trans h'.le) fun _ hy => hy.2⟩
  rw [hcc]
  have hm := variationOnFromTo.monotoneOn hf hc
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hm hx hy hxy.le) fun heq ↦ ?_
  -- A flat cumulative variation would identify two distinct interior values of the curve.
  have hconst := hf.eqOn_of_variationOnFromTo_eq hc hx hy heq
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  obtain ⟨v, huv, hvy⟩ := exists_between huy
  have hu : u ∈ Icc a b := ⟨hx.1.trans hxu.le, huy.le.trans hy.2⟩
  have hv : v ∈ Icc a b := ⟨hu.1.trans huv.le, hvy.le.trans hy.2⟩
  exact huv.ne (hinj ⟨hx.1.trans_lt hxu, huy.trans_le hy.2⟩ ⟨hu.1.trans_lt huv, hvy.trans_le hy.2⟩
    ((hconst ⟨hu, hxu.le, huy.le⟩).trans (hconst ⟨hv, (hxu.trans huv).le, hvy.le⟩).symm))

end LocallyBoundedVariationOn

namespace TauCeti

open scoped unitInterval

section UnitIntervalVariation

variable {M : Type*} [PseudoEMetricSpace M]

/-- A finite-length path has locally bounded variation on the unit interval. -/
private lemma locallyBoundedVariationOn_of_eVariationOn_lt_top {f : I → M}
    (hfin : eVariationOn f univ < ⊤) : LocallyBoundedVariationOn f univ :=
  (show BoundedVariationOn f univ from ne_of_lt hfin).locallyBoundedVariationOn

/-- The cumulative variation of a finite-length path at `1` equals its total length. -/
theorem variationOnFromTo_unitInterval_one {f : I → M} (hfin : eVariationOn f univ < ⊤) :
    variationOnFromTo f univ 0 1 = (eVariationOn f univ).toReal := by
  have h01 : (0 : I) ≤ 1 := by simp
  have htop : eVariationOn f univ ≠ ⊤ := ne_of_lt hfin
  have hL : eVariationOn f univ = ENNReal.ofReal (eVariationOn f univ).toReal :=
    (ENNReal.ofReal_toReal htop).symm
  rw [variationOnFromTo.eq_of_le f univ h01, unitInterval.univ_eq_Icc.symm, inter_univ, hL,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- The cumulative variation of a finite-length path is continuous on the unit interval. -/
theorem continuous_variationOnFromTo_unitInterval {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    Continuous (variationOnFromTo p univ 0) := by
  have hlbv := locallyBoundedVariationOn_of_eVariationOn_lt_top hfin
  have hvcont : ContinuousOn (variationOnFromTo p univ 0) (Icc (0 : I) 1) :=
    hlbv.continuousOn_variationOnFromTo_Icc (f := p) (s := univ) (a := 0) (c := 0) (d := 1)
      (mem_univ 0) (subset_univ _) (p.continuous.continuousOn.mono (subset_univ _))
  simpa only [← unitInterval.univ_eq_Icc, continuousOn_univ] using hvcont

/-- The cumulative variation of a finite-length path takes values between zero and its total
length. -/
theorem variationOnFromTo_unitInterval_mem_Icc {f : I → M}
    (hfin : eVariationOn f univ < ⊤) (t : I) :
    variationOnFromTo f univ 0 t ∈ Icc 0 (eVariationOn f univ).toReal := by
  have hlbv := locallyBoundedVariationOn_of_eVariationOn_lt_top hfin
  have hv0 : variationOnFromTo f univ 0 0 = 0 := variationOnFromTo.self f univ 0
  have hv1 : variationOnFromTo f univ 0 1 = (eVariationOn f univ).toReal :=
    variationOnFromTo_unitInterval_one hfin
  have hvmono : MonotoneOn (variationOnFromTo f univ 0) univ :=
    variationOnFromTo.monotoneOn hlbv (mem_univ 0)
  constructor
  · calc (0 : ℝ) = variationOnFromTo f univ 0 0 := hv0.symm
      _ ≤ variationOnFromTo f univ 0 t :=
        hvmono (mem_univ 0) (mem_univ t) unitInterval.nonneg'
  · calc variationOnFromTo f univ 0 t ≤ variationOnFromTo f univ 0 1 :=
        hvmono (mem_univ t) (mem_univ 1) unitInterval.le_one'
      _ = (eVariationOn f univ).toReal := hv1

/-- The range of the cumulative variation of a finite-length path is the interval from zero to
its total length. -/
theorem variationOnFromTo_unitInterval_image_eq_Icc {p : C(I, M)} (hfin : eVariationOn p univ < ⊤) :
    variationOnFromTo p univ 0 '' univ = Icc 0 (eVariationOn p univ).toReal := by
  have h01 : (0 : I) ≤ 1 := by simp
  have hv0 : variationOnFromTo p univ 0 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : variationOnFromTo p univ 0 1 = (eVariationOn p univ).toReal :=
    variationOnFromTo_unitInterval_one hfin
  have hvcont : ContinuousOn (variationOnFromTo p univ 0) (Icc (0 : I) 1) :=
    (continuous_variationOnFromTo_unitInterval hfin).continuousOn
  apply Set.Subset.antisymm
  · rintro _ ⟨t, -, rfl⟩
    exact variationOnFromTo_unitInterval_mem_Icc hfin t
  · intro u hu
    have hsub : Icc (variationOnFromTo p univ 0 0) (variationOnFromTo p univ 0 1) ⊆
        variationOnFromTo p univ 0 '' Icc (0 : I) 1 :=
      intermediate_value_Icc h01 hvcont
    rw [hv0, hv1] at hsub
    have := hsub hu
    rwa [unitInterval.univ_eq_Icc.symm] at this

end UnitIntervalVariation

section UnitIntervalVariationMetric

variable {M : Type*} [MetricSpace M]

/-- A finite-length path factors through its cumulative variation by a `1`-Lipschitz map. -/
theorem exists_lipschitzOnWith_one_comp_variationOnFromTo_eq_unitInterval {p : C(I, M)}
    (hfin : eVariationOn p univ < ⊤) :
    ∃ g : ℝ → M,
      LipschitzOnWith 1 g (Icc 0 (eVariationOn p univ).toReal) ∧
      g 0 = p 0 ∧ g (eVariationOn p univ).toReal = p 1 ∧
      ∀ t : I, g (variationOnFromTo p univ 0 t) = p t := by
  let L : ℝ := (eVariationOn p univ).toReal
  let v : I → ℝ := variationOnFromTo p univ 0
  have hlbv := locallyBoundedVariationOn_of_eVariationOn_lt_top hfin
  have hv0 : v 0 = 0 := variationOnFromTo.self p univ 0
  have hv1 : v 1 = L := variationOnFromTo_unitInterval_one hfin
  have hv_image : v '' univ = Icc 0 L := variationOnFromTo_unitInterval_image_eq_Icc hfin
  obtain ⟨g, hgLip, hgEq⟩ :=
    hlbv.exists_lipschitzOnWith_comp_variationOnFromTo_eqOn (f := p) (s := univ) (a := 0)
      (mem_univ 0)
  have hgLip' : LipschitzOnWith 1 g (Icc 0 L) := by
    rw [← hv_image]
    exact hgLip
  have hg0 : g 0 = p 0 := by
    have h := hgEq (mem_univ (0 : I))
    simpa [v, hv0] using h
  have hgL : g L = p 1 := by
    have h := hgEq (mem_univ (1 : I))
    simpa [v, hv1] using h
  refine ⟨g, hgLip', hg0, hgL, ?_⟩
  intro t
  exact hgEq (mem_univ t)

end UnitIntervalVariationMetric

end TauCeti

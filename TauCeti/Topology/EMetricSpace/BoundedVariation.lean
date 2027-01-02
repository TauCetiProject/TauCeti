/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IsLUB
import TauCeti.Order.Fin.Clamp
import TauCeti.Topology.Order.LeftRightLim
import TauCeti.Topology.Order.ProjIcc

/-!
# Limits of total variation bounds

This file transfers eventual upper bounds on the total variations of a family of maps to a
`liminf` bound on the total variation of a pointwise limit. It also computes the variation of a
composition with an antitone map on an interval, proves stability of bounded variation under
addition and subtraction when translations on both sides preserve the extended distance, shows
that the variation is unchanged by postcomposition with a map that preserves the distances between
the values of the function, bounds the variation of a nonnegative nondecreasing real function by
the supremum of its norm, bounds by `2` the variation of the indicator of an order-connected set
and of its complement, and computes the variation of constant extensions from closed
intervals and of functions stopped at a point. Along a monotone grid, the distances between
consecutive values of a function of bounded variation add up to at most its variation, so along a
monotone sequence they form a summable series. A function of locally bounded variation with values
in a complete space has a left limit at every point, and on a locally finite order every function
has locally bounded variation.
Stopping a function of locally bounded variation at a point gives a function of locally bounded
variation.
Total variation on continuous maps is lower semicontinuous for the compact-open topology,
allowing measurable path-space applications. Nested finite subsets recover the full extended
variation, while containing any prescribed sequence of finite subsets. The variation is also the
supremum over finite monotone tuples of the sums of the distances between consecutive values.
On a locally finite successor order such as `ℤ`, the variation is the sum of the distances
between the values at consecutive points.
The variation of a periodic function on an interval is unchanged under translation of the interval
by an integer multiple of the period, so it is the same on every interval of period length.
On the real line, a `C`-Lipschitz map on `[a, b]` has variation at most `C * (b - a)`, and
equality forces constant speed `C`; the variation also splits at intermediate points. On the unit
interval, a `C`-Lipschitz map of total variation `C` has variation `C * (t - s)` on every
`[s, t]`.

## Main results

* `eVariationOn.eq_iSup_finset`: variation is the supremum over finite subsets.
* `eVariationOn.eq_iSup_fin`: the variation is a supremum over finite monotone tuples.
* `eVariationOn.exists_monotone_finset_tendsto`: nested finite subsets recover variation.
* `eVariationOn.Icc_succ`, `eVariationOn.Icc_eq_sum_edist_succ` and
  `eVariationOn.univ_eq_tsum_edist_succ`: on a locally finite successor order, the variation is
  the sum of the distances between consecutive values.
* `eVariationOn.tsum_inter_Icc_le`: the variations on the cells cut out by a monotone sequence add
  up to at most the total variation.
* `ContinuousMap.lowerSemicontinuous_eVariationOn`: lower semicontinuity on continuous path space.
* `BoundedVariationOn.sum_dist_le`: along a monotone grid, the increment sizes of a function of
  bounded variation add up to at most its variation.
* `BoundedVariationOn.summable_dist`: along a monotone sequence, the consecutive increments of a
  function of bounded variation are summable.
* `LocallyBoundedVariationOn.exists_tendsto_nhdsLT`: a function of locally bounded variation with
  values in a complete space has left limits.
* `TauCeti.eVariationOn_le_liminf_of_eventually_le`: an eventual bound on the total variations of
  a family of maps bounds the total variation of a pointwise limit by the `liminf` of the bounds.
* `eVariationOn.const`: a constant function has zero variation.
* `eVariationOn.comp_inter_Icc_eq_of_antitoneOn`: the antitone counterpart of Mathlib's
  `eVariationOn.comp_inter_Icc_eq_of_monotoneOn`.
* `eVariationOn.comp_eq_of_edist_eq`: postcomposition with a map preserving the distances between
  the values of a function does not change its variation.
* `MonotoneOn.eVariationOn_le_iSup_eNorm`: the variation of a nonnegative nondecreasing real
  function is at most the supremum of its norm.
* `Set.OrdConnected.eVariationOn_indicator_const_le`: the function equal to `c` on an
  order-connected set and to `0` elsewhere has variation at most `2 * ‖c‖ₑ` on every set.
* `Set.OrdConnected.eVariationOn_indicator_one_le_two` and
  `Set.OrdConnected.eVariationOn_indicator_compl_one_le_two`: the indicators of an
  order-connected set and of its complement have variation at most `2` on every set.
* `TauCeti.eVariationOn_sign_Icc`: the sign function has variation `2` on `[a, b]`, `a < 0 < b`.
* `TauCeti.eVariationOn_IccExtend` and `TauCeti.boundedVariationOn_IccExtend_iff`: constant
  extension from a closed interval does not change the variation.
* `eVariationOn.comp_min_Icc`: the variation of a function stopped at a point.
* `eVariationOn.rightLim_Icc_le`: the variation of `f.rightLim` on `[a, b]` is at most that of `f`,
  if `f` is right-continuous at `b`.
* `LocallyBoundedVariationOn.comp_min_const` and
  `LocallyBoundedVariationOn.boundedVariationOn_comp_min`: a function of locally bounded variation
  stopped at a point has locally bounded variation, and bounded variation if the order has a bottom
  element.
* `BoundedVariationOn.comp_min_const_of_Iic`: a function of bounded variation up to a point has
  bounded variation once stopped at that point.
* `LocallyBoundedVariationOn.boundedVariationOn_comp_min_of_Iic`: if the order has a bottom
  element, a function of locally bounded variation up to a point has bounded variation once stopped
  at that point.
* `LipschitzOnWith.eVariationOn_Icc_le`: a `C`-Lipschitz map on `[a, b]` has total variation at
  most `C * (b - a)` there.
* `eVariationOn.Icc_add_Icc_add_Icc`: for `a ≤ s ≤ t ≤ b`, the variation on `[a, b]` splits at `s`
  and `t`.
* `LipschitzOnWith.hasConstantSpeedOnWith_of_eVariationOn_eq`: a `C`-Lipschitz map of total
  variation `C * (b - a)` on `[a, b]` has constant speed `C` there.
* `LipschitzOnWith.eVariationOn_Icc_unitInterval_eq`: a `C`-Lipschitz map of total variation `C`
  has variation `C * (t - s)` on every `[s, t]`.
* `TauCeti.eVariationOn_id_unitInterval` and `LipschitzOnWith.eVariationOn_unitInterval_le`: the
  identity of the unit interval has total variation `1`, so a map that is `C`-Lipschitz on a
  subset of the unit interval has total variation at most `C` there.
* `Function.Periodic.eVariationOn_Icc_add_int_mul`: the variation of a `c`-periodic function on
  `[a, b]` is unchanged by translating the interval by an integer multiple of `c`.
* `Function.Periodic.eVariationOn_Icc_add`: a `c`-periodic function has the same variation on
  `[a, a + c]` as on `[0, c]`.

## Provenance

The following results come from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0:

* the statement of `eVariationOn.eq_iSup_fin` follows `eVariationOn_eq_iSup_fin` in
  `BrownianMotion/Auxiliary/EVariationOn.lean` by Yongxi Lin; no code was copied from that file;
* `MonotoneOn.eVariationOn_le_iSup_eNorm` is adapted from
  `eVariationOn_univ_le_iSup_enorm_of_monotone` in `BrownianMotion/FiniteVariation/Process.lean`,
  Copyright (c) 2026 Rémy Degenne, by Rémy Degenne;
* `eVariationOn.comp_min_Icc` is adapted from `eVariationOn_comp_min_Icc` in
  `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`, Copyright (c) 2026 Rémy Degenne, by
  Rémy Degenne;
* the statement of `LocallyBoundedVariationOn.boundedVariationOn_comp_min` follows the declaration
  of the same name in `BrownianMotion/FiniteVariation/StieltjesIntegral.lean`, Copyright (c) 2026
  Rémy Degenne, by Rémy Degenne.
-/

public section

/-- Total variation is lower semicontinuous on continuous paths with the compact-open topology.
The variation is allowed to be infinite. -/
theorem ContinuousMap.lowerSemicontinuous_eVariationOn
    {α E : Type*} [LinearOrder α] [TopologicalSpace α] [PseudoEMetricSpace E] (s : Set α) :
    LowerSemicontinuous (fun f : C(α, E) => eVariationOn f s) := by
  intro f v hv
  exact eVariationOn.lowerSemicontinuous_aux
    (fun x _ => (continuous_eval_const x).continuousAt) hv

open Filter Set
open scoped ENNReal NNReal unitInterval

namespace TauCeti

variable {α : Type*} [LinearOrder α] {X : Type*}

section WeakPseudoEMetricSpace

variable [TopologicalSpace X] [WeakPseudoEMetricSpace X]

/-- The metric variation of a path in a subtype is unchanged by applying its coercion. -/
@[simp] theorem eVariationOn_subtypeVal_comp {s : Set X} {f : α → s} {t : Set α} :
    eVariationOn f t = eVariationOn ((Subtype.val : s → X) ∘ f) t := by
  rfl

end WeakPseudoEMetricSpace

variable [PseudoEMetricSpace X]

/-- If the total variations of the maps `F i` on `s` are eventually bounded by `u i`, then the
total variation on `s` of a pointwise limit of the `F i` is at most `liminf u`. -/
theorem eVariationOn_le_liminf_of_eventually_le {ι : Type*} {l : Filter ι} {s : Set α}
    {f : α → X} {F : ι → α → X} {u : ι → ℝ≥0∞}
    (hu : ∀ᶠ i in l, eVariationOn (F i) s ≤ u i)
    (hf : ∀ x ∈ s, Tendsto (fun i ↦ F i x) l (nhds (f x))) :
    eVariationOn f s ≤ liminf u l := by
  rw [le_liminf_iff]
  intro v hv
  filter_upwards [eVariationOn.lowerSemicontinuous_aux hf hv, hu] with i hi hui
  exact hi.trans_le hui

/-- The inclusion of the unit interval into `ℝ` has total variation `1`. This is the simp-normal
form of `TauCeti.eVariationOn_id_unitInterval`. -/
@[simp]
theorem eVariationOn_subtypeVal_unitInterval : eVariationOn (Subtype.val : I → ℝ) univ = 1 := by
  rw [← Function.id_comp Subtype.val,
    eVariationOn.comp_eq_of_monotoneOn id Subtype.val (fun _ _ _ _ h ↦ h), image_univ,
    Subtype.range_coe_subtype, ofPred_mem_eq, unitInterval, eVariationOn_id_Icc, sub_zero,
    ENNReal.ofReal_one]

/-- Composing a curve on `ℝ` with the unit-interval inclusion preserves its total variation. -/
theorem eVariationOn_comp_subtypeVal_unitInterval {X : Type*} [PseudoEMetricSpace X]
    (f : ℝ → X) :
    eVariationOn (f ∘ (Subtype.val : I → ℝ)) univ = eVariationOn f (Icc (0 : ℝ) 1) := by
  rw [eVariationOn.comp_eq_of_monotoneOn f Subtype.val (fun _ _ _ _ h ↦ h), image_univ,
    Subtype.range_coe_subtype, ofPred_mem_eq, unitInterval]

/-- The identity of the unit interval has total variation `1`. -/
theorem eVariationOn_id_unitInterval : eVariationOn (id : I → I) univ = 1 := by
  rw [eVariationOn_subtypeVal_comp, Function.comp_id, eVariationOn_subtypeVal_unitInterval]

end TauCeti

/-- A `C`-Lipschitz map on `[a, b]` has total variation at most `C * (b - a)` there. -/
theorem LipschitzOnWith.eVariationOn_Icc_le {X : Type*} [PseudoEMetricSpace X]
    {f : ℝ → X} {C : ℝ≥0} {a b : ℝ} (hf : LipschitzOnWith C f (Icc a b)) :
    eVariationOn f (Icc a b) ≤ C * ENNReal.ofReal (b - a) := by
  calc eVariationOn f (Icc a b)
      ≤ (C : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc a b) := by
        simpa [Function.comp_def] using
          hf.comp_eVariationOn_le (g := id) (s := Icc a b) (by intro x hx; exact hx)
    _ = C * ENNReal.ofReal (b - a) := by rw [eVariationOn_id_Icc]

/-- For `a ≤ s ≤ t ≤ b`, the variation on `[a, b]` splits at `s` and `t`. -/
theorem eVariationOn.Icc_add_Icc_add_Icc {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    {α : Type*} [LinearOrder α] {f : α → X} {a s t b : α}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    eVariationOn f (Icc a s) + eVariationOn f (Icc s t) + eVariationOn f (Icc t b) =
      eVariationOn f (Icc a b) := by
  have hadd1 : eVariationOn f (Icc a s) + eVariationOn f (Icc s t) =
      eVariationOn f (Icc a t) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc (f := f) (s := univ) (a := a) (b := s) (c := t) has hst
        (mem_univ s)
  have hadd2 : eVariationOn f (Icc a t) + eVariationOn f (Icc t b) =
      eVariationOn f (Icc a b) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc (f := f) (s := univ) (a := a) (b := t) (c := b)
        (has.trans hst) htb (mem_univ t)
  rw [hadd1, hadd2]

/-- If `V0 + V1 + V2 = A + B + C'`, each term is bounded by its corresponding bound, and the
right-hand side is finite, then the middle term equals `B`. -/
private lemma eq_of_add_eq_and_le {V0 V1 V2 A B C' : ℝ≥0∞}
    (hsum : V0 + V1 + V2 = A + B + C')
    (hV0 : V0 ≤ A) (hV1 : V1 ≤ B) (hV2 : V2 ≤ C')
    (hne : A + B + C' ≠ ⊤) :
    V1 = B := by
  have hA : A ≠ ⊤ := fun h ↦ hne (by simp [h])
  have hC : C' ≠ ⊤ := fun h ↦ hne (by simp [h])
  have hsum_le : A + B + C' ≤ A + V1 + C' := by
    calc A + B + C' = V0 + V1 + V2 := hsum.symm
      _ ≤ A + V1 + C' := by gcongr
  have hAC : A + C' ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA, hC⟩
  have hB_le : B ≤ V1 := by
    have h := hsum_le
    rw [add_right_comm A B C', add_right_comm A V1 C'] at h
    exact ENNReal.le_of_add_le_add_left hAC h
  exact le_antisymm hV1 hB_le

/-- A `C`-Lipschitz map `f : ℝ → X` on `[a, b]` whose total variation there is the maximal
`C * (b - a)` has constant speed `C`. -/
theorem LipschitzOnWith.hasConstantSpeedOnWith_of_eVariationOn_eq {X : Type*}
    [PseudoEMetricSpace X] {f : ℝ → X} {C : ℝ≥0} {a b : ℝ}
    (hf : LipschitzOnWith C f (Icc a b))
    (htotal : eVariationOn f (Icc a b) = C * ENNReal.ofReal (b - a)) :
    HasConstantSpeedOnWith f (Icc a b) C := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hsum : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) +
      eVariationOn f (Icc y b) = (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
    rw [eVariationOn.Icc_add_Icc_add_Icc hx.1 hxy hy.2, htotal]
  have hle0 := LipschitzOnWith.eVariationOn_Icc_le
    (hf.mono (Icc_subset_Icc le_rfl hx.2)) (a := a) (b := x)
  have hle1 := LipschitzOnWith.eVariationOn_Icc_le
    (hf.mono (Icc_subset_Icc hx.1 hy.2)) (a := x) (b := y)
  have hle2 := LipschitzOnWith.eVariationOn_Icc_le
    (hf.mono (Icc_subset_Icc (hx.1.trans hxy) le_rfl)) (a := y) (b := b)
  have hsplit : ENNReal.ofReal (x - a) + ENNReal.ofReal (y - x) +
      ENNReal.ofReal (b - y) = ENNReal.ofReal (b - a) := by
    have h1 : 0 ≤ x - a := sub_nonneg.2 hx.1
    have h2 : 0 ≤ y - x := sub_nonneg.2 hxy
    have h3 : 0 ≤ b - y := sub_nonneg.2 hy.2
    calc ENNReal.ofReal (x - a) + ENNReal.ofReal (y - x) + ENNReal.ofReal (b - y)
        = ENNReal.ofReal ((x - a) + (y - x)) + ENNReal.ofReal (b - y) := by
            rw [ENNReal.ofReal_add h1 h2]
      _ = ENNReal.ofReal ((x - a) + (y - x) + (b - y)) := by
            rw [ENNReal.ofReal_add (add_nonneg h1 h2) h3]
      _ = ENNReal.ofReal (b - a) := by ring_nf
  have hring : (C : ℝ≥0∞) * ENNReal.ofReal (x - a) +
      (C : ℝ≥0∞) * ENNReal.ofReal (y - x) +
      (C : ℝ≥0∞) * ENNReal.ofReal (b - y) = (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
    rw [← mul_add, ← mul_add, hsplit]
  have hsum' : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) +
      eVariationOn f (Icc y b) =
      (C : ℝ≥0∞) * ENNReal.ofReal (x - a) +
        (C : ℝ≥0∞) * ENNReal.ofReal (y - x) +
        (C : ℝ≥0∞) * ENNReal.ofReal (b - y) := hsum.trans hring.symm
  have hxy_eq : eVariationOn f (Icc x y) = (C : ℝ≥0∞) * ENNReal.ofReal (y - x) :=
    eq_of_add_eq_and_le hsum' hle0 hle1 hle2
      (by rw [hring]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  calc eVariationOn f (Icc a b ∩ Icc x y)
      = eVariationOn f (Icc x y) := by
        rw [Set.inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)]
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (y - x) := hxy_eq
    _ = ENNReal.ofReal (C * (y - x)) := by simp

/-- A `C`-Lipschitz map `f : I → X` of total variation `C` has total variation `C * (t - s)` on
every subinterval `[s, t]` of the unit interval. -/
theorem LipschitzOnWith.eVariationOn_Icc_unitInterval_eq {X : Type*} [PseudoEMetricSpace X]
    {f : I → X} {C : ℝ≥0} (hf : LipschitzOnWith C f univ)
    (htotal : eVariationOn f univ = C) :
    ∀ s t : I, s ≤ t → eVariationOn f (Icc s t) = C * ENNReal.ofReal ((t : ℝ) - (s : ℝ)) := by
  intro s t hst
  let F : ℝ → X := IccExtend zero_le_one f
  have hF_eq : F ∘ (Subtype.val : I → ℝ) = f := by
    funext x
    exact IccExtend_of_mem zero_le_one f x.property
  have hF_lip : LipschitzOnWith C F (Icc (0 : ℝ) 1) := by
    simpa [F, IccExtend] using
      ((lipschitzOnWith_univ.mp hf).comp (LipschitzWith.projIcc (zero_le_one' ℝ))).lipschitzOnWith
  have hF_total : eVariationOn F (Icc (0 : ℝ) 1) = C * ENNReal.ofReal (1 - 0) := by
    have h : eVariationOn F (Icc (0 : ℝ) 1) = eVariationOn f univ := by
      rw [← TauCeti.eVariationOn_comp_subtypeVal_unitInterval F, hF_eq]
    rw [h, htotal]
    simp
  have hF_speed := hasConstantSpeedOnWith_iff_ordered.mp
    (hF_lip.hasConstantSpeedOnWith_of_eVariationOn_eq hF_total)
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) 1 := s.property
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.property
  have hvar : eVariationOn f (Icc s t) = eVariationOn F (Icc (s : ℝ) (t : ℝ)) := by
    rw [← hF_eq, eVariationOn.comp_eq_of_monotoneOn F Subtype.val
      ((Subtype.val_monotone _).monotoneOn (Icc s t)), Set.image_subtypeVal_Icc]
  calc eVariationOn f (Icc s t)
      = eVariationOn F (Icc (0 : ℝ) 1 ∩ Icc (s : ℝ) (t : ℝ)) := by
        rw [hvar, Set.inter_eq_right.mpr (Icc_subset_Icc s.property.1 t.property.2)]
    _ = ENNReal.ofReal ((C : ℝ) * ((t : ℝ) - (s : ℝ))) := hF_speed hs ht hst
    _ = (C : ℝ≥0∞) * ENNReal.ofReal ((t : ℝ) - (s : ℝ)) := by simp

open scoped NNReal unitInterval in
/-- A map that is `C`-Lipschitz on a subset `s` of the unit interval has total variation at most
`C` on `s`. -/
theorem LipschitzOnWith.eVariationOn_unitInterval_le {X : Type*} [PseudoEMetricSpace X]
    {f : I → X} {C : ℝ≥0} {s : Set I} (hf : LipschitzOnWith C f s) : eVariationOn f s ≤ C := by
  calc eVariationOn f s ≤ C * eVariationOn id s := hf.comp_eVariationOn_le (mapsTo_id s)
    _ ≤ C * eVariationOn (id : I → I) univ := by grw [eVariationOn.mono id (subset_univ s)]
    _ = C := by rw [TauCeti.eVariationOn_id_unitInterval, mul_one]

namespace eVariationOn

variable {α β E : Type*} [LinearOrder α] [LinearOrder β] [TopologicalSpace E]
  [WeakPseudoEMetricSpace E]

/-- A constant function has zero variation on every set. -/
@[simp]
protected theorem const (c : E) (s : Set α) : eVariationOn (fun _ ↦ c) s = 0 :=
  constant_on <| subsingleton_singleton.anti (image_subset_iff.2 fun _ _ ↦ rfl)

/-- Postcomposing `f` with a map `g` that preserves the distances between the values of `f` on `s`
does not change the variation of `f` on `s`. -/
theorem comp_eq_of_edist_eq {F : Type*} [TopologicalSpace F] [WeakPseudoEMetricSpace F]
    {f : α → E} {g : E → F} {s : Set α}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (g (f x)) (g (f y)) = edist (f x) (f y)) :
    eVariationOn (g ∘ f) s = eVariationOn f s := by
  refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact h _ (p.2.property.2 _) _ (p.2.property.2 _)

open OrderDual in
/-- The variation of `f ∘ φ` on `t ∩ [x, y]` for an antitone `φ` is the variation of `f` on the
corresponding reversed interval of `φ '' t`. -/
theorem comp_inter_Icc_eq_of_antitoneOn (f : α → E) {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t)
    {x y : β} (hx : x ∈ t) (hy : y ∈ t) :
    eVariationOn (f ∘ φ) (t ∩ Icc x y) = eVariationOn f (φ '' t ∩ Icc (φ y) (φ x)) := by
  have := comp_inter_Icc_eq_of_monotoneOn (f ∘ ofDual) (toDual ∘ φ) hφ.dual_right hx hy
  rwa [Function.comp_apply, Function.comp_apply, Icc_toDual, image_comp,
    Equiv.image_eq_preimage_symm, toDual_symm_eq, ← preimage_inter, comp_ofDual] at this

end eVariationOn

/-- The variation on `s` of a nonnegative real function which is nondecreasing on `s` is at most the
supremum of its norm on `s`. This applies in particular to a nondecreasing function which vanishes
at the least element of its domain. -/
theorem MonotoneOn.eVariationOn_le_iSup_eNorm {α : Type*} [LinearOrder α] {f : α → ℝ} {s : Set α}
    (hf : MonotoneOn f s) (h0 : ∀ x ∈ s, 0 ≤ f x) : eVariationOn f s ≤ ⨆ x ∈ s, ‖f x‖ₑ := by
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun p hp ↦ ?_
  rw [hf.eVariationOn_eq hp.1 hp.2.1]
  refine le_iSup₂_of_le p.2 hp.2.1 ?_
  rw [Real.eNorm_of_nonneg (h0 _ hp.2.1)]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (h0 _ hp.1))

namespace Set.OrdConnected

variable {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] {s : Set α}

open OrderDual in
/-- The real indicator of an order-connected set has variation at most `2` on every set: it is
nondecreasing to the left of any point of the set and nonincreasing to the right of it. -/
private theorem eVariationOn_indicator_one_real_le_two (hs : s.OrdConnected) (t : Set α) :
    eVariationOn (s.indicator (1 : α → ℝ)) t ≤ 2 := by
  obtain rfl | ⟨c, hc⟩ := s.eq_empty_or_nonempty
  · rw [Set.indicator_empty, eVariationOn.constant_on (by simp)]
    exact zero_le
  have h₀ (x : α) : 0 ≤ s.indicator (1 : α → ℝ) x := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h₁ (u : Set α) (g : α → α) : ⨆ x ∈ u, ‖s.indicator (1 : α → ℝ) (g x)‖ₑ ≤ 1 :=
    iSup₂_le fun x _ ↦ by
      rw [Real.eNorm_of_nonneg (h₀ _)]
      exact ENNReal.ofReal_le_one.2 (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)
  have hmono {a b : α} (h : a ∈ s → b ∈ s) : s.indicator (1 : α → ℝ) a ≤ s.indicator 1 b := by
    by_cases ha : a ∈ s
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h ha)]
      exact le_rfl
    · exact (Set.indicator_of_notMem ha _).trans_le (h₀ b)
  refine (eVariationOn.mono _ (subset_univ t)).trans ?_
  rw [← Set.Iic_union_Ici (a := c), eVariationOn.union _ isGreatest_Iic isLeast_Ici,
    ← one_add_one_eq_two, ← eVariationOn.comp_ofDual _ (Ici c)]
  refine add_le_add ((MonotoneOn.eVariationOn_le_iSup_eNorm
    (fun a _ b hb hab ↦ hmono fun ha ↦ hs.out ha hc ⟨hab, hb⟩) fun x _ ↦ h₀ x).trans (h₁ _ id))
    ((MonotoneOn.eVariationOn_le_iSup_eNorm (fun a _ b hb hab ↦ hmono fun ha ↦ hs.out hc ha
      ⟨hb, hab⟩) fun x _ ↦ h₀ _).trans (h₁ _ ofDual))

/-- The function equal to `c` on an order-connected set and to `0` elsewhere has variation at most
`2 * ‖c‖ₑ` on every set. -/
theorem eVariationOn_indicator_const_le (hs : s.OrdConnected) (c : E) (t : Set α) :
    eVariationOn (s.indicator fun _ ↦ c) t ≤ 2 * ‖c‖ₑ := by
  -- The function is the real indicator followed by `y ↦ if y = 0 then 0 else c`, which is
  -- `‖c‖`-Lipschitz on `{0, 1}`.
  have hlip : LipschitzOnWith ‖c‖₊ (fun y : ℝ ↦ if y = 0 then 0 else c) {0, 1} := by
    rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp [eNorm_eq_nnNorm]
  have hcomp : s.indicator (fun _ ↦ c) =
      (fun y : ℝ ↦ if y = 0 then 0 else c) ∘ s.indicator 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hcomp, mul_comm]
  refine (hlip.comp_eVariationOn_le fun x _ ↦ ?_).trans
    (mul_le_mul_right (hs.eVariationOn_indicator_one_real_le_two t) _)
  by_cases hx : x ∈ s <;> simp [hx]

/-- The indicator of an order-connected set has variation at most `2` on every set. -/
theorem eVariationOn_indicator_one_le_two [One E] [NormOneClass E] (hs : s.OrdConnected)
    (t : Set α) : eVariationOn (s.indicator (1 : α → E)) t ≤ 2 := by
  simpa [Pi.one_def] using hs.eVariationOn_indicator_const_le (1 : E) t

/-- The indicator of the complement of an order-connected set has variation at most `2` on every
set, since it differs from the indicator of the set by the isometry `y ↦ 1 - y`. -/
theorem eVariationOn_indicator_compl_one_le_two [One E] [NormOneClass E] (hs : s.OrdConnected)
    (t : Set α) : eVariationOn (sᶜ.indicator (1 : α → E)) t ≤ 2 := by
  have h : sᶜ.indicator (1 : α → E) = (fun y ↦ 1 - y) ∘ s.indicator 1 := by
    ext x
    rw [Set.indicator_compl, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
  rw [h, eVariationOn.comp_eq_of_edist_eq fun _ _ _ _ ↦ edist_sub_left _ _ _]
  exact hs.eVariationOn_indicator_one_le_two t

end Set.OrdConnected

namespace TauCeti

/-- The sign function has variation `2` on every interval `[a, b]` with `a < 0 < b`. -/
@[simp]
theorem eVariationOn_sign_Icc {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    eVariationOn (fun x : ℝ ↦ (SignType.sign x : ℝ)) (Icc a b) = 2 := by
  have hcast {s t : SignType} : s ≤ t → (s : ℝ) ≤ t := by cases s <;> cases t <;> simp
  have hmono : MonotoneOn (fun x : ℝ ↦ (SignType.sign x : ℝ)) (Icc a b) :=
    fun _ _ _ _ hst ↦ hcast (SignType.sign.monotone hst)
  have h := hmono.eVariationOn_eq (left_mem_Icc.2 (ha.trans hb).le)
    (right_mem_Icc.2 (ha.trans hb).le)
  rw [inter_self] at h
  norm_num [h, sign_neg ha, sign_pos hb]

section IccExtend

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  {a b : α}

/-- Constant extension of a path outside a closed interval does not change its variation. -/
@[simp] theorem eVariationOn_IccExtend (f : α → E) (hab : a ≤ b) :
    eVariationOn (IccExtend hab (f ∘ Subtype.val)) univ = eVariationOn f (Icc a b) := by
  have h := eVariationOn.comp_eq_of_monotoneOn f (IccExtend hab Subtype.val)
    (((Subtype.val_monotone _).IccExtend hab).monotoneOn univ)
  rw [image_univ, IccExtend_range, Subtype.range_coe] at h
  -- `IccExtend hab g` unfolds to `g ∘ projIcc a b hab`.
  exact h

/-- A path has bounded variation on a closed interval if and only if its constant extension
outside the interval has bounded variation. -/
@[simp] theorem boundedVariationOn_IccExtend_iff {f : α → E} (hab : a ≤ b) :
    BoundedVariationOn (IccExtend hab (f ∘ Subtype.val)) univ ↔
      BoundedVariationOn f (Icc a b) := by
  rw [BoundedVariationOn, BoundedVariationOn, eVariationOn_IccExtend]

end IccExtend

end TauCeti

/-- On a locally finite order, such as `ℕ` or `ℤ`, every function with values in a pseudometric
space has locally bounded variation. -/
theorem TauCeti.locallyBoundedVariationOn_of_locallyFiniteOrder {α E : Type*} [LinearOrder α]
    [LocallyFiniteOrder α] [PseudoMetricSpace E] (f : α → E) (s : Set α) :
    LocallyBoundedVariationOn f s :=
  fun a b _ _ ↦
    have : Finite ↑(s ∩ Icc a b) := (finite_Icc a b).subset inter_subset_right
    .of_finite f _

open scoped Topology in
/-- If `f` is right-continuous at `b`, then the variation of `f.rightLim` on `[a, b]` is at most the
variation of `f`. Mathlib's `eVariationOn.eVariationOn_rightLim_le` is the bound on an open set, for
which no continuity is needed. -/
theorem eVariationOn.rightLim_Icc_le {α E : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [EMetricSpace E] {f : α → E} {a b : α}
    (hb : ContinuousWithinAt f (Ici b) b) :
    eVariationOn f.rightLim (Icc a b) ≤ eVariationOn f (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · simp [hab]
  -- On `[a, b]`, the right limits of `f` are those of its constant extension from `[a, b]`.
  have heq : EqOn f.rightLim (IccExtend hab (f ∘ Subtype.val)).rightLim (Icc a b) := by
    intro x hx
    obtain hxb | rfl := hx.2.lt_or_eq
    · refine TauCeti.rightLim_eq_of_map_eq (map_congr ?_)
        (IccExtend_of_mem hab (f ∘ Subtype.val) hx).symm
      filter_upwards [Ioo_mem_nhdsGT hxb] with y hy
      exact (IccExtend_of_mem hab (f ∘ Subtype.val) ⟨hx.1.trans hy.1.le, hy.2.le⟩).symm
    · have hc := TauCeti.continuousWithinAt_IccExtend_Ici (f := f) hab
        fun h ↦ (lt_irrefl _ h.2).elim
      rw [hb.rightLim_eq, hc.rightLim_eq, IccExtend_of_mem hab _ hx, Function.comp_apply]
  rw [eVariationOn.congr heq, ← TauCeti.eVariationOn_IccExtend f hab]
  exact (eVariationOn.mono _ (subset_univ _)).trans (eVariationOn_rightLim_le isOpen_univ)

section Stopping

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  {f : α → E}

/-- The variation on `[a, b]` of a function stopped at `t` is the variation of the function on
`[min a t, min b t]`. -/
theorem eVariationOn.comp_min_Icc (f : α → E) (t a b : α) :
    eVariationOn (fun s ↦ f (min s t)) (Icc a b) = eVariationOn f (Icc (min a t) (min b t)) := by
  have h := eVariationOn.comp_inter_Icc_eq_of_monotoneOn f (fun s ↦ min s t)
    ((monotone_id.min monotone_const).monotoneOn univ) (mem_univ a) (mem_univ b)
  rw [univ_inter] at h
  refine h.trans (congrArg _ (inter_eq_right.2 fun y hy ↦ ⟨y, mem_univ y, ?_⟩))
  exact min_eq_left (hy.2.trans (min_le_right b t))

/-- A function of locally bounded variation still has locally bounded variation once stopped at
`t`. -/
theorem LocallyBoundedVariationOn.comp_min_const (hf : LocallyBoundedVariationOn f univ) (t : α) :
    LocallyBoundedVariationOn (fun s ↦ f (min s t)) univ :=
  fun a b _ _ ↦ ne_top_of_le_ne_top (hf (min a t) (min b t) (mem_univ _) (mem_univ _)) <|
    eVariationOn.comp_le_of_monotoneOn f (min · t) ((monotone_id.min monotone_const).monotoneOn _)
      fun _ hs ↦ ⟨mem_univ _, min_le_min_right t hs.2.1, min_le_min_right t hs.2.2⟩

/-- A function of bounded variation on `Iic t` has bounded variation once stopped at `t`. -/
theorem BoundedVariationOn.comp_min_const_of_Iic {t : α} (hf : BoundedVariationOn f (Iic t)) :
    BoundedVariationOn (fun s ↦ f (min s t)) univ :=
  ne_top_of_le_ne_top hf <|
    eVariationOn.comp_le_of_monotoneOn f (min · t) ((monotone_id.min monotone_const).monotoneOn _)
      fun _ _ ↦ min_le_right _ _

/-- A function of locally bounded variation on `Iic t`, in an order with a bottom element, has
bounded variation once stopped at `t`. -/
theorem LocallyBoundedVariationOn.boundedVariationOn_comp_min_of_Iic [OrderBot α] {t : α}
    (hf : LocallyBoundedVariationOn f (Iic t)) :
    BoundedVariationOn (fun s ↦ f (min s t)) univ :=
  BoundedVariationOn.comp_min_const_of_Iic <| by
    simpa only [Icc_bot, inter_self] using hf ⊥ t (mem_Iic.2 bot_le) self_mem_Iic

/-- A function of locally bounded variation on an order with a bottom element has bounded variation
once stopped at `t`. -/
theorem LocallyBoundedVariationOn.boundedVariationOn_comp_min [OrderBot α]
    (hf : LocallyBoundedVariationOn f univ) (t : α) :
    BoundedVariationOn (fun s ↦ f (min s t)) univ :=
  LocallyBoundedVariationOn.boundedVariationOn_comp_min_of_Iic
    fun a b _ _ ↦ (hf a b (mem_univ _) (mem_univ _)).mono
      (inter_subset_inter_left _ (subset_univ _))

end Stopping

section Congruence

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  {f g : α → E} {s : Set α}

/-- Bounded variation is preserved when functions agree on the domain. -/
theorem BoundedVariationOn.congr (hf : BoundedVariationOn f s) (h : EqOn f g s) :
    BoundedVariationOn g s := by
  unfold BoundedVariationOn at *
  rwa [← eVariationOn.congr h]

/-- Local bounded variation is preserved when functions agree on the domain. -/
theorem LocallyBoundedVariationOn.congr (hf : LocallyBoundedVariationOn f s)
    (h : EqOn f g s) : LocallyBoundedVariationOn g s :=
  fun a b ha hb ↦ (hf a b ha hb).congr (h.mono inter_subset_left)

end Congruence

open scoped Topology in
/-- A function of locally bounded variation with values in a complete space has a left limit at
every point. -/
theorem LocallyBoundedVariationOn.exists_tendsto_nhdsLT {α E : Type*} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [PseudoEMetricSpace E] [CompleteSpace E] {f : α → E}
    (hf : LocallyBoundedVariationOn f univ) (x : α) : ∃ l, Tendsto f (𝓝[<] x) (𝓝 l) := by
  rcases (Iio x).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact ⟨f x, by simp [h]⟩
  · have h := (hf b x (mem_univ _) (mem_univ _)).exists_tendsto_left x
    rwa [univ_inter, show Icc b x ∩ Iio x = Ico b x by grind, nhdsWithin_Ico_eq_nhdsLT hb] at h

/-- Along a monotone grid in `s`, the increment sizes of a function of bounded variation on `s`
add up to at most its variation on `s`. -/
theorem BoundedVariationOn.sum_dist_le {α E : Type*} [LinearOrder α] [PseudoMetricSpace E]
    {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) {n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ s) :
    ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ≤ (eVariationOn f s).toReal := by
  have hvar := ENNReal.toReal_mono hf (eVariationOn.sum_le_of_monotoneOn_Iic (f := f) hu hus)
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hvar
  simpa only [← dist_edist] using hvar

/-- **Bounded variation gives summable increments.** Along a monotone sequence in `s`, the
distances between consecutive values of a function of bounded variation on `s` form a summable
series. -/
theorem BoundedVariationOn.summable_dist {α E : Type*} [LinearOrder α] [PseudoMetricSpace E]
    {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) {u : ℕ → α} (hu : Monotone u)
    (us : ∀ k, u k ∈ s) : Summable fun k ↦ dist (f (u k)) (f (u (k + 1))) := by
  refine summable_of_sum_range_le (c := (eVariationOn f s).toReal) (fun _ ↦ dist_nonneg)
    fun n ↦ ?_
  exact (Finset.sum_congr rfl fun _ _ ↦ dist_comm _ _).trans_le
    (hf.sum_dist_le (hu.monotoneOn _) fun i _ ↦ us i)

section AdditionSubtraction

variable {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {f g : α → E} {s : Set α}

section Add

variable [Add E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

/-- The variation of a sum is at most the sum of the variations. -/
theorem eVariationOn.add_le :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
      refine Finset.sum_le_sum fun i _ ↦
        (edist_triangle _ (f (u i) + g (u (i + 1))) _).trans_eq ?_
      rw [Pi.add_apply, Pi.add_apply, edist_add_right, edist_add_left]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

/-- The variation of a finite sum is at most the sum of the variations. -/
theorem eVariationOn.finsetSum_le {κ E : Type*} [AddCommMonoid E] [PseudoEMetricSpace E]
    [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] (F : Finset κ) (f : κ → α → E) :
    eVariationOn (∑ k ∈ F, f k) s ≤ ∑ k ∈ F, eVariationOn (f k) s :=
  Finset.le_sum_of_subadditive (fun g : α → E ↦ eVariationOn g s)
    (by simp [eVariationOn.constant_on]) (fun _ _ ↦ eVariationOn.add_le) F f

/-- The sum of two bounded-variation functions has bounded variation. -/
theorem BoundedVariationOn.add (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (f + g) s :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) eVariationOn.add_le

/-- Local bounded variation is stable under addition. -/
theorem LocallyBoundedVariationOn.add
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (f + g) s :=
  fun a b ha hb ↦ (hf a b ha hb).add (hg a b ha hb)

end Add

section AddGroup

variable [AddGroup E] [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E]

/-- Negation does not change the variation of a function. -/
@[simp] theorem eVariationOn.neg : eVariationOn (-f) s = eVariationOn f s :=
  eVariationOn.comp_eq_of_edist_eq (g := fun x : E ↦ -x) fun _ _ _ _ ↦ edist_neg_neg _ _

/-- The negation of a bounded-variation function has bounded variation. -/
theorem BoundedVariationOn.neg (hf : BoundedVariationOn f s) : BoundedVariationOn (-f) s := by
  rwa [BoundedVariationOn, eVariationOn.neg]

/-- Local bounded variation is stable under negation. -/
theorem LocallyBoundedVariationOn.neg (hf : LocallyBoundedVariationOn f s) :
    LocallyBoundedVariationOn (-f) s :=
  fun a b ha hb ↦ (hf a b ha hb).neg

/-- The variation of a difference is at most the sum of the variations. -/
theorem eVariationOn.sub_le :
    eVariationOn (f - g) s ≤ eVariationOn f s + eVariationOn g s := by
  simpa only [sub_eq_add_neg, eVariationOn.neg] using
    (eVariationOn.add_le (f := f) (g := -g) (s := s))

/-- The difference of two bounded-variation functions has bounded variation. -/
theorem BoundedVariationOn.sub (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (f - g) s :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩) eVariationOn.sub_le

/-- Local bounded variation is stable under subtraction. -/
theorem LocallyBoundedVariationOn.sub
    (hf : LocallyBoundedVariationOn f s) (hg : LocallyBoundedVariationOn g s) :
    LocallyBoundedVariationOn (f - g) s :=
  fun a b ha hb ↦ (hf a b ha hb).sub (hg a b ha hb)

end AddGroup

end AdditionSubtraction

namespace eVariationOn

open scoped Topology

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- Total variation is the supremum of variations on finite subsets of the domain. -/
theorem eq_iSup_finset (f : α → E) (s : Set α) :
    eVariationOn f s = ⨆ p : {p : Finset α // (p : Set α) ⊆ s},
      eVariationOn f (p.val : Set α) := by
  classical
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    let p := (Finset.range (n + 1)).image u
    have hp : (p : Set α) ⊆ s := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hus i
    exact (sum_le_of_monotoneOn_Iic (hu.monotoneOn _) (fun i hi ↦ by
      simp only [p, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      exact ⟨i, by omega, rfl⟩)).trans
      (le_iSup (fun p : {p : Finset α // (p : Set α) ⊆ s} ↦
        eVariationOn f (p.val : Set α)) ⟨p, hp⟩)
  · exact iSup_le fun p ↦ mono f p.property

/-- The variation of `f` on `s` is the supremum, over all finite monotone tuples of points of `s`,
of the sums of the distances between the values of `f` at consecutive points. -/
theorem eq_iSup_fin (f : α → E) (s : Set α) :
    eVariationOn f s = ⨆ (n : ℕ) (v : {v : Fin (n + 1) → s // Monotone v}),
      ∑ i : Fin n, edist (f (v.val i.succ)) (f (v.val i.castSucc)) := by
  refine le_antisymm (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_) (iSup₂_le fun n ⟨v, hv⟩ ↦ ?_)
  · refine le_iSup₂_of_le n ⟨fun i ↦ ⟨u i, hus i⟩, fun i j hij ↦ hu hij⟩ ?_
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ edist (f (u (i + 1))) (f (u i))) n).ge
  · let u (i : ℕ) : α := v (Fin.clamp i n)
    have hsum := sum_le (f := f) (n := n) (u := u) (hv.comp Fin.clamp_monotone)
      fun i ↦ (v _).property
    rw [← Fin.sum_univ_eq_sum_range fun i ↦ edist (f (u (i + 1))) (f (u i))] at hsum
    refine (Finset.sum_le_sum fun i _ ↦ ge_of_eq ?_).trans hsum
    exact congrArg₂ (fun j k ↦ edist (f (v j)) (f (v k))) (Fin.clamp_val_self i.succ)
      (Fin.clamp_val_self i.castSucc)

/-- Nested finite subsets recover the full extended variation. A prescribed finite set may be
adjoined at each stage; this does not require any regularity of the function. -/
theorem exists_monotone_finset_tendsto (f : α → E) (s : Set α) (q : ℕ → Finset α)
    (hq : ∀ n, (q n : Set α) ⊆ s) :
    ∃ p : ℕ → Finset α, Monotone p ∧ (∀ n, (p n : Set α) ⊆ s) ∧
      (∀ n, q n ⊆ p n) ∧
      Tendsto (fun n ↦ eVariationOn f (p n : Set α)) atTop (𝓝 (eVariationOn f s)) := by
  classical
  let S := {p : Finset α // (p : Set α) ⊆ s}
  let v : S → ℝ≥0∞ := fun p ↦ eVariationOn f (p.val : Set α)
  have hne : (range v).Nonempty := ⟨v ⟨∅, by simp⟩, mem_range_self _⟩
  obtain ⟨w, _, _, hw, hmem⟩ := (isLUB_iSup (f := v)).exists_seq_monotone_tendsto hne
  choose r hr using hmem
  let p (n : ℕ) := (Finset.range (n + 1)).biUnion fun i ↦ (r i).val ∪ q i
  have hmono : Monotone p := by
    intro i j hij x hx
    obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k, Finset.range_mono (by omega) hk, hx⟩
  have hp (n : ℕ) : (p n : Set α) ⊆ s := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_union.mp hi).elim (fun h ↦ (r i).property h) (fun h ↦ hq i h)
  have hrp (n : ℕ) : (r n).val ⊆ p n := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨n, by simp, Finset.mem_union_left _ hx⟩
  refine ⟨p, hmono, hp, fun n x hx ↦
    Finset.mem_biUnion.mpr ⟨n, by simp, Finset.mem_union_right _ hx⟩, ?_⟩
  rw [eq_iSup_finset f s]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hw tendsto_const_nhds
    (fun n ↦ (hr n).symm ▸ mono f (hrp n))
    (fun n ↦ (mono f (hp n)).trans_eq (eq_iSup_finset f s))

/-- The variations of `f` on the cells `s ∩ [u n, u (n + 1)]` cut out by a monotone sequence `u`
add up to at most the variation of `f` on `s`. The points `u n` need not lie in `s`. -/
theorem tsum_inter_Icc_le (f : α → E) (s : Set α) {u : ℕ → α} (hu : Monotone u) :
    ∑' n, eVariationOn f (s ∩ Icc (u n) (u (n + 1))) ≤ eVariationOn f s := by
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, eVariationOn f (s ∩ Icc (u i) (u (i + 1))) ≤
      eVariationOn f (s ∩ Iic (u n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hle : ∀ x ∈ s ∩ Iic (u n), ∀ y ∈ s ∩ Icc (u n) (u (n + 1)), x ≤ y :=
        fun x hx y hy ↦ hx.2.trans hy.2.1
      refine (add_le_add_left ih _).trans ((add_le_union f hle).trans (mono f ?_))
      exact union_subset (inter_subset_inter_right s (Iic_subset_Iic.mpr (hu n.le_succ)))
        (inter_subset_inter_right s Icc_subset_Iic_self)
  exact ENNReal.tsum_le_of_sum_range_le fun n ↦ (hsum n).trans (mono f inter_subset_left)

section SuccOrder

variable [SuccOrder α]

/-- In a successor order, the variation of `f` on `[a, succ a]` is the distance between its values
at the two endpoints. -/
theorem Icc_succ (f : α → E) (a : α) :
    eVariationOn f (Icc a (Order.succ a)) = edist (f (Order.succ a)) (f a) := by
  rw [Order.Icc_succ_right (Order.le_succ a), Icc_self, pair]

variable [LocallyFiniteOrder α]

/-- On a closed interval of a locally finite successor order, such as `ℤ` or `ℕ`, the variation
of `f` is the sum of the distances between its values at consecutive points. -/
theorem Icc_eq_sum_edist_succ (f : α → E) (m n : α) :
    eVariationOn f (Icc m n) = ∑ i ∈ Finset.Ico m n, edist (f (Order.succ i)) (f i) := by
  rcases le_or_gt m n with hmn | hmn
  · simpa only [id, Icc_succ] using (sum_Ico' f (u := id) hmn monotoneOn_id).symm
  · simp [Icc_eq_empty_of_lt hmn, Finset.Ico_eq_empty_of_le hmn.le]

/-- On a locally finite successor order, such as `ℤ` or `ℕ`, the variation of `f` on the whole
order is the sum of the distances between its values at consecutive points. -/
theorem univ_eq_tsum_edist_succ (f : α → E) :
    eVariationOn f univ = ∑' i, edist (f (Order.succ i)) (f i) := by
  refine le_antisymm ?_ ?_
  · rw [eq_biSup_inter_Icc]
    refine iSup₂_le fun p _ ↦ ?_
    rw [univ_inter, Icc_eq_sum_edist_succ]
    exact sum_le_tsum _
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    set m := s.min' hs
    set n := s.max' hs
    have hmn : m ≤ n := s.min'_le _ (s.max'_mem hs)
    have hsub : s ⊆ Finset.Icc m n := fun i hi ↦
      Finset.mem_Icc.2 ⟨s.min'_le i hi, s.le_max' i hi⟩
    calc ∑ i ∈ s, edist (f (Order.succ i)) (f i)
        ≤ ∑ i ∈ Finset.Icc m n, edist (f (Order.succ i)) (f i) :=
          Finset.sum_le_sum_of_subset hsub
      _ = eVariationOn f (Icc m n) + eVariationOn f (Icc n (Order.succ n)) := by
          rw [← Finset.insert_right_Ico hmn, Finset.sum_insert (by simp), add_comm,
            Icc_eq_sum_edist_succ, Icc_succ]
      _ = eVariationOn f (Icc m (Order.succ n)) := by
          simpa using Icc_add_Icc f (s := univ) hmn (Order.le_succ n) (mem_univ n)
      _ ≤ eVariationOn f univ := mono f (subset_univ _)

end SuccOrder

end eVariationOn

namespace Function.Periodic

variable {E : Type*} [TopologicalSpace E] [WeakPseudoEMetricSpace E] {f : ℝ → E} {c : ℝ}

/-- The variation of a `c`-periodic function is unchanged by translating the interval by an
integer multiple of `c`. -/
theorem eVariationOn_Icc_add_int_mul (hf : Periodic f c) (n : ℤ) (a b : ℝ) :
    eVariationOn f (Icc (a + n * c) (b + n * c)) = eVariationOn f (Icc a b) := by
  have hfun : f ∘ (· + (n * c : ℝ)) = f := funext fun t ↦ by
    simpa using (hf.int_mul n) t
  rw [← image_add_const_Icc, ← eVariationOn.comp_eq_of_monotoneOn f _
    (fun _ _ _ _ h ↦ by simpa using h), hfun]

/-- A `c`-periodic function has the same variation over every closed interval of length `c`.
For `c ≤ 0` both intervals have at most one point, so both variations vanish. -/
theorem eVariationOn_Icc_add (hf : Periodic f c) (a : ℝ) :
    eVariationOn f (Icc a (a + c)) = eVariationOn f (Icc 0 c) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [eVariationOn.subsingleton f (subsingleton_Icc_of_ge (by linarith)),
      eVariationOn.subsingleton f (subsingleton_Icc_of_ge hc)]
  · set n := ⌊a / c⌋
    have h1 : (n : ℝ) * c ≤ a := (le_div_iff₀ hc).1 (Int.floor_le (a / c))
    have h2 : a < ((n : ℝ) + 1) * c := (div_lt_iff₀ hc).1 (Int.lt_floor_add_one (a / c))
    -- Split `[a, a + c]` at `(n + 1) c` and `[0, c]` at `a - n c`; the pieces match by translation.
    have hsplit := eVariationOn.Icc_add_Icc f (s := univ) (a := a) (b := ((n : ℝ) + 1) * c)
      (c := a + c) h2.le (by linarith) (mem_univ _)
    have hsplit' := eVariationOn.Icc_add_Icc f (s := univ) (a := 0) (b := a - n * c) (c := c)
      (by linarith) (by linarith) (mem_univ _)
    simp only [univ_inter] at hsplit hsplit'
    rw [← hsplit, ← hsplit', add_comm]
    congr 1
    · convert hf.eVariationOn_Icc_add_int_mul (n + 1) 0 (a - n * c) using 3 <;> push_cast <;> ring
    · convert hf.eVariationOn_Icc_add_int_mul n (a - n * c) c using 3 <;> ring

end Function.Periodic

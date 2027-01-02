/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Variation of right-continuous functions

The variation of a right-continuous function on a set `s` is the limit of its variations on subsets
of `s` which become arbitrarily fine from the right (`IsRightContinuousOn.tendsto_eVariationOn`). In
particular, on an interval `[a, b]` of `ℝ≥0` it is the limit of the sums of the distances between
consecutive values along the uniform grids (`IsRightContinuousOn.tendsto_sum_edist_grid`), whether
or not it is finite.

It is also the variation on any subset `d` of `s` that meets every right neighbourhood of every
point of `s` (`IsRightContinuousOn.eVariationOn_eq_of_mem_closure_inter_Ici`). On a second-countable
order such a `d` can be chosen countable, independently of the function
(`Set.exists_countable_eVariationOn_eq`), so that the variation of a
right-continuous path on an uncountable set depends only on countably many of its values. A dense
subset is not enough: it must contain the points isolated from the right in `s`.

A function of locally bounded variation with values in a complete space has left limits
(`LocallyBoundedVariationOn.exists_tendsto_nhdsLT`), so it is càdlàg as soon as it is
right-continuous (`LocallyBoundedVariationOn.isCadlag`), and its cumulative variation is
right-continuous when the function is
(`LocallyBoundedVariationOn.isRightContinuous_variationOnFromTo`), and so is the variation up to
`t` as a function of `t` (`LocallyBoundedVariationOn.isRightContinuous_eVariationOn_Iic`).

## Provenance

The reduction to a countable subset follows the mathematics of brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/Auxiliary/EVariationOn.lean` by Yongxi Lin, declaration
`eVariationOn_eq_comp_val_of_dense_Ioi`. No code was copied.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

variable {α M : Type*} [LinearOrder α] [TopologicalSpace α] [PseudoEMetricSpace M] {f : α → M}

section Dense

variable {s d : Set α}

/-- **Variation along fine sets.** Let `f` be right-continuous on `s`, and let `d i` be subsets of
`s` that become arbitrarily fine along the filter `l`: every right neighbourhood within `s` of a
point of `s` eventually meets `d i`. Then the variation of `f` on `d i` tends to its variation on
`s`, whether or not the latter is finite. -/
theorem IsRightContinuousOn.tendsto_eVariationOn [ClosedIciTopology α] {ι : Type*} {l : Filter ι}
    {d : ι → Set α} (hf : IsRightContinuousOn f s) (hds : ∀ᶠ i in l, d i ⊆ s)
    (hd : ∀ x ∈ s, ∀ U ∈ 𝓝[s ∩ Ici x] x, ∀ᶠ i in l, (d i ∩ U).Nonempty) :
    Tendsto (fun i ↦ eVariationOn f (d i)) l (𝓝 (eVariationOn f s)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦
    hds.mono fun i hi ↦ (eVariationOn.mono f hi).trans_lt hc⟩
  rw [eVariationOn.eq_iSup_finset f s] at hc
  obtain ⟨⟨p, hp⟩, hc⟩ := lt_iSup_iff.1 hc
  -- Moving the points `x` of the finite set `p` to points `w x` of `s ∩ [x, ∞)` close to them
  -- keeps the variation above `c` and preserves the order.
  let l' : Filter (p → α) := Filter.pi fun x : p ↦ 𝓝[s ∩ Ici (x : α)] (x : α)
  have htend (x : p) : Tendsto (fun w : p → α ↦ w x) l' (𝓝[s ∩ Ici (x : α)] (x : α)) :=
    tendsto_eval_pi _ x
  have hmem : ∀ᶠ w in l', ∀ x : p, w x ∈ s ∩ Ici (x : α) :=
    eventually_all.2 fun x ↦ (htend x).eventually self_mem_nhdsWithin
  have hlt : ∀ᶠ w in l', ∀ x y : p, x < y → w x < (y : α) :=
    eventually_all.2 fun x ↦ eventually_all.2 fun y ↦ eventually_imp_distrib_left.2 fun hxy ↦
      (htend x).eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy))
  have hval : ∀ᶠ w : p → α in l', c < eVariationOn (fun x ↦ f (w x)) univ := by
    refine eVariationOn.lowerSemicontinuous_aux (f := fun x : p ↦ f x) (fun x _ ↦ ?_) ?_
    · exact Tendsto.comp (isRightContinuousOn_iff_continuousWithinAt_inter_Ici.1 hf x
        (hp x.property)) (htend x)
    · rwa [← Subtype.coe_image_univ (p : Set α),
        ← eVariationOn.comp_eq_of_monotoneOn f _ ((Subtype.val_monotone _).monotoneOn _)] at hc
  -- The admissible choices of the `w x` contain a product of right neighbourhoods.
  obtain ⟨_, V, hV, hVsub⟩ := Filter.mem_pi'.1 (hmem.and (hlt.and hval))
  filter_upwards [eventually_all.2 fun x : p ↦ hd x (hp x.property) (V x) (hV x)] with i hi
  choose w hw using hi
  obtain ⟨hw', hw'', hcw⟩ := hVsub fun x _ ↦ (hw x).2
  refine hcw.trans_le (eVariationOn.comp_le_of_monotoneOn f w ?_ fun x _ ↦ (hw x).1)
  refine Monotone.monotoneOn (fun x y hxy ↦ ?_) _
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (hw'' x y hxy).le.trans (hw' y).2

/-- The variation of a right-continuous function on `s` is its variation on every subset `d` of `s`
such that each point `x` of `s` is a limit of points of `d` in `[x, ∞)`. -/
theorem IsRightContinuousOn.eVariationOn_eq_of_mem_closure_inter_Ici [ClosedIciTopology α]
    (hf : IsRightContinuousOn f s) (hds : d ⊆ s) (hd : ∀ x ∈ s, x ∈ closure (d ∩ Ici x)) :
    eVariationOn f d = eVariationOn f s := by
  refine tendsto_nhds_unique (f := fun _ : ℕ ↦ eVariationOn f d) (l := atTop)
    tendsto_const_nhds (hf.tendsto_eVariationOn (Eventually.of_forall fun _ ↦ hds)
      fun x hx U hU ↦ Eventually.of_forall fun _ ↦ ?_)
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨y, hyV, hyd, hyx⟩ := mem_closure_iff_nhds.1 (hd x hx) V hV
  exact ⟨y, hyd, hVU ⟨hyV, hds hyd, hyx⟩⟩

/-- **Variation along uniform grids.** The sums of the distances between the consecutive values of
a right-continuous function on `[a, b]` along the uniform grid `a + i (b - a) / n`, `i ≤ n`, tend to
its variation on `[a, b]`, whether or not the latter is finite. For `b < a` both are zero. -/
theorem IsRightContinuousOn.tendsto_sum_edist_grid {f : ℝ≥0 → M} {a b : ℝ≥0}
    (hf : IsRightContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        edist (f (a + i * ((b - a) / n))) (f (a + (i + 1) * ((b - a) / n)))) atTop
      (𝓝 (eVariationOn f (Icc a b))) := by
  rcases lt_or_ge b a with hba | hab
  · simp [tsub_eq_zero_of_le hba.le, Icc_eq_empty_of_lt hba]
  let u (n i : ℕ) : ℝ≥0 := a + i * ((b - a) / n)
  have hu (n : ℕ) : Monotone (u n) := fun i j hij ↦ by dsimp only [u]; gcongr
  have hend (n : ℕ) (hn : 1 ≤ n) : u n n = b := by
    simp only [u]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by lia)), add_tsub_cancel_of_le hab]
  have hmaps (n : ℕ) (hn : 1 ≤ n) : u n '' Iic n ⊆ Icc a b := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨le_self_add, (hu n hi).trans_eq (hend n hn)⟩
  refine (hf.tendsto_eVariationOn (d := fun n ↦ u n '' Iic n)
    ((eventually_ge_atTop 1).mono hmaps) fun x hx U hU ↦ ?_).congr fun n ↦ by
      simp [eVariationOn.image_range_of_monotone f (hu n), u]
  -- The first grid point to the right of `x` lies within one mesh of `x`.
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  filter_upwards [eventually_ge_atTop 1, (NNReal.tendsto_coe.2
    (tendsto_const_div_atTop_nhds_zero_nat (b - a))).eventually (gt_mem_nhds hε)] with n hn hmesh
  rcases hx.1.eq_or_lt with rfl | hax
  · exact ⟨a, ⟨0, Nat.zero_le n, by simp [u]⟩, hVU ⟨mem_of_mem_nhds hV, hx, self_mem_Ici⟩⟩
  obtain ⟨j, hj, hjx, hxj⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc (τ := u n) (n := n) (t := x)
    ⟨by simpa [u] using hax, hx.2.trans_eq (hend n hn).symm⟩
  have hmem : u n (j + 1) ∈ u n '' Iic n := mem_image_of_mem _ (Nat.succ_le_of_lt hj)
  refine ⟨u n (j + 1), hmem, hVU ⟨hεV ?_, hmaps n hn hmem, hxj⟩⟩
  have hstep : u n (j + 1) = u n j + (b - a) / n := by simp only [u]; push_cast; ring
  have h₁ := NNReal.coe_le_coe.2 hxj
  have h₂ := NNReal.coe_lt_coe.2 hjx
  have h₃ : (u n (j + 1) : ℝ) = u n j + ((b - a) / n : ℝ≥0) := by
    rw [hstep, NNReal.coe_add]
  rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- On a second-countable order, every set `s` has a countable subset `d` that computes the
variation on `s` of all right-continuous functions. -/
theorem Set.exists_countable_eVariationOn_eq [OrderTopology α] [SecondCountableTopology α]
    (s : Set α) :
    ∃ d ⊆ s, d.Countable ∧
      ∀ f : α → M, IsRightContinuousOn f s → eVariationOn f d = eVariationOn f s := by
  obtain ⟨d, hds, hdc, hd⟩ := exists_countable_subset_mem_closure_inter_Ici s
  exact ⟨d, hds, hdc, fun f hf ↦ hf.eVariationOn_eq_of_mem_closure_inter_Ici hds hd⟩

end Dense

namespace LocallyBoundedVariationOn

variable [OrderTopology α]

/-- A right-continuous function of locally bounded variation with values in a complete space is
càdlàg. -/
theorem isCadlag [CompleteSpace M] (hf : LocallyBoundedVariationOn f univ)
    (hc : IsRightContinuous f) : IsCadlag f :=
  ⟨hc, hf.exists_tendsto_nhdsLT⟩

/-- The cumulative variation, from any base point, of a right-continuous function of locally bounded
variation is right-continuous. -/
theorem isRightContinuous_variationOnFromTo (hf : LocallyBoundedVariationOn f univ)
    (hc : IsRightContinuous f) (a : α) : IsRightContinuous (variationOnFromTo f univ a) := by
  refine isRightContinuous_iff_continuousWithinAt_Ici.2 fun x ↦ ?_
  have hfx : LocallyBoundedVariationOn f (Ici x) := fun y z _ _ ↦
    (hf y z (mem_univ _) (mem_univ _)).mono (inter_subset_inter_left _ (subset_univ _))
  have hx : ContinuousWithinAt (variationOnFromTo f (Ici x) x) (Ici x) x :=
    (hfx.continuousWithinAt_variationOnFromTo_iff self_mem_Ici self_mem_Ici).2
      (isRightContinuous_iff_continuousWithinAt_Ici.1 hc x)
  -- From `x` on, the cumulative variation from `a` is a constant plus the one from `x`.
  have heq (y : α) (hy : y ∈ Ici x) : variationOnFromTo f univ a y =
      variationOnFromTo f univ a x + variationOnFromTo f (Ici x) x y := by
    rw [hf.variationOnFromTo_eq_add_toReal_eVariationOn_Icc (mem_univ a) (subset_univ _) hy,
      variationOnFromTo.eq_of_le _ _ hy, inter_eq_right.2 Icc_subset_Ici_self]
  exact (continuousWithinAt_const.add hx).congr heq (heq x self_mem_Ici)

/-- The variation up to `t` of a right-continuous function of locally bounded variation is
right-continuous in `t`. -/
theorem isRightContinuous_eVariationOn_Iic (hf : LocallyBoundedVariationOn f univ)
    (hc : IsRightContinuous f) : IsRightContinuous fun t ↦ eVariationOn f (Iic t) := by
  refine isRightContinuous_iff_continuousWithinAt_Ici.2 fun x ↦ ?_
  -- From `x` on, the variation up to `y` is that up to `x` plus the one between `x` and `y`.
  have heq (y : α) (hy : y ∈ Ici x) : eVariationOn f (Iic y) =
      eVariationOn f (Iic x) + ENNReal.ofReal (variationOnFromTo f univ x y) := by
    have hfin : eVariationOn f (Icc x y) ≠ ∞ := by
      simpa [BoundedVariationOn] using hf x y (mem_univ _) (mem_univ _)
    rw [variationOnFromTo.eq_of_le _ _ hy, univ_inter, ENNReal.ofReal_toReal hfin,
      ← eVariationOn.union f isGreatest_Iic (isLeast_Icc hy), Iic_union_Icc_eq_Iic hy]
  have hx := isRightContinuous_iff_continuousWithinAt_Ici.1
    (hf.isRightContinuous_variationOnFromTo hc x) x
  exact (continuousWithinAt_const.add
    (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt hx)).congr heq
      (heq x self_mem_Ici)

end LocallyBoundedVariationOn

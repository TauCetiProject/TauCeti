/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Variation of right-continuous functions

The variation of a right-continuous function on a set `s` is its variation on any subset `d` of `s`
that meets every right neighbourhood of every point of `s`
(`IsRightContinuousOn.eVariationOn_eq_of_mem_closure_inter_Ici`). On a second-countable order such
a `d` can be chosen countable, independently of the function
(`IsRightContinuousOn.exists_countable_eVariationOn_eq`), so that the variation of a
right-continuous path on an uncountable set depends only on countably many of its values. A dense
subset is not enough: it must contain the points isolated from the right in `s`.

A function of locally bounded variation with values in a complete space has left limits
(`LocallyBoundedVariationOn.exists_tendsto_nhdsLT`), so it is càdlàg as soon as it is
right-continuous (`LocallyBoundedVariationOn.isCadlag`), and its cumulative variation is
right-continuous where the function is
(`LocallyBoundedVariationOn.isRightContinuous_variationOnFromTo`).
-/

public section

open Filter Set
open scoped ENNReal Topology

variable {α M : Type*} [LinearOrder α] [TopologicalSpace α] [PseudoEMetricSpace M] {f : α → M}

section Dense

variable [OrderTopology α] {s d : Set α}

/-- The variation of a right-continuous function on `s` is its variation on every subset `d` of `s`
such that each point `x` of `s` is a limit of points of `d` in `[x, ∞)`. -/
theorem IsRightContinuousOn.eVariationOn_eq_of_mem_closure_inter_Ici
    (hf : IsRightContinuousOn f s) (hds : d ⊆ s) (hd : ∀ x ∈ s, x ∈ closure (d ∩ Ici x)) :
    eVariationOn f d = eVariationOn f s := by
  refine le_antisymm (eVariationOn.mono f hds) ?_
  rw [eVariationOn.eq_iSup_finset f s]
  refine iSup_le fun ⟨p, hp⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
  -- Move the points `x` of the finite set `p` to points `w x` of `d ∩ [x, ∞)` close to them.
  have hne (x : p) : (𝓝[d ∩ Ici (x : α)] (x : α)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hd x (hp x.property))
  let l : Filter (p → α) := Filter.pi fun x : p ↦ 𝓝[d ∩ Ici (x : α)] (x : α)
  have htend (x : p) : Tendsto (fun w : p → α ↦ w x) l (𝓝[d ∩ Ici (x : α)] (x : α)) :=
    tendsto_eval_pi _ x
  have hmem : ∀ᶠ w in l, ∀ x : p, w x ∈ d ∩ Ici (x : α) :=
    eventually_all.2 fun x ↦ (htend x).eventually self_mem_nhdsWithin
  have hlt : ∀ᶠ w in l, ∀ x y : p, x < y → w x < (y : α) :=
    eventually_all.2 fun x ↦ eventually_all.2 fun y ↦ eventually_imp_distrib_left.2 fun hxy ↦
      (htend x).eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxy))
  have hval : ∀ᶠ w : p → α in l, c < eVariationOn (fun x ↦ f (w x)) univ := by
    refine eVariationOn.lowerSemicontinuous_aux (f := fun x : p ↦ f x) (fun x _ ↦ ?_) ?_
    · exact Tendsto.comp ((isRightContinuousOn_iff_continuousWithinAt_inter_Ici.1 hf x
        (hp x.property)).mono (inter_subset_inter_left _ hds)) (htend x)
    · rwa [← Subtype.coe_image_univ (p : Set α),
        ← eVariationOn.comp_eq_of_monotoneOn f _ ((Subtype.val_monotone _).monotoneOn _)] at hc
  obtain ⟨w, hw, hw', hcw⟩ := (hmem.and (hlt.and hval)).exists
  refine hcw.trans_le (eVariationOn.comp_le_of_monotoneOn f w ?_ fun x _ ↦ (hw x).1)
  refine Monotone.monotoneOn (fun x y hxy ↦ ?_) _
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  · exact (hw' x y hxy).le.trans (hw y).2

/-- On a second-countable order, every set `s` has a countable subset `d` that computes the
variation on `s` of all right-continuous functions. -/
theorem IsRightContinuousOn.exists_countable_eVariationOn_eq [SecondCountableTopology α]
    (s : Set α) :
    ∃ d ⊆ s, d.Countable ∧
      ∀ f : α → M, IsRightContinuousOn f s → eVariationOn f d = eVariationOn f s := by
  obtain ⟨d, hds, hdc, hd⟩ := exists_countable_subset_mem_closure_inter_Ici s
  exact ⟨d, hds, hdc, fun f hf ↦ hf.eVariationOn_eq_of_mem_closure_inter_Ici hds hd⟩

end Dense

namespace LocallyBoundedVariationOn

variable [OrderTopology α]

/-- A function of locally bounded variation with values in a complete space has a left limit at
every point. -/
theorem exists_tendsto_nhdsLT [CompleteSpace M] (hf : LocallyBoundedVariationOn f univ) (x : α) :
    ∃ l, Tendsto f (𝓝[<] x) (𝓝 l) := by
  rcases (Iio x).eq_empty_or_nonempty with h | ⟨b, hb⟩
  · exact ⟨f x, by simp [h]⟩
  · have h := (hf b x (mem_univ _) (mem_univ _)).exists_tendsto_left x
    rwa [univ_inter, show Icc b x ∩ Iio x = Ico b x by grind, nhdsWithin_Ico_eq_nhdsLT hb] at h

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

end LocallyBoundedVariationOn

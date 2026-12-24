/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The jumps of a function of bounded variation

The jumps `edist (f x) (f.leftLim x)` of a function `f` of bounded variation on `[a, b]`, taken over
the times `x ∈ (a, b]`, add up to at most the variation of `f` on `[a, b]`. In particular a real
function of bounded variation has absolutely summable jumps. No continuity is assumed: a jump is
measured against the left limit, which exists because `f` has bounded variation.

These bounds control the contribution of the jumps of a finite-variation path to sums of
products of increments, such as the discrete covariation of two càdlàg paths.

* `BoundedVariationOn.sum_edist_leftLim_le` and `BoundedVariationOn.tsum_edist_leftLim_le`: the
  jumps in `(a, b]` add up to at most `eVariationOn f (Icc a b)`.
* `BoundedVariationOn.summable_dist_leftLim` and `BoundedVariationOn.tsum_dist_leftLim_le`: the
  real-valued form, for a pseudometric target.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace BoundedVariationOn

variable {α M : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : α → M} {a b : α}

section PseudoEMetric

variable [PseudoEMetricSpace M] [CompleteSpace M]

/-- The jumps of a function of bounded variation at finitely many times of `(a, b]` add up to at
most its variation on `[a, b]`. -/
theorem sum_edist_leftLim_le (hf : BoundedVariationOn f (Icc a b)) {F : Finset α}
    (hF : ∀ x ∈ F, x ∈ Ioc a b) :
    ∑ x ∈ F, edist (f x) (f.leftLim x) ≤ eVariationOn f (Icc a b) := by
  classical
  induction F using Finset.induction_on_max generalizing b with
  | empty => simp
  | insert m F hlt ih =>
    obtain ⟨ham, hmb⟩ := hF m (Finset.mem_insert_self m F)
    rw [Finset.sum_insert fun h ↦ (hlt m h).false]
    -- The jumps at the earlier times are bounded by the variation on `[a, m)`.
    have hF' : ∑ x ∈ F, edist (f x) (f.leftLim x) ≤ eVariationOn f (Ico a m) := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · simp
      have hc := hlt _ (F.max'_mem hne)
      refine (ih (hf.mono (Icc_subset_Icc_right (hc.le.trans hmb)))
        fun x hx ↦ ⟨(hF x (Finset.mem_insert_of_mem hx)).1, F.le_max' x hx⟩).trans ?_
      exact eVariationOn.mono f fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc⟩
    rcases eq_or_neBot (𝓝[<] m) with hbot | hbot
    · -- `m` is isolated from the left, so `f` has no jump there.
      rw [leftLim_eq_of_eq_bot f hbot, edist_self, zero_add]
      exact hF'.trans (eVariationOn.mono f fun x hx ↦ ⟨hx.1, hx.2.le.trans hmb⟩)
    -- The variation on `[a, m]` is the variation on `[a, m)` plus the jump at `m`.
    have hIco (c : α) (hc : m ≤ c) : Icc a c ∩ Iio m = Ico a m := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hc⟩, h.2⟩⟩
    obtain ⟨l, hl⟩ := hf.exists_tendsto_left m
    rw [hIco b hmb, nhdsWithin_Ico_eq_nhdsLT ham] at hl
    have hlim : Tendsto f (𝓝[Icc a m ∩ Iio m] m) (𝓝 (f.leftLim m)) := by
      rw [hIco m le_rfl, nhdsWithin_Ico_eq_nhdsLT ham]
      exact tendsto_leftLim_of_tendsto ⟨l, hl⟩
    have hne : (𝓝[Icc a m ∩ Iio m] m).NeBot := by
      rwa [hIco m le_rfl, nhdsWithin_Ico_eq_nhdsLT ham]
    have hsplit := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist hne
      (right_mem_Icc.mpr ham.le) hlim
    rw [hIco m le_rfl, show Icc a m ∩ Iic m = Icc a m by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Iic]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2⟩⟩]
      at hsplit
    calc edist (f m) (f.leftLim m) + ∑ x ∈ F, edist (f x) (f.leftLim x)
        ≤ eVariationOn f (Ico a m) + edist (f m) (f.leftLim m) := by
          rw [add_comm]; gcongr
      _ = eVariationOn f (Icc a m) := hsplit.symm
      _ ≤ eVariationOn f (Icc a b) := eVariationOn.mono f (Icc_subset_Icc_right hmb)

/-- The jumps of a function of bounded variation in `(a, b]` add up to at most its variation on
`[a, b]`. -/
theorem tsum_edist_leftLim_le (hf : BoundedVariationOn f (Icc a b)) :
    ∑' x : Ioc a b, edist (f x) (f.leftLim x) ≤ eVariationOn f (Icc a b) := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
  have := Finset.sum_map F (Function.Embedding.subtype _) (fun x ↦ edist (f x) (f.leftLim x))
  rw [Function.Embedding.coe_subtype] at this
  rw [← this]
  refine hf.sum_edist_leftLim_le fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
  exact y.property

end PseudoEMetric

section PseudoMetric

variable [PseudoMetricSpace M] [CompleteSpace M]

/-- The jumps of a function of bounded variation in `(a, b]` are summable. -/
theorem summable_dist_leftLim (hf : BoundedVariationOn f (Icc a b)) :
    Summable fun x : Ioc a b ↦ dist (f x) (f.leftLim x) := by
  simp only [dist_edist]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top hf hf.tsum_edist_leftLim_le)

/-- The jumps of a function of bounded variation in `(a, b]` add up to at most its variation on
`[a, b]`. -/
theorem tsum_dist_leftLim_le (hf : BoundedVariationOn f (Icc a b)) :
    ∑' x : Ioc a b, dist (f x) (f.leftLim x) ≤ (eVariationOn f (Icc a b)).toReal := by
  simp only [dist_edist]
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ edist_ne_top _ _]
  exact ENNReal.toReal_mono hf hf.tsum_edist_leftLim_le

end PseudoMetric

end BoundedVariationOn

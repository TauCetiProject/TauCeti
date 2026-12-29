/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Topology.Algebra.InfiniteSum.Group
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.LeftRight

/-!
# Cumulative sums on a linear order

Let `φ` be a family of vectors indexed by a linear order `ι`, not necessarily countable. Its
cumulative sum is the function `t ↦ ∑' s : Iic t, φ s`. It is the discrete counterpart of a
cumulative integral: for instance the sum of the squared jumps of a càdlàg path up to time `t`. The
sums over `Iic t` and `Iio t` differ by `φ t`, and `φ t` is the jump of the cumulative sum at every
`t` which is a limit from the left. This file develops its elementary theory, when `φ` is summable
on every `Iic t`. Absolute summability is only needed for the variation to be locally bounded.

The order `ι` may have gaps. At a point `t` with a predecessor the left limit of any function is its
value at `t`, so the jump in the sense of `Function.leftLim` is zero there, and the statement about
jumps assumes that `𝓝[<] t` is nontrivial.

## Main results

* `Summable.tsum_Iic_sub_tsum_Iic`: the increment over `(a, b]` is `∑' s : Ioc a b, φ s`.
* `TauCeti.monotone_tsum_Iic`: a cumulative sum is monotone if `φ t ≥ 0` for every `t` which is not
  a least element.
* `Summable.tendsto_tsum_Iic_nhdsGT`, `Summable.tendsto_tsum_Iic_nhdsLT`: a cumulative sum is
  right-continuous, and its limit from the left at `t` is `∑' s : Iio t, φ s`. So it is càdlàg
  (`TauCeti.isCadlag_tsum_Iic`), and its jump at `t` is `φ t` when `𝓝[<] t` is nontrivial
  (`Summable.tsum_Iic_sub_leftLim`). These results also have multiplicative versions.
* `Summable.eVariationOn_tsum_Iic`: its variation on `[a, b]` is `∑' s : Ioc a b, ‖φ s‖ₑ`. So it has
  locally bounded variation if `φ` is absolutely summable on every `Iic t`
  (`TauCeti.locallyBoundedVariationOn_tsum_Iic`).
* `TauCeti.tsum_eq_iSup_tsum_Iic`: for `φ` with values in a complete canonically ordered monoid such
  as `ℝ≥0∞`, the sum over all indices is the supremum of the cumulative sums. Here the order need
  only be directed.
* `IsLowerSet.tsum_eq_iSup_tsum_Iic`: for such `φ`, the sum over a lower set, for instance `Iio t`,
  is the supremum of the cumulative sums at its points.
* `ENNReal.tendsto_tsum_Iic_nhdsGT`, `ENNReal.tendsto_tsum_Iic_nhdsLT`: one-sided limits for `φ`
  with values in `ℝ≥0∞`. The limit from the left needs no finiteness.
* `ENNReal.monotone_toReal_tsum_Iic`, `ENNReal.isRightContinuous_toReal_tsum_Iic`: the real
  cumulative sum of an `ℝ≥0∞`-valued family is monotone and right-continuous, when it is finite.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
`tsum_Iic_sub_tsum_Iic` and `locallyBoundedVariationOn_tsum_Iic` of
`BrownianMotion/Ito/FunctionSemimartingale.lean`, `tendsto_tsum_Iic_nhdsGT` of
`BrownianMotion/Ito/Pathwise.lean`, and `tsum_lt_le_iSup_jumpSqSum` and
`continuousWithinAt_jumpSqSum_toReal` of
`BrownianMotion/MartingaleStructure/QuadraticVariation.lean`. The last two are about the squared
jumps of a process there, and about an arbitrary family here. The limits from the left and the
value of the variation are not in that source.
-/

public section

open Filter Set
open scoped ENNReal Topology

/-! ### Increments -/

section Increments

/-- The product over `Iio t` times the factor at `t` is the product over `Iic t`. -/
@[to_additive /-- The sum over `Iio t` plus the term at `t` is the sum over `Iic t`. -/]
theorem Multipliable.tprod_Iio_mul_eq_tprod_Iic {ι M : Type*} [PartialOrder ι] [CommMonoid M]
    [TopologicalSpace M] [ContinuousMul M] [T2Space M] {φ : ι → M} {t : ι}
    (h : Multipliable fun s : Iio t ↦ φ s) :
    (∏' s : Iio t, φ s) * φ t = ∏' s : Iic t, φ s := by
  rw [← Iio_union_right, h.tprod_union_of_disjoint (by simp)
    ((Set.finite_singleton t).multipliable φ), tprod_singleton t φ]

/-- The cumulative product of a family which is multipliable on every `Iic t` is monotone if its
factors are at least one, except possibly at a least element. -/
@[to_additive /-- The cumulative sum of a family which is summable on every `Iic t` is monotone if
its terms are nonnegative, except possibly at a least element. -/]
theorem TauCeti.monotone_tprod_Iic {ι M : Type*} [Preorder ι] [CommMonoid M] [Preorder M]
    [IsOrderedMonoid M] [TopologicalSpace M] [OrderClosedTopology M] {φ : ι → M}
    (hφ : ∀ t : ι, Multipliable fun s : Iic t ↦ φ s) (h : ∀ t, ¬IsBot t → 1 ≤ φ t) :
    Monotone fun t : ι ↦ ∏' s : Iic t, φ s := fun s t hst ↦
  (hφ s).tprod_le_tprod_of_inj (inclusion (Iic_subset_Iic.2 hst)) (inclusion_injective _)
    (fun r hr ↦ h r fun hbot ↦ hr ⟨⟨r, hbot s⟩, rfl⟩) (fun _ ↦ le_rfl) (hφ t)

variable {ι M : Type*} [LinearOrder ι] {φ : ι → M} {a b : ι}

/-- The product over `Iic a` times the product over `Ioc a b` is the product over `Iic b`. -/
@[to_additive /-- The sum over `Iic a` plus the sum over `Ioc a b` is the sum over `Iic b`. -/]
theorem Multipliable.tprod_Iic_mul_tprod_Ioc [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [T2Space M] (ha : Multipliable fun s : Iic a ↦ φ s) (hb : Multipliable fun s : Ioc a b ↦ φ s)
    (hab : a ≤ b) :
    (∏' s : Iic a, φ s) * ∏' s : Ioc a b, φ s = ∏' s : Iic b, φ s := by
  rw [← Iic_union_Ioc_eq_Iic hab]
  exact (ha.tprod_union_of_disjoint (Iic_disjoint_Ioc le_rfl) hb).symm

/-- The quotient of the products over `Iic b` and `Iic a` is the product over `Ioc a b`. -/
@[to_additive /-- The increment over `(a, b]` of a cumulative sum is the sum over `Ioc a b`. -/]
theorem Multipliable.tprod_Iic_div_tprod_Iic [CommGroup M] [UniformSpace M] [IsUniformGroup M]
    [CompleteSpace M] [T2Space M] (h : Multipliable fun s : Iic b ↦ φ s) (hab : a ≤ b) :
    (∏' s : Iic b, φ s) / ∏' s : Iic a, φ s = ∏' s : Ioc a b, φ s := by
  have ha : Multipliable fun s : Iic a ↦ φ s :=
    h.comp_injective (inclusion_injective (Iic_subset_Iic.2 hab))
  have hb : Multipliable fun s : Ioc a b ↦ φ s :=
    h.comp_injective (inclusion_injective Ioc_subset_Iic_self)
  rw [← ha.tprod_Iic_mul_tprod_Ioc hb hab, mul_div_cancel_left]

end Increments

/-! ### Sums as suprema of cumulative sums -/

/-- In a complete canonically ordered monoid such as `ℝ≥0∞`, the sum of a family indexed by a
directed order is the supremum of its cumulative sums. -/
theorem TauCeti.tsum_eq_iSup_tsum_Iic {ι M : Type*} [Preorder ι] [IsDirectedOrder ι]
    [AddCommMonoid M] [CompleteLattice M] [CanonicallyOrderedAdd M] [TopologicalSpace M]
    [SupConvergenceClass M] [OrderClosedTopology M] (φ : ι → M) :
    ∑' s, φ s = ⨆ t : ι, ∑' s : Iic t, φ s := by
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := M)
  refine le_antisymm ?_ (iSup_le fun t ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective φ)
  cases isEmpty_or_nonempty ι
  · exact tsum_empty.trans_le zero_le
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  -- The finite set `F` has an upper bound `t`, so its sum is at most the one up to `t`.
  obtain ⟨t, ht⟩ := F.exists_le
  exact le_iSup_of_le t ((F.tsum_subtype' φ).ge.trans
    (tsum_mono_subtype φ fun s hs ↦ ht s (Finset.mem_coe.1 hs)))

/-- In a complete canonically ordered monoid such as `ℝ≥0∞`, the sum of a family over a lower set
`I` of a linear order is the supremum of its cumulative sums at the points of `I`. For `I = Iio t`,
the sum over the indices strictly before `t` is the supremum of the sums up to the indices before
`t`. -/
theorem IsLowerSet.tsum_eq_iSup_tsum_Iic {ι M : Type*} [LinearOrder ι] [AddCommMonoid M]
    [CompleteLattice M] [CanonicallyOrderedAdd M] [TopologicalSpace M] [SupConvergenceClass M]
    [OrderClosedTopology M] {I : Set ι} (hI : IsLowerSet I) (φ : ι → M) :
    ∑' s : I, φ s = ⨆ t ∈ I, ∑' s : Iic t, φ s := by
  rw [TauCeti.tsum_eq_iSup_tsum_Iic fun s : I ↦ φ s, iSup_subtype']
  refine iSup_congr fun t ↦ ?_
  rw [← tsum_image φ Subtype.val_injective.injOn, ← preimage_subtypeVal_Iic,
    Subtype.image_preimage_val, inter_eq_right.2 (hI.Iic_subset t.property)]

/-! ### One-sided limits -/

section OneSided

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] {t T : ι}

section Group

variable {M : Type*} [CommGroup M] [UniformSpace M] [IsUniformGroup M] [CompleteSpace M] [T2Space M]
  {φ : ι → M}

/-- A cumulative product is right-continuous at `t` if the family is multipliable up to some time
after `t`. -/
@[to_additive /-- A cumulative sum is right-continuous at `t` if the family is summable up to some
time after `t`. -/]
theorem Multipliable.tendsto_tprod_Iic_nhdsGT [ClosedIciTopology ι]
    (hφ : Multipliable fun s : Iic T ↦ φ s) (htT : t < T) :
    Tendsto (fun u ↦ ∏' s : Iic u, φ s) (𝓝[>] t) (𝓝 (∏' s : Iic t, φ s)) := by
  refine hφ.tendsto_tprod_subtype (TauCeti.eventually_nhdsGT_mem_Iic_iff t) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
  exact Iic_subset_Iic.2 (le_of_lt hu)

/-- The limit from the left at `t` of a cumulative product is the product over the indices strictly
before `t`. -/
@[to_additive /-- The limit from the left at `t` of a cumulative sum is the sum over the indices
strictly before `t`. -/]
theorem Multipliable.tendsto_tprod_Iic_nhdsLT [ClosedIicTopology ι]
    (hφ : Multipliable fun s : Iio t ↦ φ s) :
    Tendsto (fun u ↦ ∏' s : Iic u, φ s) (𝓝[<] t) (𝓝 (∏' s : Iio t, φ s)) := by
  refine hφ.tendsto_tprod_subtype (TauCeti.eventually_nhdsLT_mem_Iic_iff t) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Iic_subset_Iio.2 hu

/-- The cumulative product of a family which is multipliable on every `Iic T` is càdlàg. -/
@[to_additive /-- The cumulative sum of a family which is summable on every `Iic T` is càdlàg. -/]
theorem TauCeti.isCadlag_tprod_Iic [OrderClosedTopology ι]
    (hφ : ∀ T : ι, Multipliable fun s : Iic T ↦ φ s) :
    IsCadlag fun t : ι ↦ ∏' s : Iic t, φ s where
  isRightContinuous := isRightContinuous_of_forall_lt fun _ T ↦ (hφ T).tendsto_tprod_Iic_nhdsGT
  tendsto_nhdsLT t := ⟨_, Multipliable.tendsto_tprod_Iic_nhdsLT <|
    (hφ t).comp_injective (inclusion_injective Iio_subset_Iic_self)⟩

/-- The jump at `t` of a cumulative product is the factor `φ t`, if `t` is a limit from the
left. -/
@[to_additive /-- The jump at `t` of a cumulative sum is the term `φ t`, if `t` is a limit from the
left. -/]
theorem Multipliable.tprod_Iic_div_leftLim [OrderTopology ι] [(𝓝[<] t).NeBot]
    (hφ : Multipliable fun s : Iio t ↦ φ s) :
    (∏' s : Iic t, φ s) / Function.leftLim (fun u ↦ ∏' s : Iic u, φ s) t = φ t := by
  rw [leftLim_eq_of_tendsto hφ.tendsto_tprod_Iic_nhdsLT, ← hφ.tprod_Iio_mul_eq_tprod_Iic,
    mul_div_cancel_left]

end Group

namespace ENNReal

variable {φ : ι → ℝ≥0∞}

/-- An `ℝ≥0∞`-valued cumulative sum is right-continuous at `t` if it is finite at some time after
`t`. -/
theorem tendsto_tsum_Iic_nhdsGT [ClosedIciTopology ι] (htT : t < T) (hφ : ∑' s : Iic T, φ s ≠ ∞) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[>] t) (𝓝 (∑' s : Iic t, φ s)) := by
  refine tendsto_tsum_subtype_of_ne_top hφ (TauCeti.eventually_nhdsGT_mem_Iic_iff t) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
  exact Iic_subset_Iic.2 (le_of_lt hu)

/-- The limit from the left at `t` of an `ℝ≥0∞`-valued cumulative sum is the sum over the indices
strictly before `t`, even if it is infinite. -/
theorem tendsto_tsum_Iic_nhdsLT [ClosedIicTopology ι] (φ : ι → ℝ≥0∞) (t : ι) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[<] t) (𝓝 (∑' s : Iio t, φ s)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [(IsLowerSet.Iio t).tsum_eq_iSup_tsum_Iic] at hc
    obtain ⟨v, hv, hcv⟩ := lt_biSup_iff.1 hc
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv)] with u hu
    exact hcv.trans_le (tsum_mono_subtype φ (Iic_subset_Iic.2 (le_of_lt hu)))
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (tsum_mono_subtype φ (Iic_subset_Iio.2 hu)).trans_lt hc

omit [TopologicalSpace ι] in
/-- The real cumulative sum of an `ℝ≥0∞`-valued family with finite sums on every `Iic T` is
monotone. -/
theorem monotone_toReal_tsum_Iic (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) :
    Monotone fun t : ι ↦ (∑' s : Iic t, φ s).toReal :=
  fun _ v huv ↦ ENNReal.toReal_mono (hφ v) (tsum_mono_subtype φ (Iic_subset_Iic.2 huv))

/-- The real cumulative sum of an `ℝ≥0∞`-valued family with finite sums on every `Iic T` is
right-continuous. -/
theorem isRightContinuous_toReal_tsum_Iic [ClosedIciTopology ι]
    (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) :
    IsRightContinuous fun t : ι ↦ (∑' s : Iic t, φ s).toReal :=
  TauCeti.isRightContinuous_of_forall_lt fun t T hT ↦
    (ENNReal.tendsto_toReal (hφ t)).comp (tendsto_tsum_Iic_nhdsGT hT (hφ T))

end ENNReal

end OneSided

/-! ### Variation -/

section Variation

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E] [CompleteSpace E] {φ : ι → E}
  {a b : ι}

private theorem Summable.edist_tsum_Iic (hφ : Summable fun s : Iic b ↦ φ s) (hab : a ≤ b) :
    edist (∑' s : Iic a, φ s) (∑' s : Iic b, φ s) = ‖∑' s : Ioc a b, φ s‖ₑ := by
  rw [edist_comm, eDist_eq_eNorm_sub, hφ.tsum_Iic_sub_tsum_Iic hab]

private theorem Summable.eVariationOn_tsum_Iic_le (hφ : Summable fun s : Iic b ↦ φ s) :
    eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a b) ≤ ∑' s : Ioc a b, ‖φ s‖ₑ := by
  refine iSup_le fun ⟨n, u, hu, hmem⟩ ↦ ?_
  have key (m : ℕ) : ∑ i ∈ Finset.range m,
      edist (∑' s : Iic (u (i + 1)), φ s) (∑' s : Iic (u i), φ s) ≤
        ∑' s : Ioc (u 0) (u m), ‖φ s‖ₑ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← Ioc_union_Ioc_eq_Ioc (hu m.zero_le) (hu m.le_succ),
        CompleteLattice.summable.tsum_union_of_disjoint (f := fun s ↦ ‖φ s‖ₑ)
          (Ioc_disjoint_Ioc_of_le le_rfl) CompleteLattice.summable]
      gcongr
      have hφm : Summable fun s : Iic (u (m + 1)) ↦ φ s :=
        hφ.comp_injective (inclusion_injective (Iic_subset_Iic.2 (hmem (m + 1)).2))
      rw [edist_comm, hφm.edist_tsum_Iic (hu m.le_succ)]
      exact eNorm_tsum_le_tsum_eNorm
  exact (key n).trans (tsum_mono_subtype (fun s ↦ ‖φ s‖ₑ)
    (Ioc_subset_Ioc (hmem 0).1 (hmem n).2))

/-- The finite sums of the norms over `(a, b]` are at most the variation on `[a, b]`. -/
private theorem sum_enorm_le_eVariationOn_tsum_Iic (F : Finset ι) :
    ∀ b, (Summable fun s : Iic b ↦ φ s) → (∀ s ∈ F, s ∈ Ioc a b) →
      ∑ s ∈ F, ‖φ s‖ₑ ≤ eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a b) := by
  -- Add the points of `F` one by one in increasing order, and bound the contribution of the last
  -- one by the limit of the increments from the left.
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert m F hF ih =>
    intro b hφ hmem
    -- The statement does not involve a topology on `ι`. The order topology is only used in this
    -- proof, for the limit of the cumulative sum from the left at `m`.
    let _ : TopologicalSpace ι := Preorder.topology ι
    have _ : OrderTopology ι := ⟨rfl⟩
    have ham : a < m := (hmem m (F.mem_insert_self m)).1
    have hmb : m ≤ b := (hmem m (F.mem_insert_self m)).2
    have hφm : Summable fun s : Iic m ↦ φ s :=
      hφ.comp_injective (inclusion_injective (Iic_subset_Iic.2 hmb))
    rw [Finset.sum_insert fun h ↦ (hF m h).false, add_comm]
    refine le_trans ?_ (eVariationOn.mono _ (Icc_subset_Icc_right hmb))
    -- Adding the increment between `u` and `m` for `u` in `[a, m)` after all points of `F`.
    have step {u : ι} (hau : a ≤ u) (hum : u < m) (hFu : ∀ s ∈ F, s ≤ u) :
        ∑ s ∈ F, ‖φ s‖ₑ + edist (∑' s : Iic u, φ s) (∑' s : Iic m, φ s) ≤
          eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a m) := by
      have h := eVariationOn.Icc_add_Icc (fun t ↦ ∑' s : Iic t, φ s) (s := univ) hau hum.le
        (mem_univ u)
      simp only [univ_inter] at h
      rw [← h]
      gcongr
      · exact ih u (hφm.comp_injective (inclusion_injective (Iic_subset_Iic.2 hum.le)))
          fun s hs ↦ ⟨(hmem s (Finset.mem_insert_of_mem hs)).1, hFu s hs⟩
      · exact eVariationOn.edist_le (fun t ↦ ∑' s : Iic t, φ s) (left_mem_Icc.2 hum.le)
          (right_mem_Icc.2 hum.le)
    rcases (𝓝[<] m).eq_or_neBot with hbot | _
    · obtain ⟨c, hcm⟩ : ∃ c, c ⋖ m :=
        (nhdsLT_eq_bot_iff.1 hbot).resolve_left fun h ↦ (h a).not_gt ham
      have h := step (hcm.le_of_lt ham) hcm.lt fun s hs ↦ hcm.le_of_lt (hF s hs)
      rwa [hφm.edist_tsum_Iic hcm.le, hcm.Ioc_eq, tsum_singleton m φ] at h
    · have hφm' : Summable fun s : Iio m ↦ φ s :=
        hφm.comp_injective (inclusion_injective Iio_subset_Iic_self)
      have hlim := hφm'.tendsto_tsum_Iic_nhdsLT.edist
        (tendsto_const_nhds (x := ∑' s : Iic m, φ s))
      have hjump : edist (∑' s : Iio m, φ s) (∑' s : Iic m, φ s) = ‖φ m‖ₑ := by
        rw [← hφm'.tsum_Iio_add_eq_tsum_Iic, edist_comm, eDist_eq_eNorm_sub, add_sub_cancel_left]
      rw [hjump] at hlim
      refine le_of_tendsto (hlim.const_add _) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ham),
        F.eventually_all.2 fun s hs ↦ mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hF s hs))]
        with u hum hau hFu
      exact step (le_of_lt hau) hum fun s hs ↦ le_of_lt (hFu s hs)

/-- The variation on `[a, b]` of the cumulative sum of a family which is summable on `Iic b` is the
sum of the norms over `(a, b]`, which may be infinite. -/
theorem Summable.eVariationOn_tsum_Iic (hφ : Summable fun s : Iic b ↦ φ s) (a : ι) :
    eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a b) = ∑' s : Ioc a b, ‖φ s‖ₑ := by
  refine le_antisymm hφ.eVariationOn_tsum_Iic_le ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have h := sum_enorm_le_eVariationOn_tsum_Iic (a := a) (F.map (.subtype _)) b hφ
    fun _ hs ↦ F.property_of_mem_map_subtype hs
  simpa using h

/-- The cumulative sum of a family which is absolutely summable on `Iic T` for every `T` in `S` has
locally bounded variation on `S`. -/
theorem TauCeti.locallyBoundedVariationOn_tsum_Iic {S : Set ι}
    (hφ : ∀ T ∈ S, Summable fun s : Iic T ↦ ‖φ s‖) :
    LocallyBoundedVariationOn (fun t ↦ ∑' s : Iic t, φ s) S := by
  intro a b _ hb
  refine ne_top_of_le_ne_top ?_ (eVariationOn.mono _ inter_subset_right)
  rw [(hφ b hb).of_norm.eVariationOn_tsum_Iic]
  have h : Summable fun s : Ioc a b ↦ ‖φ s‖ :=
    (hφ b hb).comp_injective (inclusion_injective Ioc_subset_Iic_self)
  simpa only [ofReal_norm] using h.tsum_ofReal_ne_top

end Variation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Cumulative sums on a linear order

Let `φ` be a family of vectors indexed by a linear order `ι`, not necessarily countable. Its
cumulative sum is the function `t ↦ ∑' s : Iic t, φ s`. It is the discrete counterpart of a
cumulative integral, and the function which jumps by `φ s` at each time `s`: for instance the sum of
the squared jumps of a càdlàg path up to time `t`. This file develops its elementary theory, when
`φ` is absolutely summable on every `Iic t`.

The order `ι` may have gaps. At a point `t` with a predecessor the left limit of any function is its
value at `t`, so the statements about jumps are about limits along `𝓝[<] t`, and those about
`Function.leftLim` assume that `𝓝[<] t` is nontrivial.

## Main results

* `Summable.tsum_Iic_sub_tsum_Iic`: the increment over `(a, b]` is `∑' s : Ioc a b, φ s`.
* `TauCeti.tendsto_tsum_Iic_nhdsGT`, `TauCeti.tendsto_tsum_Iic_nhdsLT`: a cumulative sum is
  right-continuous, and its limit from the left at `t` is `∑' s : Iio t, φ s`. So it is càdlàg
  (`TauCeti.isCadlag_tsum_Iic`), and its jump at `t` is `φ t` when `𝓝[<] t` is nontrivial
  (`TauCeti.tsum_Iic_sub_leftLim`).
* `TauCeti.eVariationOn_tsum_Iic`: its variation on `[a, b]` is `∑' s : Ioc a b, ‖φ s‖ₑ`. So it has
  locally bounded variation (`TauCeti.locallyBoundedVariationOn_tsum_Iic`).
* `IsLowerSet.tsum_eq_iSup_tsum_Iic`: for `φ` with values in a complete canonically ordered monoid
  such as `ℝ≥0∞`, the sum over a lower set, for instance `Iio t`, is the supremum of the cumulative
  sums at its points.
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

private theorem summable_subtype_mono {ι M : Type*} [AddCommGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [CompleteSpace M] {φ : ι → M} {A B : Set ι}
    (h : Summable fun s : B ↦ φ s) (hAB : A ⊆ B) : Summable fun s : A ↦ φ s :=
  h.comp_injective (inclusion_injective hAB)

/-! ### Increments -/

section Increments

variable {ι M : Type*} [LinearOrder ι] {φ : ι → M} {a b t : ι}

/-- The product over `Iic a` times the product over `Ioc a b` is the product over `Iic b`. -/
@[to_additive /-- The sum over `Iic a` plus the sum over `Ioc a b` is the sum over `Iic b`. -/]
theorem Multipliable.tprod_Iic_mul_tprod_Ioc [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [T2Space M] (ha : Multipliable fun s : Iic a ↦ φ s) (hb : Multipliable fun s : Ioc a b ↦ φ s)
    (hab : a ≤ b) :
    (∏' s : Iic a, φ s) * ∏' s : Ioc a b, φ s = ∏' s : Iic b, φ s := by
  rw [← Iic_union_Ioc_eq_Iic hab]
  exact (ha.tprod_union_of_disjoint (Iic_disjoint_Ioc le_rfl) hb).symm

/-- The product over `Iio t` times the factor at `t` is the product over `Iic t`. -/
@[to_additive /-- The sum over `Iio t` plus the term at `t` is the sum over `Iic t`. -/]
theorem Multipliable.tprod_Iio_mul [CommMonoid M] [TopologicalSpace M] [ContinuousMul M]
    [T2Space M] (h : Multipliable fun s : Iio t ↦ φ s) :
    (∏' s : Iio t, φ s) * φ t = ∏' s : Iic t, φ s := by
  rw [← Iio_union_right, h.tprod_union_of_disjoint (by simp)
    ((Set.finite_singleton t).multipliable φ), tprod_singleton t φ]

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

/-! ### The sum over a lower set -/

/-- In a complete canonically ordered monoid such as `ℝ≥0∞`, the sum of a family over a lower set
`I` of a linear order is the supremum of its cumulative sums at the points of `I`. For `I = Iio t`,
the sum over the indices strictly before `t` is the supremum of the sums up to the indices before
`t`. -/
theorem IsLowerSet.tsum_eq_iSup_tsum_Iic {ι M : Type*} [LinearOrder ι] [AddCommMonoid M]
    [CompleteLattice M] [CanonicallyOrderedAdd M] [IsOrderedAddMonoid M] [TopologicalSpace M]
    [SupConvergenceClass M] [OrderClosedTopology M] {I : Set ι} (hI : IsLowerSet I) (φ : ι → M) :
    ∑' s : I, φ s = ⨆ t ∈ I, ∑' s : Iic t, φ s := by
  refine le_antisymm ?_ (iSup₂_le fun t ht ↦ tsum_mono_subtype φ (hI.Iic_subset ht))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  refine le_iSup₂_of_le (F.max' hF : ι) (F.max' hF).property ?_
  calc ∑ s ∈ F, φ s = ∑ s ∈ F.map (.subtype _), φ s := by simp
    _ = ∑' s : (F.map (.subtype _) : Set ι), φ s := (Finset.tsum_subtype _ φ).symm
    _ ≤ ∑' s : Iic (F.max' hF : ι), φ s := tsum_mono_subtype φ fun s hs ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hs)
      exact F.le_max' r hr

/-! ### One-sided limits -/

namespace TauCeti

/-- **Dominated convergence for sums over a varying set.** If each index is eventually in `S u`
exactly when it is in `S₀`, and `S u` is eventually contained in a set on which `φ` is absolutely
summable, then the sums of `φ` over `S u` tend to its sum over `S₀`. -/
theorem tendsto_tsum_subtype_of_summable_norm {α ι E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {l : Filter α} {S : α → Set ι} {S₀ B : Set ι} {φ : ι → E}
    (hφ : Summable fun s : B ↦ ‖φ s‖) (hS : ∀ s, ∀ᶠ u in l, s ∈ S u ↔ s ∈ S₀)
    (hB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∑' s : S u, φ s) l (𝓝 (∑' s : S₀, φ s)) := by
  simp_rw [tsum_subtype]
  refine tendsto_tsum_of_dominated_convergence (bound := B.indicator fun s ↦ ‖φ s‖)
    (summable_subtype_iff_indicator.1 hφ) (fun s ↦ tendsto_const_nhds.congr' ?_) ?_
  · filter_upwards [hS s] with u hu
    by_cases hs : s ∈ S₀ <;> simp [hs, hu]
  · filter_upwards [hB] with u hu s
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset hu (fun _ ↦ norm_nonneg _) s

end TauCeti

/-- **Dominated convergence for `ℝ≥0∞`-valued sums over a varying set.** If each index is eventually
in `S u` exactly when it is in `S₀`, and `S u` is eventually contained in a set on which `φ` has a
finite sum, then the sums of `φ` over `S u` tend to its sum over `S₀`. -/
theorem ENNReal.tendsto_tsum_subtype_of_ne_top {α ι : Type*} {l : Filter α} {S : α → Set ι}
    {S₀ B : Set ι} {φ : ι → ℝ≥0∞} (hφ : ∑' s : B, φ s ≠ ∞)
    (hS : ∀ s, ∀ᶠ u in l, s ∈ S u ↔ s ∈ S₀) (hB : ∀ᶠ u in l, S u ⊆ B) :
    Tendsto (fun u ↦ ∑' s : S u, φ s) l (𝓝 (∑' s : S₀, φ s)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hS₀ : S₀ ⊆ B := fun s hs ↦ by
    obtain ⟨u, hu, huB⟩ := ((hS s).and hB).exists
    exact huB (hu.2 hs)
  have key {A : Set ι} (hA : A ⊆ B) :
      ENNReal.ofReal (∑' s : A, (φ s).toReal) = ∑' s : A, φ s := by
    have hA' : ∑' s : A, φ s ≠ ∞ := ne_top_of_le_ne_top hφ (tsum_mono_subtype φ hA)
    rw [← ENNReal.tsum_toReal_eq (_root_.ne_top_of_tsum_ne_top hA'), ENNReal.ofReal_toReal hA']
  rw [← key hS₀]
  refine Tendsto.congr' (hB.mono fun u hu ↦ key hu) (ENNReal.tendsto_ofReal ?_)
  exact TauCeti.tendsto_tsum_subtype_of_summable_norm (φ := fun s ↦ (φ s).toReal)
    (by simpa using ENNReal.summable_toReal hφ) hS hB

section OneSided

variable {ι : Type*} [LinearOrder ι] [TopologicalSpace ι] {t T : ι}

private theorem eventually_nhdsGT_mem_Iic_iff [ClosedIciTopology ι] (t s : ι) :
    ∀ᶠ u in 𝓝[>] t, s ∈ Iic u ↔ s ∈ Iic t := by
  rcases le_or_gt s t with hst | hts
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp [hst, hst.trans (le_of_lt hu)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with u hu
    simp [not_le.2 hts, not_le.2 hu]

private theorem eventually_nhdsLT_mem_Iic_iff [ClosedIicTopology ι] (t s : ι) :
    ∀ᶠ u in 𝓝[<] t, s ∈ Iic u ↔ s ∈ Iio t := by
  rcases lt_or_ge s t with hst | hts
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with u hu
    simp [hst, le_of_lt hu]
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp [not_lt.2 hts, not_le.2 (lt_of_lt_of_le hu hts)]

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {φ : ι → E}

/-- A cumulative sum is right-continuous at `t` if the family is absolutely summable up to some
time after `t`. -/
theorem tendsto_tsum_Iic_nhdsGT [ClosedIciTopology ι] (htT : t < T)
    (hφ : Summable fun s : Iic T ↦ ‖φ s‖) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[>] t) (𝓝 (∑' s : Iic t, φ s)) := by
  refine tendsto_tsum_subtype_of_summable_norm hφ (eventually_nhdsGT_mem_Iic_iff t) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
  exact Iic_subset_Iic.2 (le_of_lt hu)

/-- The limit from the left at `t` of a cumulative sum is the sum over the indices strictly before
`t`. -/
theorem tendsto_tsum_Iic_nhdsLT [ClosedIicTopology ι] (hφ : Summable fun s : Iio t ↦ ‖φ s‖) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[<] t) (𝓝 (∑' s : Iio t, φ s)) := by
  refine tendsto_tsum_subtype_of_summable_norm hφ (eventually_nhdsLT_mem_Iic_iff t) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact Iic_subset_Iio.2 hu

/-- The cumulative sum of a family which is absolutely summable on every `Iic T` is càdlàg. -/
theorem isCadlag_tsum_Iic [OrderClosedTopology ι] (hφ : ∀ T : ι, Summable fun s : Iic T ↦ ‖φ s‖) :
    IsCadlag fun t : ι ↦ ∑' s : Iic t, φ s where
  isRightContinuous t := by
    by_cases ht : ∃ T, t < T
    · obtain ⟨T, hT⟩ := ht
      exact tendsto_tsum_Iic_nhdsGT hT (hφ T)
    · have : Ioi t = ∅ := by simpa [Set.eq_empty_iff_forall_notMem] using ht
      simp [this, ContinuousWithinAt]
  tendsto_nhdsLT t := ⟨_, tendsto_tsum_Iic_nhdsLT <|
    summable_subtype_mono (φ := fun s ↦ ‖φ s‖) (hφ t) Iio_subset_Iic_self⟩

/-- The jump at `t` of a cumulative sum is the term `φ t`, if `t` is a limit from the left. -/
theorem tsum_Iic_sub_leftLim [OrderTopology ι] [(𝓝[<] t).NeBot]
    (hφ : Summable fun s : Iio t ↦ ‖φ s‖) :
    ∑' s : Iic t, φ s - Function.leftLim (fun u ↦ ∑' s : Iic u, φ s) t = φ t := by
  rw [leftLim_eq_of_tendsto (tendsto_tsum_Iic_nhdsLT hφ), ← hφ.of_norm.tsum_Iio_add,
    add_sub_cancel_left]

end TauCeti

namespace ENNReal

variable {φ : ι → ℝ≥0∞}

/-- An `ℝ≥0∞`-valued cumulative sum is right-continuous at `t` if it is finite at some time after
`t`. -/
theorem tendsto_tsum_Iic_nhdsGT [ClosedIciTopology ι] (htT : t < T) (hφ : ∑' s : Iic T, φ s ≠ ∞) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[>] t) (𝓝 (∑' s : Iic t, φ s)) := by
  refine tendsto_tsum_subtype_of_ne_top hφ (eventually_nhdsGT_mem_Iic_iff t) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htT)] with u hu
  exact Iic_subset_Iic.2 (le_of_lt hu)

/-- The limit from the left at `t` of an `ℝ≥0∞`-valued cumulative sum is the sum over the indices
strictly before `t`, even if it is infinite. -/
theorem tendsto_tsum_Iic_nhdsLT [OrderTopology ι] (φ : ι → ℝ≥0∞) (t : ι) :
    Tendsto (fun u ↦ ∑' s : Iic u, φ s) (𝓝[<] t) (𝓝 (∑' s : Iio t, φ s)) := by
  have hmono : Monotone fun u ↦ ∑' s : Iic u, φ s :=
    fun u v huv ↦ tsum_mono_subtype φ (Iic_subset_Iic.2 huv)
  rw [(IsLowerSet.Iio t).tsum_eq_iSup_tsum_Iic, ← sSup_image]
  exact hmono.tendsto_nhdsLT t

omit [TopologicalSpace ι] in
/-- The real cumulative sum of an `ℝ≥0∞`-valued family with finite sums on every `Iic T` is
monotone. -/
theorem monotone_toReal_tsum_Iic (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) :
    Monotone fun t : ι ↦ (∑' s : Iic t, φ s).toReal :=
  fun _ v huv ↦ ENNReal.toReal_mono (hφ v) (tsum_mono_subtype φ (Iic_subset_Iic.2 huv))

/-- The real cumulative sum of an `ℝ≥0∞`-valued family with finite sums on every `Iic T` is
right-continuous. -/
theorem isRightContinuous_toReal_tsum_Iic [OrderClosedTopology ι]
    (hφ : ∀ T : ι, ∑' s : Iic T, φ s ≠ ∞) :
    IsRightContinuous fun t : ι ↦ (∑' s : Iic t, φ s).toReal := by
  simp_rw [ENNReal.tsum_toReal_eq (_root_.ne_top_of_tsum_ne_top (hφ _))]
  exact (TauCeti.isCadlag_tsum_Iic (φ := fun s ↦ (φ s).toReal)
    fun T ↦ by simpa using ENNReal.summable_toReal (hφ T)).isRightContinuous

end ENNReal

end OneSided

/-! ### Variation -/

namespace TauCeti

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E] [CompleteSpace E] {φ : ι → E}
  {a b : ι}

private theorem edist_tsum_Iic (hφ : Summable fun s : Iic b ↦ φ s) (hab : a ≤ b) :
    edist (∑' s : Iic a, φ s) (∑' s : Iic b, φ s) = ‖∑' s : Ioc a b, φ s‖ₑ := by
  rw [edist_comm, eDist_eq_eNorm_sub, hφ.tsum_Iic_sub_tsum_Iic hab]

private theorem eVariationOn_tsum_Iic_le (hφ : Summable fun s : Iic b ↦ φ s) :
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
      rw [edist_comm, edist_tsum_Iic (summable_subtype_mono hφ
        (Iic_subset_Iic.2 (hmem (m + 1)).2)) (hu m.le_succ)]
      exact eNorm_tsum_le_tsum_eNorm
  exact (key n).trans (tsum_mono_subtype (fun s ↦ ‖φ s‖ₑ)
    (Ioc_subset_Ioc (hmem 0).1 (hmem n).2))

/-- The finite sums of the norms over `(a, b]` are at most the variation on `[a, b]`. The proof adds
the points of the finite set one by one in increasing order, and bounds the contribution of the last
one by the limit of the increments from the left. -/
private theorem sum_enorm_le_eVariationOn_tsum_Iic (F : Finset ι) :
    ∀ b, (Summable fun s : Iic b ↦ ‖φ s‖) → (∀ s ∈ F, s ∈ Ioc a b) →
      ∑ s ∈ F, ‖φ s‖ₑ ≤ eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a b) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert m F hF ih =>
    intro b hφ hmem
    let _ : TopologicalSpace ι := Preorder.topology ι
    have _ : OrderTopology ι := ⟨rfl⟩
    have ham : a < m := (hmem m (F.mem_insert_self m)).1
    have hmb : m ≤ b := (hmem m (F.mem_insert_self m)).2
    have hφm : Summable fun s : Iic m ↦ ‖φ s‖ :=
      summable_subtype_mono (φ := fun s ↦ ‖φ s‖) hφ (Iic_subset_Iic.2 hmb)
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
      · exact ih u (summable_subtype_mono (φ := fun s ↦ ‖φ s‖) hφm (Iic_subset_Iic.2 hum.le))
          fun s hs ↦ ⟨(hmem s (Finset.mem_insert_of_mem hs)).1, hFu s hs⟩
      · exact eVariationOn.edist_le (fun t ↦ ∑' s : Iic t, φ s) (left_mem_Icc.2 hum.le)
          (right_mem_Icc.2 hum.le)
    rcases (𝓝[<] m).eq_or_neBot with hbot | _
    · obtain ⟨c, hcm⟩ : ∃ c, c ⋖ m :=
        (nhdsLT_eq_bot_iff.1 hbot).resolve_left fun h ↦ (h a).not_gt ham
      have h := step (hcm.le_of_lt ham) hcm.lt fun s hs ↦ hcm.le_of_lt (hF s hs)
      rwa [edist_tsum_Iic hφm.of_norm hcm.le, hcm.Ioc_eq, tsum_singleton m φ] at h
    · have hφm' : Summable fun s : Iio m ↦ ‖φ s‖ :=
        summable_subtype_mono (φ := fun s ↦ ‖φ s‖) hφm Iio_subset_Iic_self
      have hlim := (tendsto_tsum_Iic_nhdsLT hφm').edist
        (tendsto_const_nhds (x := ∑' s : Iic m, φ s))
      have hjump : edist (∑' s : Iio m, φ s) (∑' s : Iic m, φ s) = ‖φ m‖ₑ := by
        rw [← hφm'.of_norm.tsum_Iio_add, edist_comm, eDist_eq_eNorm_sub, add_sub_cancel_left]
      rw [hjump] at hlim
      refine le_of_tendsto (hlim.const_add _) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ham),
        F.eventually_all.2 fun s hs ↦ mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hF s hs))]
        with u hum hau hFu
      exact step (le_of_lt hau) hum fun s hs ↦ le_of_lt (hFu s hs)

/-- The variation on `[a, b]` of the cumulative sum of a family which is absolutely summable on
`Iic b` is the sum of the norms over `(a, b]`. -/
theorem eVariationOn_tsum_Iic (hφ : Summable fun s : Iic b ↦ ‖φ s‖) (a : ι) :
    eVariationOn (fun t ↦ ∑' s : Iic t, φ s) (Icc a b) = ∑' s : Ioc a b, ‖φ s‖ₑ := by
  refine le_antisymm (eVariationOn_tsum_Iic_le hφ.of_norm) ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have h := sum_enorm_le_eVariationOn_tsum_Iic (a := a) (F.map (.subtype _)) b hφ fun s hs ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.1 hs
    exact r.property
  simpa using h

/-- The cumulative sum of a family which is absolutely summable on `Iic T` for every `T` in `S` has
locally bounded variation on `S`. -/
theorem locallyBoundedVariationOn_tsum_Iic {S : Set ι}
    (hφ : ∀ T ∈ S, Summable fun s : Iic T ↦ ‖φ s‖) :
    LocallyBoundedVariationOn (fun t ↦ ∑' s : Iic t, φ s) S := by
  intro a b _ hb
  refine ne_top_of_le_ne_top ?_ (eVariationOn.mono _ inter_subset_right)
  rw [eVariationOn_tsum_Iic (hφ b hb)]
  have h : Summable fun s : Ioc a b ↦ ‖φ s‖ :=
    summable_subtype_mono (φ := fun s ↦ ‖φ s‖) (hφ b hb) Ioc_subset_Iic_self
  simpa only [ofReal_norm] using h.tsum_ofReal_ne_top

end TauCeti

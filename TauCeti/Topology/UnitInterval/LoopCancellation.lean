/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.UnitInterval
import TauCeti.MeasureTheory.Constructions.UnitInterval.IntervalComplement
import TauCeti.Order.Interval.Set.Disjoint
import TauCeti.Topology.Order.Interval.Gap
import TauCeti.Topology.Order.LoopCancellation

/-!
# Loop cancellation for paths that repeat periodically

Let `f` be a map from the unit interval whose loops are the pairs of parameters that differ by an
integer multiple of a period `p > 0`. The model is a path that turns around a circle at constant
speed, where `p` is the time of one turn. This file determines the maximal loop cancellations of
`f`, that is, the closed sets `A` containing `0` and `1` such that `f` takes equal values at two
distinct points of `A` exactly when no point of `A` lies strictly between them. By
`TauCeti.exists_isClosed_forall_eq_iff` they exist for every path in a Hausdorff space.

The answer is that `A` is obtained by removing finitely many open intervals with disjoint closures,
each lasting a whole number of periods, and that together they remove as many whole periods as fit
in the unit interval, namely `⌊1 / p⌋₊`. How these periods are distributed is arbitrary, so `A` is
not unique, but `f '' A` is the same for all choices.

## Main declarations

* `TauCeti.isClosed_and_forall_eq_iff_iff_exists_finset`: the maximal loop cancellations of `f`.
* `TauCeti.isClosed_and_forall_eq_iff_iff_exists_Ioo`: if exactly one period fits in the unit
  interval, they are the complements of the open intervals of length `p`.
* `TauCeti.isClosed_and_forall_eq_iff_iff_exists_Ioo_or_exists_Ioo_union_Ioo`: if exactly two
  periods fit, either one interval of length `2 * p` or two of length `p` are removed.
* `TauCeti.image_eq_image_setOf_le_of_forall_eq_iff`: whichever maximal loop cancellation is chosen,
  the values of `f` that are left are those on the initial interval of length `1 - ⌊1 / p⌋₊ * p`.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242, for maximal loop
  cancellations of a general path.
-/

public section

open MeasureTheory Set unitInterval

namespace TauCeti

variable {X : Type*} {f : unitInterval → X} {p : ℝ} {A : Set unitInterval}

/-- A finite sum of multiples of `p` is a multiple of `p`. -/
private theorem exists_nat_sum_eq_mul {ι : Type*} {S : Finset ι} {g : ι → ℝ}
    (h : ∀ i ∈ S, ∃ n : ℕ, g i = n * p) : ∃ n : ℕ, ∑ i ∈ S, g i = n * p :=
  Finset.sum_induction g (fun x ↦ ∃ n : ℕ, x = n * p)
    (fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by rw [hm, hn]; push_cast; ring⟩) ⟨0, by simp⟩ h

/-- A maximal loop cancellation has finitely many gaps, and each lasts a whole number of periods. -/
private theorem exists_finset_of_forall_eq_iff (hp : 0 < p)
    (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p)
    (hA : IsClosed A) (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) :
    ∃ S : Finset (unitInterval × unitInterval),
      (∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p) ∧
      (S : Set (unitInterval × unitInterval)).PairwiseDisjoint (fun q ↦ Icc q.1 q.2) ∧
      A = (⋃ q ∈ S, Ioo q.1 q.2)ᶜ := by
  set G := {q : unitInterval × unitInterval |
    q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2 ∧ Ioo q.1 q.2 ∩ A = ∅}
  have hd : G.PairwiseDisjoint fun q ↦ Icc q.1 q.2 := pairwiseDisjoint_Icc_of_forall_eq_iff hloop
  have hlen (q) (hq : q ∈ G) : ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p := by
    obtain ⟨n, hn⟩ := (hf _ _).1 ((hloop _ hq.1 _ hq.2.1 hq.2.2.1).2 hq.2.2.2)
    have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ sub_pos.2 hq.2.2.1) hp.le
    lift n to ℕ using by exact_mod_cast hn0.le
    exact ⟨n, by exact_mod_cast hn0, by exact_mod_cast hn⟩
  -- The gaps are disjoint and at least `p` long, so there are finitely many.
  have hfin : G.Finite := by
    have := Measure.finite_const_le_meas_of_disjoint_iUnion (volume : Measure unitInterval)
      (ENNReal.ofReal_pos.2 hp) (As := fun q : G ↦ Icc q.val.1 q.val.2) (fun _ ↦ measurableSet_Icc)
      (fun q r hqr ↦ hd q.property r.property (Subtype.coe_injective.ne hqr)) (measure_ne_top _ _)
    refine finite_coe_iff.1 (finite_univ_iff.1 (this.subset fun q _ ↦ ?_))
    obtain ⟨n, hn, hq⟩ := hlen q q.property
    rw [mem_ofPred_eq, volume_Icc, hq]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hp.le (by exact_mod_cast hn))
  refine ⟨hfin.toFinset, by simpa using hlen, by simpa using hd, ?_⟩
  ext x
  simp only [Finite.mem_toFinset, mem_compl_iff, mem_iUnion₂, not_exists]
  refine ⟨fun hx q hq hxq ↦ hq.2.2.2.subset ⟨hxq, hx⟩, fun hx ↦ by_contra fun hxA ↦ ?_⟩
  obtain ⟨l, hl, r, hr, -, -, hxlr, hz⟩ := hA.exists_gap_of_mem_Icc h0 h1 ⟨nonneg', le_one'⟩
  have hlx : l < x := hxlr.1.lt_of_ne fun h ↦ hxA (h ▸ hl)
  have hxr : x < r := hxlr.2.lt_of_ne fun h ↦ hxA (h ▸ hr)
  exact hx (l, r) ⟨hl, hr, hlx.trans hxr, eq_empty_iff_forall_notMem.2 fun z hz' ↦
    (hz z hz'.2).elim hz'.1.1.not_ge hz'.1.2.not_ge⟩ ⟨hlx, hxr⟩

/-- An interval lasting a positive number of periods is nondegenerate. -/
private theorem fst_lt_snd_of_eq_mul {q : unitInterval × unitInterval} (hp : 0 < p)
    (hq : ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p) : q.1 < q.2 := by
  obtain ⟨n, hn0, hn⟩ := hq
  have : (0 : ℝ) < q.2 - q.1 := hn ▸ by positivity
  exact Subtype.coe_lt_coe.1 (sub_pos.1 this)

/-- Between two points of the complement of a finite family of disjoint intervals whose lengths are
multiples of `p`, the length of the complement is the distance of the points up to a multiple
of `p`. -/
private theorem exists_nat_sub_eq_volume_real_add {S : Finset (unitInterval × unitInterval)}
    (hp : 0 < p) (hlen : ∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p)
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Icc q.1 q.2)
    {s t : unitInterval} (hst : s ≤ t) (hs : s ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ)
    (ht : t ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) :
    ∃ n : ℕ, (t : ℝ) - s = volume.real (Ioo s t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) + n * p := by
  obtain ⟨n, hn⟩ := exists_nat_sum_eq_mul (S := S.filter fun q ↦ s ≤ q.1 ∧ q.2 ≤ t)
    fun q hq ↦ (hlen q (Finset.mem_filter.1 hq).1).imp fun _ ↦ And.right
  refine ⟨n, ?_⟩
  rw [← Set.sdiff_eq, volume_real_Ioo_sdiff_biUnion_Ioo
    (fun q hq ↦ (fst_lt_snd_of_eq_mul hp (hlen q hq)).le)
    (hd.mono fun _ ↦ Ioo_subset_Icc_self) hst hs ht, hn, sub_add_cancel]

/-- The gaps of a maximal loop cancellation remove as many whole periods as possible. -/
private theorem sum_eq_floor_mul_of_forall_eq_iff {S : Finset (unitInterval × unitInterval)}
    (hp : 0 < p) (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p)
    (hlen : ∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p)
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Icc q.1 q.2)
    (hA : IsClosed (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) (h0 : 0 ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ)
    (h1 : 1 ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ)
    (hloop : ∀ s ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ, ∀ t ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ, s < t →
      (f s = f t ↔ Ioo s t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ = ∅)) :
    ∑ q ∈ S, ((q.2 : ℝ) - q.1) = ⌊1 / p⌋₊ * p := by
  have hvol := volume_real_compl_biUnion_Ioo (fun q hq ↦ (fst_lt_snd_of_eq_mul hp (hlen q hq)).le)
    (hd.mono fun _ ↦ Ioo_subset_Icc_self)
  obtain ⟨K, hK⟩ := exists_nat_sum_eq_mul fun q hq ↦ (hlen q hq).imp fun _ ↦ And.right
  rw [hK] at hvol ⊢
  -- If a whole period were left, some point `t` would have exactly one period left before it.
  -- Then `f 0 = f t`, so nothing is left between `0` and `t`.
  have hlast : volume.real (⋃ q ∈ S, Ioo q.1 q.2)ᶜ < p := by
    by_contra! hpA
    obtain ⟨t, htA, ht⟩ := exists_mem_volume_real_Ioo_inter_eq hA h1 hp.le hpA
    obtain ⟨n, hn⟩ := exists_nat_sub_eq_volume_real_add hp hlen hd nonneg' h0 htA
    rw [ht] at hn
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne nonneg' fun h ↦ hp.ne ?_
      simpa [← h] using ht
    rw [(hloop 0 h0 t htA ht0).1 ((hf 0 t).2 ⟨n + 1, by rw [hn]; push_cast; ring⟩)] at ht
    exact hp.ne (by simpa using ht)
  congr 1
  refine mod_cast ((Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩).symm
  · rw [le_div_iff₀ hp]
    linarith [measureReal_nonneg (μ := volume) (s := (⋃ q ∈ S, Ioo q.1 q.2)ᶜ)]
  · rw [div_lt_iff₀ hp]
    linarith

/-- Removing as many whole periods as possible gives a maximal loop cancellation. -/
private theorem eq_iff_of_sum_eq_floor_mul {S : Finset (unitInterval × unitInterval)}
    (hp : 0 < p) (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p)
    (hlen : ∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p)
    (hd : (S : Set (unitInterval × unitInterval)).PairwiseDisjoint fun q ↦ Icc q.1 q.2)
    (hsum : ∑ q ∈ S, ((q.2 : ℝ) - q.1) = ⌊1 / p⌋₊ * p) {s t : unitInterval} (hst : s < t)
    (hs : s ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) (ht : t ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) :
    f s = f t ↔ Ioo s t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ = ∅ := by
  rw [← Set.sdiff_eq, sdiff_eq_empty]
  constructor
  · intro hfst
    obtain ⟨m, hm⟩ := (hf s t).1 hfst
    obtain ⟨n, hn⟩ := exists_nat_sub_eq_volume_real_add hp hlen hd hst.le hs ht
    have hle : volume.real (Ioo s t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) ≤
        volume.real (⋃ q ∈ S, Ioo q.1 q.2)ᶜ := measureReal_mono inter_subset_right
    rw [volume_real_compl_biUnion_Ioo (fun q hq ↦ (fst_lt_snd_of_eq_mul hp (hlen q hq)).le)
      (hd.mono fun _ ↦ Ioo_subset_Icc_self), hsum] at hle
    have hfl := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one (1 / p))
    -- What is left between `s` and `t` is a multiple of `p` and less than `p`.
    have hmn : volume.real (Ioo s t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ) = ((m - n : ℤ) : ℝ) * p := by
      push_cast
      linarith
    have h1 : (m - n : ℤ) < 1 := by
      have : ((m - n : ℤ) : ℝ) * p < 1 * p := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hp.le
    have h2 : (0 : ℤ) ≤ m - n := by
      have : 0 ≤ ((m - n : ℤ) : ℝ) * p := hmn ▸ measureReal_nonneg
      exact_mod_cast nonneg_of_mul_nonneg_left this hp
    rw [show (m - n : ℤ) = 0 by omega, Int.cast_zero, zero_mul, ← Set.sdiff_eq] at hmn
    exact (volume_real_Ioo_sdiff_biUnion_Ioo_eq_zero_iff hd).1 hmn
  · intro h
    obtain ⟨n, -, hn⟩ := hlen _ ((Ioo_subset_biUnion_Ioo_iff hd hst hs ht).1 h)
    exact (hf s t).2 ⟨n, mod_cast hn⟩

/-- **Maximal loop cancellations of a periodic path.** Suppose that `f s = f t` exactly when `s` and
`t` differ by an integer multiple of `p > 0`. Then the closed sets `A` containing `0` and `1` such
that `f` takes equal values at two distinct points of `A` exactly when no point of `A` lies strictly
between them are the complements of the finite families of open intervals with pairwise disjoint
closures, each of length a positive multiple of `p`, whose total length is the largest multiple of
`p` that is at most `1`. -/
theorem isClosed_and_forall_eq_iff_iff_exists_finset (hp : 0 < p)
    (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p) :
    (IsClosed A ∧ 0 ∈ A ∧ 1 ∈ A ∧ ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) ↔
      ∃ S : Finset (unitInterval × unitInterval),
        (∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p) ∧
        (S : Set (unitInterval × unitInterval)).PairwiseDisjoint (fun q ↦ Icc q.1 q.2) ∧
        ∑ q ∈ S, ((q.2 : ℝ) - q.1) = ⌊1 / p⌋₊ * p ∧ A = (⋃ q ∈ S, Ioo q.1 q.2)ᶜ := by
  constructor
  · rintro ⟨hA, h0, h1, hloop⟩
    obtain ⟨S, hlen, hd, rfl⟩ := exists_finset_of_forall_eq_iff hp hf hA h0 h1 hloop
    exact ⟨S, hlen, hd, sum_eq_floor_mul_of_forall_eq_iff hp hf hlen hd hA h0 h1 hloop, rfl⟩
  · rintro ⟨S, hlen, hd, hsum, rfl⟩
    exact ⟨(isOpen_biUnion fun _ _ ↦ isOpen_Ioo).isClosed_compl, by simp,
      by simp [not_lt_of_ge le_one'], fun s hs t ht hst ↦
        eq_iff_of_sum_eq_floor_mul hp hf hlen hd hsum hst hs ht⟩

/-- All maximal loop cancellations of a periodic path leave the same set of values, namely the
values of `f` on the initial interval that is as long as what is left. -/
theorem image_eq_image_setOf_le_of_forall_eq_iff (hp : 0 < p)
    (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p)
    (hA : IsClosed A) (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) :
    f '' A = f '' {t | (t : ℝ) ≤ 1 - ⌊1 / p⌋₊ * p} := by
  obtain ⟨S, hlen, hd, hsum, rfl⟩ :=
    (isClosed_and_forall_eq_iff_iff_exists_finset hp hf).1 ⟨hA, h0, h1, hloop⟩
  have hvol := volume_real_compl_biUnion_Ioo
    (fun q hq ↦ (fst_lt_snd_of_eq_mul hp (hlen q hq)).le)
    (hd.mono fun _ ↦ Ioo_subset_Icc_self)
  rw [hsum] at hvol
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_sub_eq_volume_real_add hp hlen hd nonneg' h0 ht
    refine ⟨⟨volume.real (Ioo 0 t ∩ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ), measureReal_nonneg,
      measureReal_le_one⟩,
      (measureReal_mono inter_subset_right).trans_eq hvol, (hf _ t).2 ⟨n, ?_⟩⟩
    rw [Icc.coe_zero, sub_zero] at hn
    push_cast
    linarith
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨t, ht, htu⟩ := exists_mem_volume_real_Ioo_inter_eq hA h1 u.property.1 (hvol ▸ hu)
    obtain ⟨n, hn⟩ := exists_nat_sub_eq_volume_real_add hp hlen hd nonneg' h0 ht
    refine ⟨t, ht, ((hf u t).2 ⟨n, ?_⟩).symm⟩
    rw [htu, Icc.coe_zero, sub_zero] at hn
    push_cast
    linarith

/-- If the gaps last `m` periods together, there are between `1` and `m` of them. -/
private theorem card_pos_and_card_le {S : Finset (unitInterval × unitInterval)} {m : ℕ}
    (hp : 0 < p) (hm : 0 < m) (hlen : ∀ q ∈ S, ∃ n : ℕ, 0 < n ∧ (q.2 : ℝ) - q.1 = n * p)
    (hsum : ∑ q ∈ S, ((q.2 : ℝ) - q.1) = m * p) : 0 < S.card ∧ S.card ≤ m := by
  constructor
  · refine Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 fun h ↦ ?_)
    rw [h, Finset.sum_empty] at hsum
    exact (by positivity : (0 : ℝ) < m * p).ne hsum
  · have := Finset.card_nsmul_le_sum S (fun q ↦ (q.2 : ℝ) - q.1) p fun q hq ↦ by
      obtain ⟨n, hn0, hn⟩ := hlen q hq
      exact hn ▸ le_mul_of_one_le_left hp.le (by exact_mod_cast hn0)
    rw [hsum, nsmul_eq_mul] at this
    exact_mod_cast le_of_mul_le_mul_right this hp

/-- If exactly one period of `f` fits in the unit interval, the maximal loop cancellations of `f`
are the complements of the open intervals that last one period. -/
theorem isClosed_and_forall_eq_iff_iff_exists_Ioo (hp1 : p ≤ 1) (hp2 : 1 < 2 * p)
    (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p) :
    (IsClosed A ∧ 0 ∈ A ∧ 1 ∈ A ∧ ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) ↔
      ∃ u v : unitInterval, (v : ℝ) - u = p ∧ A = (Ioo u v)ᶜ := by
  have hp : 0 < p := by linarith
  have hfloor : ⌊1 / p⌋₊ = 1 := (Nat.floor_eq_iff (by positivity)).2
    ⟨by rw [le_div_iff₀ hp]; simpa, by rw [div_lt_iff₀ hp]; norm_num; exact hp2⟩
  rw [isClosed_and_forall_eq_iff_iff_exists_finset hp hf, hfloor]
  constructor
  · rintro ⟨S, hlen, -, hsum, rfl⟩
    obtain ⟨hc0, hc1⟩ := card_pos_and_card_le hp one_pos hlen hsum
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (by omega : S.card = 1)
    exact ⟨q.1, q.2, by simpa using hsum, by simp⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨{(u, v)}, by simpa using ⟨1, one_pos, by simpa using huv⟩, by simp, by simpa using huv,
      by simp⟩

/-- If exactly two periods of `f` fit in the unit interval, the maximal loop cancellations of `f`
remove either one open interval that lasts two periods or two separate ones that last one period
each. -/
theorem isClosed_and_forall_eq_iff_iff_exists_Ioo_or_exists_Ioo_union_Ioo (hp2 : 2 * p ≤ 1)
    (hp3 : 1 < 3 * p) (hf : ∀ s t : unitInterval, f s = f t ↔ ∃ n : ℤ, (t : ℝ) - s = n * p) :
    (IsClosed A ∧ 0 ∈ A ∧ 1 ∈ A ∧ ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) ↔
      (∃ u v : unitInterval, (v : ℝ) - u = 2 * p ∧ A = (Ioo u v)ᶜ) ∨
      ∃ u v u' v' : unitInterval, v < u' ∧ (v : ℝ) - u = p ∧ (v' : ℝ) - u' = p ∧
        A = (Ioo u v ∪ Ioo u' v')ᶜ := by
  have hp : 0 < p := by linarith
  have hfloor : ⌊1 / p⌋₊ = 2 := (Nat.floor_eq_iff (by positivity)).2
    ⟨by rw [le_div_iff₀ hp]; simpa, by rw [div_lt_iff₀ hp]; norm_num; exact hp3⟩
  rw [isClosed_and_forall_eq_iff_iff_exists_finset hp hf, hfloor]
  constructor
  · rintro ⟨S, hlen, hd, hsum, rfl⟩
    obtain ⟨hc0, hc2⟩ := card_pos_and_card_le hp two_pos hlen hsum
    obtain hc | hc : S.card = 1 ∨ S.card = 2 := by omega
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 hc
      exact .inl ⟨q.1, q.2, by simpa using hsum, by simp⟩
    obtain ⟨q, r, hqr, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨m, hm0, hm⟩ := hlen q (by simp)
    obtain ⟨n, hn0, hn⟩ := hlen r (by simp)
    rw [Finset.sum_pair hqr, hm, hn, ← add_mul] at hsum
    have hmn : m + n = 2 := by exact_mod_cast mul_right_cancel₀ hp.ne' hsum
    obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 := by omega
    rw [Nat.cast_one, one_mul] at hm hn
    -- The two gaps are disjoint, so one of them comes first.
    have hdis : Disjoint (Icc q.1 q.2) (Icc r.1 r.2) := hd (by simp) (by simp) hqr
    have hq := fst_lt_snd_of_eq_mul hp ⟨1, one_pos, by simpa using hm⟩
    have hr := fst_lt_snd_of_eq_mul hp ⟨1, one_pos, by simpa using hn⟩
    rcases lt_or_ge q.2 r.1 with h | h
    · exact .inr ⟨q.1, q.2, r.1, r.2, h, hm, hn, by simp⟩
    · refine .inr ⟨r.1, r.2, q.1, q.2, lt_of_not_ge fun h' ↦ ?_, hn, hm, by simp [union_comm]⟩
      exact disjoint_left.1 hdis ⟨le_max_left _ _, max_le hq.le h⟩
        ⟨le_max_right _ _, max_le h' hr.le⟩
  · rintro (⟨u, v, huv, rfl⟩ | ⟨u, v, u', v', hvu, huv, huv', rfl⟩)
    · exact ⟨{(u, v)}, by simpa using ⟨2, two_pos, by simpa using huv⟩, by simp,
        by simpa using huv, by simp⟩
    · have hdis : Disjoint (Icc u v) (Icc u' v') :=
        disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_lt hvu).not_ge hx'.1
      have hne : (u, v) ≠ (u', v') := fun h ↦ by
        obtain ⟨rfl, -⟩ := Prod.mk.inj h
        exact hvu.not_gt (fst_lt_snd_of_eq_mul (q := (u, v)) hp ⟨1, one_pos, by simpa using huv⟩)
      refine ⟨{(u, v), (u', v')}, ?_, ?_, ?_, by simp⟩
      · simpa using ⟨⟨1, one_pos, by simpa using huv⟩, ⟨1, one_pos, by simpa using huv'⟩⟩
      · simpa [pairwiseDisjoint_insert] using fun _ ↦ hdis
      · rw [Finset.sum_pair hne, huv, huv']
        push_cast
        ring

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Statistics.Samples.EmpiricalCdf
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Kuiper's goodness-of-fit statistic

For a measure `P` on `ℝ` with distribution function `F` and a finite sample `x` with empirical
distribution function `F̂`, **Kuiper's statistic** `MeasureTheory.Measure.kuiperStatistic` is
`sup_t (F̂(t) - F(t)) + sup_t (F(t) - F̂(t))`, defined over `ℚ` and equal to the supremum over `ℝ`,
equivalently to the oscillation `sup_t (F̂(t) - F(t)) - inf_t (F̂(t) - F(t))` (Kuiper 1960).

Because adding a constant to `F̂ - F` leaves its oscillation unchanged, Kuiper's statistic is
invariant under changing the cut point on `AddCircle p` and under circular rotations (atoms
allowed). For a nonempty sorted sample `x : Fin n → ℝ`, the upper deviation is achieved at a
sample point and the lower deviation as a left limit at a sample point, yielding Kuiper's
order-statistic formula `max_i ((i + 1) / n - F(x i)) + max_i (F(x i) - i / n)` whenever `F` is
continuous at every `x i` (handling ties). For continuous `F`, applying `F` to the sample
preserves the statistic against the uniform law on `[0, 1]`, so Kuiper's statistic is
distribution-free under i.i.d. sampling.

## Main definitions

* `MeasureTheory.Measure.kuiperStatistic`: Kuiper's statistic
  `sup_{t : ℚ} (F̂(t) - F(t)) + sup_{t : ℚ} (F(t) - F̂(t))`.

## Main results

* `MeasureTheory.Measure.kuiperStatistic_eq_iSup_real`,
  `MeasureTheory.Measure.kuiperStatistic_eq_iSup_sub_iInf`: real-supremum and oscillation forms.
* `MeasureTheory.Measure.kuiperStatistic_nonneg`, `MeasureTheory.Measure.kuiperStatistic_le_one`,
  `MeasureTheory.Measure.kuiperStatistic_of_isEmpty`,
  `MeasureTheory.Measure.kuiperStatistic_comp_equiv`,
  `MeasureTheory.Measure.measurable_kuiperStatistic`: bounds, empty-sample value `1`, reindexing
  invariance, and measurability for every measure `P`.
* `MeasureTheory.Measure.kuiperStatistic_eq_iSup_leftLim`,
  `MeasureTheory.Measure.kuiperStatistic_eq_iSup`,
  `MeasureTheory.Measure.kuiperStatistic_eq_iSup_orderStatistic`: order-statistic formulas for
  arbitrary measures (via left limits) and when `cdf P` is continuous at the sample points.
* `MeasureTheory.Measure.kuiperStatistic_eq_kuiperStatistic_cdf_comp`,
  `MeasureTheory.Measure.map_kuiperStatistic_pi`: probability integral transform invariance and
  distribution-freeness under i.i.d. sampling.
* `MeasureTheory.Measure.kuiperStatistic_map_orderIso`,
  `MeasureTheory.Measure.kuiperStatistic_map_add_const`,
  `MeasureTheory.Measure.kuiperStatistic_map_equivIco_eq`,
  `MeasureTheory.Measure.kuiperStatistic_map_equivIco_add`,
  `MeasureTheory.Measure.kuiperStatistic_map_equivIco_add_of_isAddRightInvariant`,
  `MeasureTheory.Measure.kuiperStatistic_volume_restrict_Icc_fract_add`: order-isomorphism,
  translation, circle origin, circle rotation, and `[0, 1]` cyclic-shift invariance.

## References

* N. H. Kuiper, *Tests concerning random points on a circle*, Indag. Math. 22 (1960), 38–47.
* E. García-Portugués and T. Verdebout, *An overview of uniformity tests on the hypersphere*,
  Section 2.1, arXiv:1804.00286.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

namespace MeasureTheory.Measure

open TauCeti

/-! ### Definition and basic properties -/

/-- **Kuiper's statistic** `sup_t (F̂(t) - F(t)) + sup_t (F(t) - F̂(t))` of a finite sample `x`
against a measure `P` on `ℝ`, defined with suprema over `ℚ`. By right-continuity of `F̂` and `F`,
this equals the sum of suprema over all real `t` (`kuiperStatistic_eq_iSup_real`). -/
noncomputable def kuiperStatistic (P : Measure ℝ) (x : κ → ℝ) : ℝ :=
  (⨆ t : ℚ, (empiricalCdf x t - cdf P t)) + ⨆ t : ℚ, (cdf P t - empiricalCdf x t)

/-- The defining formula of Kuiper's statistic. -/
theorem kuiperStatistic_def (P : Measure ℝ) (x : κ → ℝ) :
    kuiperStatistic P x =
      (⨆ t : ℚ, (empiricalCdf x t - cdf P t)) + ⨆ t : ℚ, (cdf P t - empiricalCdf x t) := (rfl)

private theorem bddAbove_range_empiricalCdf_sub_cdf (P : Measure ℝ) (x : κ → ℝ) :
    BddAbove (range fun t : ℝ ↦ empiricalCdf x t - cdf P t) :=
  ⟨1, forall_mem_range.2 fun t ↦ by linarith [empiricalCdf_le_one x t, cdf_nonneg P t]⟩

private theorem bddAbove_range_cdf_sub_empiricalCdf (P : Measure ℝ) (x : κ → ℝ) :
    BddAbove (range fun t : ℝ ↦ cdf P t - empiricalCdf x t) :=
  ⟨1, forall_mem_range.2 fun t ↦ by linarith [cdf_le_one P t, empiricalCdf_nonneg x t]⟩

private theorem bddBelow_range_empiricalCdf_sub_cdf (P : Measure ℝ) (x : κ → ℝ) :
    BddBelow (range fun t : ℝ ↦ empiricalCdf x t - cdf P t) :=
  ⟨-1, forall_mem_range.2 fun t ↦ by linarith [empiricalCdf_nonneg x t, cdf_le_one P t]⟩

/-- For a bounded-above right-continuous real function, the supremum over `ℚ` equals the supremum
over `ℝ`. -/
private theorem iSup_rat_eq_iSup_real_of_rightContinuous {f : ℝ → ℝ}
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t) (hb : BddAbove (range f)) :
    (⨆ t : ℚ, f t) = ⨆ t : ℝ, f t := by
  have hbQ : BddAbove (range fun t : ℚ ↦ f t) :=
    hb.mono (by rintro _ ⟨q, rfl⟩; exact mem_range_self (q : ℝ))
  refine le_antisymm (ciSup_le fun q ↦ le_ciSup hb (q : ℝ)) (ciSup_le fun t ↦ ?_)
  refine le_of_tendsto_of_frequently ((hrc t).mono Ioi_subset_Ici_self)
    (frequently_iff.2 fun {U} hU ↦ ?_)
  obtain ⟨b, hb', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hb'
  exact ⟨q, hsub ⟨hq₁, hq₂⟩, le_ciSup hbQ q⟩

/-- Kuiper's statistic equals the sum of the one-sided suprema over all real points. -/
theorem kuiperStatistic_eq_iSup_real (P : Measure ℝ) (x : κ → ℝ) :
    kuiperStatistic P x =
      (⨆ t : ℝ, (empiricalCdf x t - cdf P t)) + ⨆ t : ℝ, (cdf P t - empiricalCdf x t) := by
  rw [kuiperStatistic_def,
    iSup_rat_eq_iSup_real_of_rightContinuous (f := fun t ↦ empiricalCdf x t - cdf P t)
      (fun t ↦ (continuousWithinAt_Ici_empiricalCdf x t).sub ((cdf P).right_continuous t))
      (bddAbove_range_empiricalCdf_sub_cdf P x),
    iSup_rat_eq_iSup_real_of_rightContinuous (f := fun t ↦ cdf P t - empiricalCdf x t)
      (fun t ↦ ((cdf P).right_continuous t).sub (continuousWithinAt_Ici_empiricalCdf x t))
      (bddAbove_range_cdf_sub_empiricalCdf P x)]

/-- Kuiper's statistic equals the oscillation `sup_t (F̂(t) - F(t)) - inf_t (F̂(t) - F(t))`. -/
theorem kuiperStatistic_eq_iSup_sub_iInf (P : Measure ℝ) (x : κ → ℝ) :
    kuiperStatistic P x =
      (⨆ t : ℝ, (empiricalCdf x t - cdf P t)) - ⨅ t : ℝ, (empiricalCdf x t - cdf P t) := by
  rw [kuiperStatistic_eq_iSup_real, sub_eq_add_neg]
  congr 1
  refine le_antisymm (ciSup_le fun t ↦ ?_) (neg_le.mp (le_ciInf fun t ↦ ?_))
  · linarith [ciInf_le (bddBelow_range_empiricalCdf_sub_cdf P x) t]
  · linarith [le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P x) t]

private theorem iSup_empiricalCdf_sub_cdf_nonneg (P : Measure ℝ) (x : κ → ℝ) :
    0 ≤ ⨆ t : ℝ, (empiricalCdf x t - cdf P t) :=
  le_of_tendsto
    (by simpa only [sub_self] using (tendsto_empiricalCdf_atBot x).sub (tendsto_cdf_atBot P))
    (Eventually.of_forall fun t ↦ le_ciSup (bddAbove_range_empiricalCdf_sub_cdf P x) t)

private theorem iSup_cdf_sub_empiricalCdf_nonneg (P : Measure ℝ) (x : κ → ℝ) :
    0 ≤ ⨆ t : ℝ, (cdf P t - empiricalCdf x t) :=
  le_of_tendsto
    (by simpa only [sub_self] using (tendsto_cdf_atBot P).sub (tendsto_empiricalCdf_atBot x))
    (Eventually.of_forall fun t ↦ le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P x) t)

/-- Kuiper's statistic is nonnegative for every measure and every finite sample. -/
theorem kuiperStatistic_nonneg (P : Measure ℝ) (x : κ → ℝ) : 0 ≤ kuiperStatistic P x := by
  rw [kuiperStatistic_eq_iSup_real]
  exact add_nonneg (iSup_empiricalCdf_sub_cdf_nonneg P x) (iSup_cdf_sub_empiricalCdf_nonneg P x)

/-- Kuiper's statistic dominates the pointwise discrepancy `|F̂(t) - F(t)|` at every real `t`. -/
theorem abs_empiricalCdf_sub_cdf_le_kuiperStatistic (P : Measure ℝ) (x : κ → ℝ) (t : ℝ) :
    |empiricalCdf x t - cdf P t| ≤ kuiperStatistic P x := by
  rw [kuiperStatistic_eq_iSup_real, abs_le]
  exact ⟨by linarith [le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P x) t,
      iSup_empiricalCdf_sub_cdf_nonneg P x],
    by linarith [le_ciSup (bddAbove_range_empiricalCdf_sub_cdf P x) t,
      iSup_cdf_sub_empiricalCdf_nonneg P x]⟩

/-- Kuiper's statistic is at most `1` for every measure and every finite sample. -/
theorem kuiperStatistic_le_one (P : Measure ℝ) (x : κ → ℝ) : kuiperStatistic P x ≤ 1 := by
  rw [kuiperStatistic_eq_iSup_real, ← le_sub_iff_add_le]
  refine ciSup_le fun s ↦ ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine ciSup_le fun t ↦ le_sub_iff_add_le.mpr ?_
  rcases le_total s t with hst | hts
  · linarith [monotone_empiricalCdf x hst, cdf_nonneg P s, cdf_le_one P t]
  · linarith [monotone_cdf P hts, empiricalCdf_nonneg x t, empiricalCdf_le_one x s]

/-- On an empty sample, `F̂ = 0`, so Kuiper's statistic is `1` for every measure. -/
@[simp]
theorem kuiperStatistic_of_isEmpty [IsEmpty κ] (P : Measure ℝ) (x : κ → ℝ) :
    kuiperStatistic P x = 1 := by
  rw [kuiperStatistic_eq_iSup_real]
  have h1 : (⨆ t : ℝ, (empiricalCdf x t - cdf P t)) = 0 :=
    le_antisymm (ciSup_le fun t ↦ by simp [cdf_nonneg P t]) (iSup_empiricalCdf_sub_cdf_nonneg P x)
  have h2 : (⨆ t : ℝ, (cdf P t - empiricalCdf x t)) = 1 :=
    le_antisymm (ciSup_le fun t ↦ by simp [cdf_le_one P t])
      (le_of_tendsto (by simpa only [empiricalCdf_of_isEmpty, sub_zero] using tendsto_cdf_atTop P)
        (Eventually.of_forall fun t ↦ le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P x) t))
  rw [h1, h2, zero_add]

/-- Kuiper's statistic is invariant under reindexing the sample. -/
@[simp]
theorem kuiperStatistic_comp_equiv (P : Measure ℝ) (e : κ' ≃ κ) (x : κ → ℝ) :
    kuiperStatistic P (x ∘ e) = kuiperStatistic P x := by
  simp only [kuiperStatistic_def, empiricalCdf_comp_equiv]

/-- Kuiper's statistic is a measurable function of the sample, for every measure on `ℝ`. -/
@[fun_prop]
theorem measurable_kuiperStatistic (P : Measure ℝ) :
    Measurable (kuiperStatistic P : (κ → ℝ) → ℝ) :=
  (Measurable.iSup fun q : ℚ ↦ (measurable_empiricalCdf (q : ℝ)).sub measurable_const).add
    (Measurable.iSup fun q : ℚ ↦ measurable_const.sub (measurable_empiricalCdf (q : ℝ)))

/-! ### Order-statistic formulas -/

/-- Upper one-sided supremum `sup_t (F̂(t) - F(t))` for a nonempty sorted sample. -/
private theorem iSup_empiricalCdf_sub_cdf_eq {n : ℕ} [NeZero n] (P : Measure ℝ)
    (x : Fin n → ℝ) (hx : Monotone x) :
    (⨆ t : ℝ, (empiricalCdf x t - cdf P t)) =
      ⨆ i : Fin n, (((i : ℝ) + 1) / n - cdf P (x i)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hbf : BddAbove (range fun i : Fin n ↦ (((i : ℝ) + 1) / n - cdf P (x i))) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun i ↦ ?_)
  · set k : ℕ := (Finset.univ.filter fun j : Fin n ↦ x j ≤ t).card with hk_def
    have hk_le : k ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin, ← hk_def]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · set last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      have hlast : (((last : ℝ) + 1) / n) = 1 := by
        rw [show ((last : ℕ) : ℝ) + 1 = n from by
          simp only [last]; exact_mod_cast Nat.sub_add_cancel NeZero.one_le, div_self hn.ne']
      exact ((by rw [hk0]; simp [cdf_nonneg P t] : (k : ℝ) / n - cdf P t ≤ 0).trans
        (by rw [hlast]; linarith [cdf_le_one P (x last)])).trans (le_ciSup hbf last)
    · set i : Fin n := ⟨k - 1, by omega⟩
      have hxi : x i ≤ t :=
        (Tuple.lt_card_le_iff_apply_le_of_monotone hx).mp (by change k - 1 < k; omega)
      have hki : ((i : ℝ) + 1) = k := by simp only [i]; exact_mod_cast Nat.sub_add_cancel hkpos
      exact (by rw [hki]; linarith [monotone_cdf P hxi] :
        (k : ℝ) / n - cdf P t ≤ ((i : ℝ) + 1) / n - cdf P (x i)).trans (le_ciSup hbf i)
  · have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j : Fin n ↦ x j ≤ x i := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx (Finset.mem_Iic.mp hj)⟩
    have hcard : (i : ℕ) + 1 ≤ (Finset.univ.filter fun j : Fin n ↦ x j ≤ x i).card := by
      simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    have hE : ((i : ℝ) + 1) / n ≤ empiricalCdf x (x i) := by
      rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn.le
    exact (sub_le_sub_right hE _).trans (le_ciSup (bddAbove_range_empiricalCdf_sub_cdf P x) (x i))

/-- Lower one-sided supremum `sup_t (F(t) - F̂(t))` for a nonempty sorted sample. -/
private theorem iSup_cdf_sub_empiricalCdf_eq_leftLim {n : ℕ} [NeZero n] (P : Measure ℝ)
    (x : Fin n → ℝ) (hx : Monotone x) :
    (⨆ t : ℝ, (cdf P t - empiricalCdf x t)) =
      ⨆ i : Fin n, (leftLim (cdf P) (x i) - (i : ℝ) / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hbf : BddAbove (range fun i : Fin n ↦ leftLim (cdf P) (x i) - (i : ℝ) / n) :=
    (Set.finite_range _).bddAbove
  refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun i ↦ ?_)
  · set k : ℕ := (Finset.univ.filter fun j : Fin n ↦ x j ≤ t).card with hk_def
    have hk_le : k ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin, ← hk_def]
    rcases hk_le.eq_or_lt with hkn | hkn
    · set i0 : Fin n := ⟨0, NeZero.pos n⟩
      have hlim : 0 ≤ leftLim (cdf P) (x i0) :=
        (cdf_nonneg P (x i0 - 1)).trans ((cdf P).mono.le_leftLim (by linarith))
      exact ((by rw [hkn, div_self hn.ne']; linarith [cdf_le_one P t] :
        cdf P t - (k : ℝ) / n ≤ 0).trans (by simpa [i0] using hlim)).trans (le_ciSup hbf i0)
    · set i : Fin n := ⟨k, hkn⟩
      have hti : t < x i := not_le.mp fun hle ↦
        lt_irrefl k ((Tuple.lt_card_le_iff_apply_le_of_monotone hx).mpr hle)
      exact (sub_le_sub_right ((cdf P).mono.le_leftLim hti) _).trans (le_ciSup hbf i)
  · refine le_of_tendsto (((cdf P).mono.tendsto_leftLim (x i)).sub_const ((i : ℝ) / n)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < x i)
    have hsub : (Finset.univ.filter fun j : Fin n ↦ x j ≤ t) ⊆ Finset.Iio i := fun j hj ↦
      Finset.mem_Iio.mpr (hx.reflect_lt ((Finset.mem_filter.mp hj).right.trans_lt ht))
    have hcard : (Finset.univ.filter fun j : Fin n ↦ x j ≤ t).card ≤ (i : ℕ) := by
      simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    have hE : empiricalCdf x t ≤ (i : ℝ) / n := by
      rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn.le
    exact (sub_le_sub_left hE _).trans (le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P x) t)

/-- **General order-statistic formula for Kuiper's statistic.** For any measure `P` on `ℝ` (atoms
allowed) and any nonempty sorted sample `x : Fin n → ℝ`, Kuiper's statistic is
`max_i ((i + 1) / n - F(x i)) + max_i (F(x i⁻) - i / n)`, with a zero-based index `i`. -/
theorem kuiperStatistic_eq_iSup_leftLim {n : ℕ} [NeZero n] (P : Measure ℝ) (x : Fin n → ℝ)
    (hx : Monotone x) :
    kuiperStatistic P x =
      (⨆ i : Fin n, (((i : ℝ) + 1) / n - cdf P (x i))) +
        ⨆ i : Fin n, (leftLim (cdf P) (x i) - (i : ℝ) / n) := by
  rw [kuiperStatistic_eq_iSup_real, iSup_empiricalCdf_sub_cdf_eq P x hx,
    iSup_cdf_sub_empiricalCdf_eq_leftLim P x hx]

/-- **Kuiper's order-statistic formula.** For a nonempty sorted sample `x : Fin n → ℝ` at whose
points `cdf P` is continuous, Kuiper's statistic is
`max_i ((i + 1) / n - F(x i)) + max_i (F(x i) - i / n)`, with a zero-based index `i`. Ties in `x`
are handled without extra hypotheses. -/
theorem kuiperStatistic_eq_iSup {n : ℕ} [NeZero n] (P : Measure ℝ) (x : Fin n → ℝ)
    (hx : Monotone x) (hP : ∀ i, ContinuousAt (cdf P) (x i)) :
    kuiperStatistic P x =
      (⨆ i : Fin n, (((i : ℝ) + 1) / n - cdf P (x i))) +
        ⨆ i : Fin n, (cdf P (x i) - (i : ℝ) / n) := by
  rw [kuiperStatistic_eq_iSup_leftLim P x hx]
  congr 1
  exact iSup_congr fun i ↦ by
    rw [leftLim_eq_of_tendsto ((hP i).tendsto.mono_left nhdsWithin_le_nhds)]

/-- **Kuiper's order-statistic formula for an unsorted sample.** Expressed directly in terms of
`TauCeti.orderStatistic`, assuming `cdf P` is continuous at every observation. -/
theorem kuiperStatistic_eq_iSup_orderStatistic {n : ℕ} [NeZero n] (P : Measure ℝ) (x : Fin n → ℝ)
    (hP : ∀ i, ContinuousAt (cdf P) (x i)) :
    kuiperStatistic P x =
      (⨆ i : Fin n, (((i : ℝ) + 1) / n - cdf P (orderStatistic i x))) +
        ⨆ i : Fin n, (cdf P (orderStatistic i x) - (i : ℝ) / n) := by
  rw [← kuiperStatistic_comp_equiv P (Tuple.sort x) x,
    kuiperStatistic_eq_iSup P (x ∘ Tuple.sort x) (Tuple.monotone_sort x)
      fun i ↦ hP (Tuple.sort x i)]
  simp only [Function.comp_apply, ← orderStatistic_def]

/-- For a single observation at a continuity point of `cdf P`, Kuiper's statistic is `1`. -/
theorem kuiperStatistic_unique [Unique κ] (P : Measure ℝ) (x : κ → ℝ)
    (hP : ContinuousAt (cdf P) (x default)) : kuiperStatistic P x = 1 := by
  let e : Fin 1 ≃ κ := Equiv.ofUnique (Fin 1) κ
  rw [← kuiperStatistic_comp_equiv P e x,
    kuiperStatistic_eq_iSup P (x ∘ e) (fun i j _ ↦ by rw [Subsingleton.elim i j])
      fun i ↦ by simpa only [Function.comp_apply, Unique.eq_default (e i)] using hP]
  simp only [ciSup_unique, Fin.val_eq_zero, Nat.cast_zero, zero_add, Nat.cast_one, div_one,
    sub_zero]; ring

/-! ### Distribution-freeness -/

/-- **Kuiper's statistic after the probability integral transform.** If `cdf P` is continuous at
every observation `x i`, applying `cdf P` to the sample yields the same Kuiper statistic against
the uniform law on `[0, 1]`, even when observations lie in a flat interval of `cdf P`. -/
theorem kuiperStatistic_eq_kuiperStatistic_cdf_comp (P : Measure ℝ) (x : κ → ℝ)
    (hP : ∀ i, ContinuousAt (cdf P) (x i)) :
    kuiperStatistic P x =
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ cdf P (x i)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [kuiperStatistic_of_isEmpty, kuiperStatistic_of_isEmpty]
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  set n := Fintype.card κ
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e₀ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let e : Fin n ≃ κ := (Tuple.sort (x ∘ e₀)).trans e₀
  rw [← kuiperStatistic_comp_equiv P e x, ← kuiperStatistic_comp_equiv U e (fun i ↦ cdf P (x i)),
    kuiperStatistic_eq_iSup P (x ∘ e) (Tuple.monotone_sort (x ∘ e₀)) (fun i ↦ hP (e i)),
    kuiperStatistic_eq_iSup U ((fun i ↦ cdf P (x i)) ∘ e)
      ((monotone_cdf P).comp (Tuple.monotone_sort (x ∘ e₀)))
      (fun _ ↦ (continuous_cdf_of_noAtoms U).continuousAt)]
  congr 1 <;> refine iSup_congr fun i ↦ ?_ <;>
    simp only [Function.comp_apply, U,
      Probability.cdf_volume_restrict_Icc_zero_one ⟨cdf_nonneg P _, cdf_le_one P _⟩]

/-- **Kuiper's statistic is distribution-free.** For i.i.d. observations from a probability law
with continuous CDF, the law of `kuiperStatistic P` equals that of the uniform statistic for an
i.i.d. uniform sample on `[0, 1]` of the same size. -/
theorem map_kuiperStatistic_pi (P : Measure ℝ) [IsProbabilityMeasure P] (hP : Continuous (cdf P)) :
    (Measure.pi fun _ : κ ↦ P).map (kuiperStatistic P) =
      (Measure.pi fun _ : κ ↦ volume.restrict (Icc (0 : ℝ) 1)).map
        (kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1))) := by
  have := (continuous_cdf_iff P).mp hP
  have h := measurePreserving_pi (fun _ : κ ↦ P) _ fun _ ↦ (realMod0MeasureIso P).measurePreserving
  rw [← h.map_eq, Measure.map_map (measurable_kuiperStatistic _) h.measurable, Function.comp_def,
    realMod0MeasureIso_toFun]
  exact congrArg (fun f ↦ (Measure.pi fun _ : κ ↦ P).map f) <|
    funext fun x ↦ kuiperStatistic_eq_kuiperStatistic_cdf_comp P x fun _ ↦ hP.continuousAt

/-! ### Order-isomorphism, cut-point, and rotation invariance -/

/-- Kuiper's statistic is invariant under pushing forward both the law and the sample by an order
isomorphism of `ℝ` (atoms allowed). -/
theorem kuiperStatistic_map_orderIso (P : Measure ℝ) [IsProbabilityMeasure P] (f : ℝ ≃o ℝ)
    (x : κ → ℝ) : kuiperStatistic (P.map f) (f ∘ x) = kuiperStatistic P x := by
  have hE (t : ℝ) : empiricalCdf (f ∘ x) t = empiricalCdf x (f.symm t) := by
    rw [empiricalCdf_eq_card_filter_div, empiricalCdf_eq_card_filter_div]
    congr 3; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun h ↦ by simpa only [f.symm_apply_apply] using f.symm.monotone h,
      fun h ↦ by simpa only [f.apply_symm_apply] using f.monotone h⟩
  rw [kuiperStatistic_eq_iSup_real, kuiperStatistic_eq_iSup_real]
  simp only [hE, cdf_map_orderIso]
  rw [f.symm.surjective.iSup_comp (g := fun s ↦ empiricalCdf x s - cdf P s),
    f.symm.surjective.iSup_comp (g := fun s ↦ cdf P s - empiricalCdf x s)]

/-- Kuiper's statistic is invariant under translating both the law and the sample by the same
constant (atoms allowed). -/
theorem kuiperStatistic_map_add_const (P : Measure ℝ) [IsProbabilityMeasure P] (c : ℝ)
    (x : κ → ℝ) :
    kuiperStatistic (P.map (· + c)) (fun i ↦ x i + c) = kuiperStatistic P x :=
  kuiperStatistic_map_orderIso P (OrderIso.addRight c) x

/-- Abstract supremum shift under circular wrap-around of a function supported on `[a, a + p)`. -/
private theorem iSup_eq_sub_of_wrap {a b p c : ℝ} {f g : ℝ → ℝ}
    (hmid : ∀ s ∈ Ico b (a + p), g s = f s - c)
    (hwrap : ∀ s ∈ Ico (a + p) (b + p), g s = f (s - p) - c)
    (hf0 : ∀ t ∉ Ico a (a + p), f t = 0) (hg0 : ∀ s ∉ Ico b (b + p), g s = 0)
    (hbf : BddAbove (range f)) (hbg : BddAbove (range g))
    (hc : c ≤ ⨆ t, f t) (h0 : 0 ≤ (⨆ s, g s) + c) :
    (⨆ s, g s) = (⨆ t, f t) - c := by
  refine le_antisymm (ciSup_le fun s ↦ ?_) (sub_le_iff_le_add.mpr (ciSup_le fun t ↦ ?_))
  · by_cases hs : s ∈ Ico b (b + p)
    · rcases lt_or_ge s (a + p) with hlt | hge
      · rw [hmid s ⟨hs.left, hlt⟩]; exact sub_le_sub_right (le_ciSup hbf s) c
      · rw [hwrap s ⟨hge, hs.right⟩]; exact sub_le_sub_right (le_ciSup hbf (s - p)) c
    · rw [hg0 s hs]; linarith
  · by_cases ht : t ∈ Ico a (a + p)
    · rcases lt_or_ge t b with hlt | hge
      · have hw := hwrap (t + p) ⟨by linarith [ht.left], by linarith⟩
        rw [add_sub_cancel_right] at hw; linarith [le_ciSup hbg (t + p)]
      · linarith [hmid t ⟨hge, ht.right⟩, le_ciSup hbg t]
    · rw [hf0 t ht]; exact h0

/-- Kuiper's statistic is unchanged under a circular wrap-around plus a constant shift lying within
the oscillation of both discrepancies. -/
private theorem kuiperStatistic_eq_of_wrap {a b p c : ℝ} {P Q : Measure ℝ} {x y : κ → ℝ}
    (hmid : ∀ s ∈ Ico b (a + p), empiricalCdf y s - cdf Q s = (empiricalCdf x s - cdf P s) - c)
    (hwrap : ∀ s ∈ Ico (a + p) (b + p),
      empiricalCdf y s - cdf Q s = (empiricalCdf x (s - p) - cdf P (s - p)) - c)
    (hPx : ∀ t ∉ Ico a (a + p), empiricalCdf x t - cdf P t = 0)
    (hQy : ∀ s ∉ Ico b (b + p), empiricalCdf y s - cdf Q s = 0)
    (hc1 : c ≤ ⨆ t : ℝ, (empiricalCdf x t - cdf P t))
    (hc2 : -c ≤ ⨆ t : ℝ, (cdf P t - empiricalCdf x t))
    (h01 : 0 ≤ (⨆ s : ℝ, (empiricalCdf y s - cdf Q s)) + c)
    (h02 : 0 ≤ (⨆ s : ℝ, (cdf Q s - empiricalCdf y s)) - c) :
    kuiperStatistic P x = kuiperStatistic Q y := by
  have hS := iSup_eq_sub_of_wrap hmid hwrap hPx hQy
    (bddAbove_range_empiricalCdf_sub_cdf P x) (bddAbove_range_empiricalCdf_sub_cdf Q y) hc1 h01
  have hI := iSup_eq_sub_of_wrap (c := -c)
    (fun s hs ↦ by linarith [hmid s hs]) (fun s hs ↦ by linarith [hwrap s hs])
    (fun t ht ↦ by linarith [hPx t ht]) (fun s hs ↦ by linarith [hQy s hs])
    (bddAbove_range_cdf_sub_empiricalCdf P x) (bddAbove_range_cdf_sub_empiricalCdf Q y)
    hc2 (by linarith)
  rw [kuiperStatistic_eq_iSup_real, kuiperStatistic_eq_iSup_real]
  linarith

private theorem measurable_coe_equivIco (p : ℝ) [Fact (0 < p)] (a : ℝ) :
    Measurable fun z : AddCircle p ↦ (AddCircle.equivIco p a z : ℝ) :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco p a).measurable

private theorem isProbabilityMeasure_map_equivIco {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] (a : ℝ) :
    IsProbabilityMeasure (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) :=
  ⟨by rw [Measure.map_apply (measurable_coe_equivIco p a) MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

private theorem coe_equivIco_eq_of_mem {p : ℝ} [Fact (0 < p)] {a x : ℝ} {z : AddCircle p}
    (hx : x ∈ Ico a (a + p)) (hz : (x : AddCircle p) = z) :
    (AddCircle.equivIco p a z : ℝ) = x := by
  rw [← hz]; exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := p) (a := a) hx)

private theorem coe_equivIco_add_zsmul {p : ℝ} [Fact (0 < p)] (a : ℝ) (k : ℤ)
    (z : AddCircle p) :
    (AddCircle.equivIco p (a + k * p) z : ℝ) = (AddCircle.equivIco p a z : ℝ) + k * p :=
  coe_equivIco_eq_of_mem
    ⟨by linarith [(AddCircle.equivIco p a z).property.left],
      by linarith [(AddCircle.equivIco p a z).property.right]⟩
    (by rw [AddCircle.coe_add, AddCircle.coe_equivIco, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul,
      AddCircle.coe_period, smul_zero, add_zero])

private theorem coe_equivIco_shift {p : ℝ} [Fact (0 < p)] {a b : ℝ} (hab : a ≤ b)
    (hbp : b < a + p) (z : AddCircle p) :
    (AddCircle.equivIco p b z : ℝ) =
      if b ≤ (AddCircle.equivIco p a z : ℝ) then (AddCircle.equivIco p a z : ℝ)
      else (AddCircle.equivIco p a z : ℝ) + p := by
  have hu := (AddCircle.equivIco p a z).property
  split_ifs with hbu
  · exact coe_equivIco_eq_of_mem ⟨hbu, by linarith [hu.right]⟩ AddCircle.coe_equivIco
  · exact coe_equivIco_eq_of_mem ⟨by linarith [hu.left], by linarith [not_le.mp hbu]⟩
      (by rw [AddCircle.coe_add, AddCircle.coe_equivIco, AddCircle.coe_period, add_zero])

private theorem cdf_map_equivIco_boundary {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ] (a : ℝ) :
    let P := μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)
    (∀ t < a, cdf P t = 0) ∧ (∀ t ≥ a + p, cdf P t = 1) ∧ P.real (Iio (a + p)) = 1 := by
  intro P
  have hφ := measurable_coe_equivIco p a
  have := isProbabilityMeasure_map_equivIco μ a
  refine ⟨fun t ht ↦ cdf_eq_zero_of_ae_lt P ((ae_map_iff hφ.aemeasurable
      (measurableSet_lt measurable_const measurable_id)).mpr
      (ae_of_all _ fun z ↦ ht.trans_le (AddCircle.equivIco p a z).property.left)),
    fun t ht ↦ cdf_eq_one_of_ae_le P ((ae_map_iff hφ.aemeasurable
      (measurableSet_le measurable_id measurable_const)).mpr
      (ae_of_all _ fun z ↦ (AddCircle.equivIco p a z).property.right.le.trans ht)), ?_⟩
  rw [map_measureReal_apply hφ measurableSet_Iio,
    show (fun z : AddCircle p ↦ (AddCircle.equivIco p a z : ℝ)) ⁻¹' Iio (a + p) = univ from
      eq_univ_of_forall fun z ↦ (AddCircle.equivIco p a z).property.right, probReal_univ]

private theorem cdf_map_equivIco_mid {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ] {a b s : ℝ} (hab : a ≤ b)
    (hbp : b < a + p) (hs : s ∈ Ico b (a + p)) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p b z : ℝ)) s =
      cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) s -
        (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio b) := by
  have := isProbabilityMeasure_map_equivIco μ a; have := isProbabilityMeasure_map_equivIco μ b
  rw [cdf_eq_real, cdf_eq_real,
    ← measureReal_sdiff (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hs.left)) measurableSet_Iio,
    map_measureReal_apply (measurable_coe_equivIco p b) measurableSet_Iic,
    map_measureReal_apply (measurable_coe_equivIco p a) (measurableSet_Iic.diff measurableSet_Iio)]
  congr 1; ext z
  simp only [mem_preimage, mem_Iic, Set.mem_sdiff, mem_Iio, not_lt, and_comm]
  rw [coe_equivIco_shift hab hbp z]; split_ifs with h
  · exact ⟨fun h1 ↦ ⟨h, h1⟩, fun h1 ↦ h1.right⟩
  · exact ⟨fun h1 ↦ False.elim (by linarith [(AddCircle.equivIco p a z).property.left, hs.right]),
      fun h1 ↦ False.elim (h h1.left)⟩

private theorem cdf_map_equivIco_wrap {p : ℝ} [Fact (0 < p)]
    (μ : Measure (AddCircle p)) [IsProbabilityMeasure μ] {a b s : ℝ} (hab : a ≤ b)
    (hbp : b < a + p) (hs : s ∈ Ico (a + p) (b + p)) :
    cdf (μ.map fun z ↦ (AddCircle.equivIco p b z : ℝ)) s =
      1 - (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio b) +
        cdf (μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) (s - p) := by
  have := isProbabilityMeasure_map_equivIco μ a; have := isProbabilityMeasure_map_equivIco μ b
  have hdisj : Disjoint (Iio b)ᶜ (Iic (s - p)) :=
    Set.disjoint_left.mpr fun y hy1 hy2 ↦ hy1 (hy2.trans_lt (by linarith [hs.right]))
  rw [cdf_eq_real, cdf_eq_real,
    ← probReal_compl_eq_one_sub (μ := μ.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
      measurableSet_Iio, ← measureReal_union hdisj measurableSet_Iic,
    map_measureReal_apply (measurable_coe_equivIco p b) measurableSet_Iic,
    map_measureReal_apply (measurable_coe_equivIco p a)
      (measurableSet_Iio.compl.union measurableSet_Iic)]
  congr 1; ext z
  simp only [mem_preimage, mem_Iic, mem_union, mem_compl_iff, mem_Iio, not_lt]
  rw [coe_equivIco_shift hab hbp z]; split_ifs with h
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ (AddCircle.equivIco p a z).property.right.le.trans hs.left⟩
  · exact ⟨fun h1 ↦ Or.inr (by linarith),
      fun h1 ↦ h1.elim (fun h2 ↦ False.elim (h h2)) (fun h2 ↦ by linarith)⟩

private theorem empiricalCdf_equivIco_eq_cdf [Nonempty κ] {p : ℝ} [Fact (0 < p)] (a : ℝ)
    (θ : κ → AddCircle p) (t : ℝ) :
    empiricalCdf (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) t =
      cdf ((Probability.empiricalFiniteMeasure θ : Measure (AddCircle p)).map
        fun z ↦ (AddCircle.equivIco p a z : ℝ)) t := by
  have hmap := congrArg FiniteMeasure.toMeasure
    (Probability.map_empiricalFiniteMeasure (measurable_coe_equivIco p a) θ)
  rw [FiniteMeasure.toMeasure_map] at hmap; rw [hmap, cdf_empiricalFiniteMeasure]; rfl

private theorem discrepancy_equivIco_notMem [Nonempty κ] {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] (a : ℝ) (θ : κ → AddCircle p)
    {t : ℝ} (ht : t ∉ Ico a (a + p)) :
    empiricalCdf (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) t -
      cdf (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) t = 0 := by
  set μ : Measure (AddCircle p) := (Probability.empiricalFiniteMeasure θ : Measure (AddCircle p))
  obtain ⟨hν_lt, hν_ge, _⟩ := cdf_map_equivIco_boundary ν a
  obtain ⟨hμ_lt, hμ_ge, _⟩ := cdf_map_equivIco_boundary μ a
  rw [empiricalCdf_equivIco_eq_cdf a θ t]
  rcases lt_or_ge t a with h | h
  · rw [hμ_lt t h, hν_lt t h, sub_self]
  · rw [hμ_ge t (not_lt.mp fun hlt ↦ ht ⟨h, hlt⟩), hν_ge t (not_lt.mp fun hlt ↦ ht ⟨h, hlt⟩),
      sub_self]

private theorem tendsto_discrepancy_equivIco_nhdsLT [Nonempty κ] {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] (a : ℝ) (θ : κ → AddCircle p) (t₀ : ℝ) :
    Tendsto (fun t ↦ empiricalCdf (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) t -
        cdf (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ)) t) (𝓝[<] t₀)
      (𝓝 (((Probability.empiricalFiniteMeasure θ : Measure (AddCircle p)).map
        fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio t₀) -
        (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ)).real (Iio t₀))) := by
  set μ : Measure (AddCircle p) := (Probability.empiricalFiniteMeasure θ : Measure (AddCircle p))
  have := isProbabilityMeasure_map_equivIco ν a; have := isProbabilityMeasure_map_equivIco μ a
  simp_rw [empiricalCdf_equivIco_eq_cdf a θ, ← leftLim_cdf _ t₀]
  exact ((cdf _).mono.tendsto_leftLim t₀).sub ((cdf _).mono.tendsto_leftLim t₀)

/-- Shifting the cut point by less than a full period leaves Kuiper's statistic unchanged. -/
private theorem kuiperStatistic_map_equivIco_eq_of_lt [Nonempty κ] {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] {a b : ℝ} (hab : a < b) (hbp : b < a + p)
    (θ : κ → AddCircle p) :
    kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) =
      kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p b z : ℝ))
        (fun i ↦ (AddCircle.equivIco p b (θ i) : ℝ)) := by
  set μ : Measure (AddCircle p) := (Probability.empiricalFiniteMeasure θ : Measure (AddCircle p))
  let φ (c : ℝ) : AddCircle p → ℝ := fun z ↦ (AddCircle.equivIco p c z : ℝ)
  set Pₐ := ν.map (φ a); set P_b := ν.map (φ b)
  set c_b : ℝ := (μ.map (φ a)).real (Iio b) - Pₐ.real (Iio b)
  have hmid (s : ℝ) (hs : s ∈ Ico b (a + p)) :
      empiricalCdf (φ b ∘ θ) s - cdf P_b s = (empiricalCdf (φ a ∘ θ) s - cdf Pₐ s) - c_b := by
    dsimp only [φ, Pₐ, P_b, c_b, Function.comp_def]
    rw [empiricalCdf_equivIco_eq_cdf a θ, empiricalCdf_equivIco_eq_cdf b θ,
      cdf_map_equivIco_mid μ hab.le hbp hs, cdf_map_equivIco_mid ν hab.le hbp hs]; ring
  have hlim_b : Tendsto (fun t ↦ empiricalCdf (φ a ∘ θ) t - cdf Pₐ t) (𝓝[<] b) (𝓝 c_b) :=
    tendsto_discrepancy_equivIco_nhdsLT ν a θ b
  have hlim_ap : Tendsto (fun t ↦ empiricalCdf (φ a ∘ θ) t - cdf Pₐ t) (𝓝[<] (a + p)) (𝓝 0) := by
    have h1 := (cdf_map_equivIco_boundary μ a).right.right
    have h2 := (cdf_map_equivIco_boundary ν a).right.right
    dsimp only [φ, Pₐ, Function.comp_def]
    simpa only [μ, h1, h2, sub_self] using tendsto_discrepancy_equivIco_nhdsLT ν a θ (a + p)
  change kuiperStatistic Pₐ (φ a ∘ θ) = kuiperStatistic P_b (φ b ∘ θ)
  refine kuiperStatistic_eq_of_wrap hmid
    (fun s hs ↦ by
      dsimp only [φ, Pₐ, P_b, c_b, Function.comp_def]
      rw [empiricalCdf_equivIco_eq_cdf a θ, empiricalCdf_equivIco_eq_cdf b θ,
        cdf_map_equivIco_wrap μ hab.le hbp hs, cdf_map_equivIco_wrap ν hab.le hbp hs]; ring)
    (fun _ ↦ discrepancy_equivIco_notMem ν a θ) (fun _ ↦ discrepancy_equivIco_notMem ν b θ)
    (le_of_tendsto hlim_b (Eventually.of_forall fun t ↦
      le_ciSup (bddAbove_range_empiricalCdf_sub_cdf Pₐ (φ a ∘ θ)) t))
    (le_of_tendsto hlim_b.neg (Eventually.of_forall fun t ↦ by
      simpa only [neg_sub] using le_ciSup (bddAbove_range_cdf_sub_empiricalCdf Pₐ (φ a ∘ θ)) t))
    (le_of_tendsto hlim_ap (by
      filter_upwards [Ioo_mem_nhdsLT hbp] with r hr
      linarith [hmid r ⟨hr.left.le, hr.right⟩,
        le_ciSup (bddAbove_range_empiricalCdf_sub_cdf P_b (φ b ∘ θ)) r]))
    (le_of_tendsto (by simpa only [neg_zero] using hlim_ap.neg) (by
      filter_upwards [Ioo_mem_nhdsLT hbp] with r hr
      linarith [hmid r ⟨hr.left.le, hr.right⟩,
        le_ciSup (bddAbove_range_cdf_sub_empiricalCdf P_b (φ b ∘ θ)) r]))

/-- **Origin independence on the circle.** For every probability measure `ν` on `AddCircle p`
(atoms allowed), every finite sample `θ`, and any two cut points `a, b : ℝ`, Kuiper's statistic
computed in the chart `[a, a + p)` equals that computed in the chart `[b, b + p)`. -/
theorem kuiperStatistic_map_equivIco_eq {p : ℝ} [hp : Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] (a b : ℝ) (θ : κ → AddCircle p) :
    kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) =
      kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p b z : ℝ))
        (fun i ↦ (AddCircle.equivIco p b (θ i) : ℝ)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [kuiperStatistic_of_isEmpty, kuiperStatistic_of_isEmpty]
  set b' : ℝ := toIcoMod hp.out a b; set k : ℤ := toIcoDiv hp.out a b
  have hb_eq : b = b' + k * p := by dsimp only [b', k, toIcoMod]; rw [zsmul_eq_mul]; ring
  have := isProbabilityMeasure_map_equivIco ν b'
  rw [show (fun z : AddCircle p ↦ (AddCircle.equivIco p b z : ℝ)) =
      (· + (k : ℝ) * p) ∘ (fun z ↦ (AddCircle.equivIco p b' z : ℝ)) from
        funext fun z ↦ by rw [hb_eq, Function.comp_apply, coe_equivIco_add_zsmul],
    show (fun i ↦ (AddCircle.equivIco p b (θ i) : ℝ)) =
      fun i ↦ (AddCircle.equivIco p b' (θ i) : ℝ) + (k : ℝ) * p from
        funext fun i ↦ by rw [hb_eq, coe_equivIco_add_zsmul],
    ← Measure.map_map (measurable_add_const _) (measurable_coe_equivIco p b'),
    kuiperStatistic_map_add_const]
  have hb'mem : b' ∈ Ico a (a + p) := toIcoMod_mem_Ico hp.out a b
  rcases hb'mem.left.eq_or_lt with hab' | hab'
  · rw [← hab']
  · exact kuiperStatistic_map_equivIco_eq_of_lt ν hab' hb'mem.right θ

/-- **Rotation equivariance on the circle.** Rotating both a probability measure `ν` on
`AddCircle p` and a sample `θ` by `α : AddCircle p` leaves Kuiper's statistic unchanged (atoms
allowed). -/
theorem kuiperStatistic_map_equivIco_add {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] (a : ℝ) (α : AddCircle p)
    (θ : κ → AddCircle p) :
    kuiperStatistic ((ν.map (· + α)).map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i + α) : ℝ)) =
      kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective α
  have hrot (z : AddCircle p) :
      (AddCircle.equivIco p a (z + (r : AddCircle p)) : ℝ) =
        (AddCircle.equivIco p (a - r) z : ℝ) + r :=
    coe_equivIco_eq_of_mem
      ⟨by linarith [(AddCircle.equivIco p (a - r) z).property.left],
        by linarith [(AddCircle.equivIco p (a - r) z).property.right]⟩
      (by rw [AddCircle.coe_add, AddCircle.coe_equivIco])
  have := isProbabilityMeasure_map_equivIco ν (a - r)
  rw [Measure.map_map (measurable_coe_equivIco p a) (measurable_add_const _),
    show ((fun z : AddCircle p ↦ (AddCircle.equivIco p a z : ℝ)) ∘ (· + (r : AddCircle p))) =
      (· + r) ∘ fun z ↦ (AddCircle.equivIco p (a - r) z : ℝ) from funext hrot,
    ← Measure.map_map (measurable_add_const _) (measurable_coe_equivIco p (a - r))]
  simp_rw [hrot]; rw [kuiperStatistic_map_add_const, kuiperStatistic_map_equivIco_eq ν (a - r) a θ]

/-- **Rotation invariance on the circle for rotation-invariant laws.** If `ν` is a
translation-invariant probability measure on `AddCircle p` (such as Haar measure), rotating the
sample `θ` by any angle `α` leaves Kuiper's statistic unchanged. -/
theorem kuiperStatistic_map_equivIco_add_of_isAddRightInvariant {p : ℝ} [Fact (0 < p)]
    (ν : Measure (AddCircle p)) [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    (a : ℝ) (α : AddCircle p) (θ : κ → AddCircle p) :
    kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i + α) : ℝ)) =
      kuiperStatistic (ν.map fun z ↦ (AddCircle.equivIco p a z : ℝ))
        (fun i ↦ (AddCircle.equivIco p a (θ i) : ℝ)) := by
  have h := kuiperStatistic_map_equivIco_add ν a α θ
  rwa [map_add_right_eq_self] at h

private theorem map_volume_addCircle_one_equivIco :
    (volume : Measure (AddCircle (1 : ℝ))).map (fun z ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hmp
  rw [← hmp.map_eq,
    Measure.map_map (measurable_coe_equivIco (1 : ℝ) 0) AddCircle.measurable_mk']
  have hae : ((fun z ↦ (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)) ∘ ((↑) : ℝ → AddCircle (1 : ℝ)))
      =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] id := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact AddCircle.equivIco_coe_of_mem ⟨hx.left.le, by linarith [hx.right]⟩
  rw [Measure.map_congr hae, Measure.map_id, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- **Cyclic shift invariance of the uniform Kuiper statistic.** Wrapping a sample modulo `1` after
adding any shift `c` gives the same uniform Kuiper statistic as wrapping without the shift. -/
theorem kuiperStatistic_volume_restrict_Icc_fract_add_eq (u : κ → ℝ) (c : ℝ) :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (u i + c)) =
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (u i)) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have hcoe (r : ℝ) : (AddCircle.equivIco (1 : ℝ) 0 (r : AddCircle (1 : ℝ)) : ℝ) = Int.fract r := by
    simpa only [div_one, mul_one] using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) r
  have h := kuiperStatistic_map_equivIco_add_of_isAddRightInvariant (p := (1 : ℝ))
    (volume : Measure (AddCircle (1 : ℝ))) 0 (c : AddCircle (1 : ℝ))
    (fun i ↦ (u i : AddCircle (1 : ℝ)))
  rw [map_volume_addCircle_one_equivIco] at h
  simpa only [← AddCircle.coe_add, hcoe] using h

private theorem discrepancy_volume_restrict_Icc_notMem [Nonempty κ] (u : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∉ Ico (0 : ℝ) 1) :
    empiricalCdf u t - cdf (volume.restrict (Icc (0 : ℝ) 1)) t = 0 := by
  have hU : volume.restrict (Icc (0 : ℝ) 1) = Probability.uniformMeasure 0 1 := by
    rw [Probability.uniformMeasure_zero_one_eq_restrict_Ioc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [hU, Probability.cdf_uniformMeasure zero_lt_one]
  rcases lt_or_ge t 0 with hlt | hge
  · rw [empiricalCdf_eq_zero_iff.mpr fun i ↦ hlt.trans_le (hu i).left]; simp [hlt.le]
  · have hge' : 1 ≤ t := not_lt.mp fun hlt ↦ ht ⟨hge, hlt⟩
    rw [empiricalCdf_eq_one_iff.mpr fun i ↦ (hu i).right.trans hge']
    simp [not_le.mpr (zero_lt_one.trans_le hge'), hge']

private theorem empiricalCdf_fract_eq_add (u : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    empiricalCdf (fun i ↦ Int.fract (u i)) t =
      empiricalCdf u t + (Probability.empiricalFiniteMeasure u : Measure ℝ).real {1} := by
  set μ : Measure ℝ := (Probability.empiricalFiniteMeasure u : Measure ℝ)
  have hae : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    classical
    refine (Probability.ae_mem_image_empiricalFiniteMeasure u).mono fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hu i
  have hfr : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub (measurable_from_top.comp Int.floor_mono.measurable)
  have hmap : (Probability.empiricalFiniteMeasure (fun i ↦ Int.fract (u i)) : Measure ℝ) =
      μ.map Int.fract :=
    (congrArg FiniteMeasure.toMeasure (Probability.map_empiricalFiniteMeasure hfr u)).symm
  rw [empiricalCdf_def, empiricalCdf_def, hmap, map_measureReal_apply hfr measurableSet_Iic,
    ← measureReal_union (Set.disjoint_singleton_right.mpr (not_le.mpr ht.right))
      (measurableSet_singleton 1)]
  refine measureReal_congr (hae.mono fun y hy ↦ ?_)
  simp only [mem_preimage, mem_Iic, mem_union, mem_singleton_iff]
  by_cases h1 : y = 1
  · simp [h1, ht.left]
  · rw [Int.fract_eq_self.mpr ⟨hy.left, lt_of_le_of_ne hy.right h1⟩]; simp [h1]

private theorem tendsto_cdf_sub_empiricalCdf_Icc_one [Nonempty κ] (u : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ cdf (volume.restrict (Icc (0 : ℝ) 1)) t - empiricalCdf u t) (𝓝[<] 1)
      (𝓝 ((Probability.empiricalFiniteMeasure u : Measure ℝ).real {1})) := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  set μ : Measure ℝ := (Probability.empiricalFiniteMeasure u : Measure ℝ)
  have hμ1 : μ.real (Iio 1) = 1 - μ.real {1} := by
    have hdisj : Disjoint (Iio (1 : ℝ)) {1} := Set.disjoint_singleton_right.mpr (lt_irrefl 1)
    have h1 := measureReal_union (μ := μ) hdisj (measurableSet_singleton 1)
    rw [Iio_union_right, ← empiricalCdf_def,
      empiricalCdf_eq_one_iff.mpr fun i ↦ (hu i).right] at h1; linarith
  have hF : Tendsto (cdf U) (𝓝[<] 1) (𝓝 1) := by
    simpa only [U, Probability.cdf_volume_restrict_Icc_zero_one ⟨zero_le_one, le_rfl⟩] using
      ((continuous_cdf_of_noAtoms U).continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 1))
  have hE : Tendsto (empiricalCdf u) (𝓝[<] 1) (𝓝 (1 - μ.real {1})) := by
    rw [show empiricalCdf u = cdf μ from funext fun t ↦ (cdf_empiricalFiniteMeasure u t).symm]
    simpa only [leftLim_cdf μ 1, hμ1] using (cdf μ).mono.tendsto_leftLim 1
  simpa only [sub_sub_cancel] using hF.sub hE

private theorem kuiperStatistic_volume_restrict_Icc_fract_eq (u : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (u i)) =
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) u := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [kuiperStatistic_of_isEmpty, kuiperStatistic_of_isEmpty]
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set μ : Measure ℝ := (Probability.empiricalFiniteMeasure u : Measure ℝ)
  set m : ℝ := μ.real {1}; set v : κ → ℝ := fun i ↦ Int.fract (u i)
  have hv : ∀ i, v i ∈ Icc (0 : ℝ) 1 := fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hmid (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      empiricalCdf v s - cdf U s = (empiricalCdf u s - cdf U s) - (-m) := by
    rw [empiricalCdf_fract_eq_add u hu hs]; ring
  symm
  refine kuiperStatistic_eq_of_wrap (a := 0) (b := 0) (p := 1) (c := -m)
    (fun s hs ↦ hmid s (by simpa only [zero_add] using hs))
    (fun s hs ↦ False.elim (by linarith [hs.left, hs.right]))
    (fun t ht ↦ discrepancy_volume_restrict_Icc_notMem u hu (by simpa only [zero_add] using ht))
    (fun s hs ↦ discrepancy_volume_restrict_Icc_notMem v hv (by simpa only [zero_add] using hs))
    (by linarith [iSup_empiricalCdf_sub_cdf_nonneg U u, measureReal_nonneg (μ := μ) (s := {1})])
    (by simpa only [neg_neg] using (le_of_tendsto (tendsto_cdf_sub_empiricalCdf_Icc_one u hu)
      (Eventually.of_forall fun t ↦ le_ciSup (bddAbove_range_cdf_sub_empiricalCdf U u) t)))
    (by
      have hGu0 : 0 ≤ empiricalCdf u 0 - cdf U 0 := by
        simpa only [U, Probability.cdf_volume_restrict_Icc_zero_one ⟨le_rfl, zero_le_one⟩,
          sub_zero] using empiricalCdf_nonneg u 0
      linarith [hmid 0 ⟨le_rfl, zero_lt_one⟩, le_ciSup (bddAbove_range_empiricalCdf_sub_cdf U v) 0])
    (by linarith [iSup_cdf_sub_empiricalCdf_nonneg U v, measureReal_nonneg (μ := μ) (s := {1})])

/-- **Rotation invariance of the uniform Kuiper statistic on `[0, 1]`.** For any sample in `[0, 1]`
and any real shift `c`, rotating the sample modulo `1` via `u i ↦ Int.fract (u i + c)` preserves
Kuiper's statistic against the uniform law on `[0, 1]`. -/
theorem kuiperStatistic_volume_restrict_Icc_fract_add (u : κ → ℝ)
    (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) (c : ℝ) :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) (fun i ↦ Int.fract (u i + c)) =
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) u :=
  (kuiperStatistic_volume_restrict_Icc_fract_add_eq u c).trans
    (kuiperStatistic_volume_restrict_Icc_fract_eq u hu)

/-! ### Sharpness examples -/

private theorem ciSup_fin_two (f : Fin 2 → ℝ) : (⨆ i : Fin 2, f i) = max (f 0) (f 1) := by
  refine le_antisymm (ciSup_le fun i ↦ ?_)
    (max_le (le_ciSup (Set.finite_range f).bddAbove 0) (le_ciSup (Set.finite_range f).bddAbove 1))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem kuiperStatistic_dirac_zero :
    kuiperStatistic (Measure.dirac (0 : ℝ)) ![0] = 0 := by
  have hdirac (t : ℝ) : cdf (Measure.dirac (0 : ℝ)) t = if 0 ≤ t then 1 else 0 := by
    rw [cdf_eq_real, measureReal_def]
    by_cases h : (0 : ℝ) ≤ t <;> simp [Measure.dirac_apply' _ measurableSet_Iic, h]
  have hE (t : ℝ) : empiricalCdf (![0] : Fin 1 → ℝ) t = if 0 ≤ t then 1 else 0 := by
    rw [empiricalCdf_eq_card_filter_div, Fintype.card_fin]; by_cases h : (0 : ℝ) ≤ t <;> simp [h]
  simp [kuiperStatistic_def, hdirac, hE]

/-- Continuity of `cdf P` at the sample points cannot be dropped from `kuiperStatistic_eq_iSup`,
`kuiperStatistic_eq_kuiperStatistic_cdf_comp`, or `map_kuiperStatistic_pi` (`P = dirac 0`). -/
example :
    kuiperStatistic (Measure.dirac (0 : ℝ)) ![0] = 0 ∧
      ((⨆ i : Fin 1, (((i : ℝ) + 1) / 1 - cdf (Measure.dirac (0 : ℝ)) (![0] i))) +
        ⨆ i : Fin 1, (cdf (Measure.dirac (0 : ℝ)) (![0] i) - (i : ℝ) / 1)) = 1 ∧
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1))
        (fun i : Fin 1 ↦ cdf (Measure.dirac (0 : ℝ)) (![0] i)) = 1 ∧
      (Measure.pi fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ)).map
        (kuiperStatistic (Measure.dirac (0 : ℝ))) ≠
        (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Icc (0 : ℝ) 1)).map
          (kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1))) := by
  have h0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def]; simp [Measure.dirac_apply' _ measurableSet_Iic]
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hU := continuous_cdf_of_noAtoms (volume.restrict (Icc (0 : ℝ) 1))
  refine ⟨kuiperStatistic_dirac_zero, by simp [h0],
    kuiperStatistic_unique _ _ hU.continuousAt, fun heq ↦ ?_⟩
  have hmeas := congrArg (fun μ : Measure ℝ ↦ μ {0}) heq
  rw [Measure.map_apply (measurable_kuiperStatistic _) (measurableSet_singleton 0),
    Measure.map_apply (measurable_kuiperStatistic _) (measurableSet_singleton 0)] at hmeas
  have hR : kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) ⁻¹' {(0 : ℝ)} =
      (∅ : Set (Fin 1 → ℝ)) := eq_empty_of_forall_notMem fun x hx ↦ by
    rw [mem_preimage, mem_singleton_iff,
      kuiperStatistic_unique (volume.restrict (Icc (0 : ℝ) 1)) x hU.continuousAt] at hx
    norm_num at hx
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ)), x = ![0] := by
    have hc (i : Fin 1) : ∀ᵐ x ∂(Measure.pi fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ)), x i = 0 :=
      (measurePreserving_eval (fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ)) i).quasiMeasurePreserving.ae
        ((ae_dirac_iff (measurableSet_singleton 0)).mpr rfl)
    filter_upwards [ae_all_iff.mpr hc] with x hx; ext i; fin_cases i; exact hx 0
  have hL : (Measure.pi fun _ : Fin 1 ↦ Measure.dirac (0 : ℝ))
      (kuiperStatistic (Measure.dirac (0 : ℝ)) ⁻¹' {0}) = 1 := by
    rw [measure_congr (Filter.eventuallyEqSet_univ.mpr
      (hae.mono fun x hx ↦ by simp [hx, kuiperStatistic_dirac_zero])), measure_univ]
  rw [hL, hR, measure_empty] at hmeas; exact one_ne_zero hmeas

private theorem kuiperStatistic_fin_two_Icc {a b : ℝ} (hab : a ≤ b) :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) ![a, b] =
      max (1 / 2 - cdf (volume.restrict (Icc (0 : ℝ) 1)) a)
        (1 - cdf (volume.restrict (Icc (0 : ℝ) 1)) b) +
      max (cdf (volume.restrict (Icc (0 : ℝ) 1)) a)
        (cdf (volume.restrict (Icc (0 : ℝ) 1)) b - 1 / 2) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hmono : Monotone (![a, b] : Fin 2 → ℝ) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [hab] at h ⊢
  rw [kuiperStatistic_eq_iSup _ _ hmono fun _ ↦ (continuous_cdf_of_noAtoms _).continuousAt,
    ciSup_fin_two, ciSup_fin_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add, zero_div, sub_zero]; norm_num

/-- Monotonicity of `x` cannot be dropped from `kuiperStatistic_eq_iSup` (`![3 / 4, 1 / 4]`). -/
example :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) ![3 / 4, 1 / 4] = 1 / 2 ∧
      ((⨆ i : Fin 2, (((i : ℝ) + 1) / 2 -
          cdf (volume.restrict (Icc (0 : ℝ) 1)) (![3 / 4, 1 / 4] i))) +
        ⨆ i : Fin 2, (cdf (volume.restrict (Icc (0 : ℝ) 1)) (![3 / 4, 1 / 4] i) -
          (i : ℝ) / 2)) = 3 / 2 := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have h14 : cdf U (1 / 4) = 1 / 4 := Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)
  have h34 : cdf U (3 / 4) = 3 / 4 := Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← kuiperStatistic_comp_equiv U (Equiv.swap (0 : Fin 2) 1),
      show (![3 / 4, 1 / 4] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![1 / 4, 3 / 4] from
        funext fun i ↦ by fin_cases i <;> simp,
      kuiperStatistic_fin_two_Icc (by norm_num), h14, h34]; norm_num
  · rw [ciSup_fin_two, ciSup_fin_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, h14, h34]; norm_num

/-- `∀ i, u i ∈ Icc 0 1` cannot be dropped from `kuiperStatistic_volume_restrict_Icc_fract_add`. -/
example :
    kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1)) ![3 / 2, 2] = 1 ∧
      kuiperStatistic (volume.restrict (Icc (0 : ℝ) 1))
        (fun i : Fin 2 ↦ Int.fract ((![3 / 2, 2] : Fin 2 → ℝ) i + 0)) = 1 / 2 := by
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have h0 : cdf U 0 = 0 := Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)
  have h12 : cdf U (1 / 2) = 1 / 2 := Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)
  have h1 : cdf U 1 = 1 := Probability.cdf_volume_restrict_Icc_zero_one (by norm_num)
  have h32 : cdf U (3 / 2) = 1 := le_antisymm (cdf_le_one U _) (h1 ▸ monotone_cdf U (by norm_num))
  have h2 : cdf U 2 = 1 := le_antisymm (cdf_le_one U _) (h1 ▸ monotone_cdf U (by norm_num))
  have hfr : (fun i : Fin 2 ↦ Int.fract ((![3 / 2, 2] : Fin 2 → ℝ) i + 0)) ∘
      Equiv.swap (0 : Fin 2) 1 = ![0, 1 / 2] := by
    ext i; fin_cases i
    · simp
    · change Int.fract (3 / 2 + 0 : ℝ) = 1 / 2
      rw [add_zero, Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, ⟨1, by norm_num⟩⟩
  exact ⟨by rw [kuiperStatistic_fin_two_Icc (by norm_num), h32, h2]; norm_num,
    by rw [← kuiperStatistic_comp_equiv U (Equiv.swap (0 : Fin 2) 1), hfr,
      kuiperStatistic_fin_two_Icc (by norm_num), h0, h12]; norm_num⟩

end MeasureTheory.Measure

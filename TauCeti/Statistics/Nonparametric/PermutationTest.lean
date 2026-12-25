/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Permutation tests

For a test statistic `T : (ι → X) → ℝ` on a finite index type `ι`, the unrandomized permutation
p-value `permutationPValue T z` is the fraction of permutations `σ : Equiv.Perm ι` with
`T z ≤ T (z ∘ σ)`. The randomized permutation p-value `randomizedPermutationPValue T z u` breaks
ties using `u : ℝ`, weighting strict exceedances `T z < T (z ∘ σ)` by `1` and ties
`T (z ∘ σ) = T z` by `u`.

More generally, for a finite family of transformations `act : G → Ω → Ω` closed under
right-composition up to re-indexing (`∀ h, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω`),
we define `groupPValue act T ω` and `randomizedGroupPValue act T ω u`. When every `act g` preserves
a probability measure `μ` and `T` is `AEMeasurable` with respect to `μ`, Hoeffding's exact
finite-sample validity holds (`measureReal_groupPValue_le`, with sharp discrete bound
`measureReal_groupPValue_le_floor`), and with an independent tie-breaker uniform on `[0, 1]` the
randomized p-value is exactly uniform (`measureReal_randomizedGroupPValue_eq`). This specializes to
coordinate permutations, pooled i.i.d. laws `Measure.pi`, and paired independence tests permuting
only the second coordinates (`permSnd`).

## Main definitions

* `TauCeti.groupPValue`, `TauCeti.randomizedGroupPValue`: p-values for a transformation family.
* `TauCeti.permutationPValue`, `TauCeti.randomizedPermutationPValue`: permutation p-values.
* `TauCeti.permSnd`: permutation of the second coordinates of a sample of pairs.

## Main results

* `TauCeti.card_filter_card_le_le`, `TauCeti.card_filter_upperFrac_le_floor`,
  `TauCeti.card_filter_upperFrac_le`, `TauCeti.sum_volumeReal_randomizedRank_le`: deterministic
  finite-orbit tail bounds and uniformity.
* `TauCeti.measureReal_groupPValue_le_floor`, `TauCeti.measureReal_groupPValue_le`,
  `TauCeti.measureReal_randomizedGroupPValue_eq`,
  `TauCeti.measureReal_randomizedGroupPValue_indep_eq`: validity and exact uniformity under
  transformation-invariant laws.
* `TauCeti.measureReal_permutationPValue_le_floor`, `TauCeti.measureReal_permutationPValue_le`,
  `TauCeti.measureReal_randomizedPermutationPValue_eq`,
  `TauCeti.measureReal_randomizedPermutationPValue_indep_eq`: Hoeffding's validity and exact
  uniformity for permutation tests.
* `TauCeti.measureReal_pi_permutationPValue_le`,
  `TauCeti.measureReal_pi_randomizedPermutationPValue_eq`,
  `TauCeti.measureReal_pi_prod_permSnd_groupPValue_le`,
  `TauCeti.measureReal_pi_prod_permSnd_randomizedGroupPValue_eq`: pooled i.i.d. and paired
  independence applications.

## References

* W. Hoeffding, *The large-sample power of tests based on permutations of observations*,
  Ann. Math. Statist. 23 (1952), 169–192.
* E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005,
  Section 15.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

/-! ### Finite-orbit counting and tie-breaking uniformity -/

section FiniteOrbit

variable {G : Type*} [Fintype G]

/-- For any finite type `G`, linear order `β`, `f : G → β`, and `k : ℕ`, at most `k` elements
`g : G` have at most `k` elements `h : G` with `f g ≤ f h`. -/
theorem card_filter_card_le_le {β : Type*} [LinearOrder β] (f : G → β) (k : ℕ) :
    (Finset.univ.filter fun g : G ↦ (Finset.univ.filter fun h : G ↦ f g ≤ f h).card ≤ k).card ≤
      k := by
  set S := Finset.univ.filter fun g : G ↦ (Finset.univ.filter fun h : G ↦ f g ≤ f h).card ≤ k
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · obtain ⟨g₀, hg₀S, hg₀min⟩ := S.exists_min_image f hS
    have hsub : S ⊆ Finset.univ.filter fun h : G ↦ f g₀ ≤ f h :=
      fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg₀min g hg⟩
    exact (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hg₀S).right

/-- Sharp discrete orbit tail bound: for `α ≥ 0`, the fraction of `g : G` with upper-tail fraction
at most `α` is at most `⌊α * |G|⌋₊ / |G|`. -/
theorem card_filter_upperFrac_le_floor (f : G → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun g : G ↦
        ((Finset.univ.filter fun h : G ↦ f g ≤ f h).card : ℝ) / Fintype.card G ≤ α).card : ℝ) /
      Fintype.card G ≤ (⌊α * Fintype.card G⌋₊ : ℝ) / Fintype.card G := by
  rcases isEmpty_or_nonempty G with _ | _
  · simp
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hfilt : (Finset.univ.filter fun g : G ↦
      ((Finset.univ.filter fun h : G ↦ f g ≤ f h).card : ℝ) / Fintype.card G ≤ α) =
      Finset.univ.filter fun g : G ↦
        (Finset.univ.filter fun h : G ↦ f g ≤ f h).card ≤ ⌊α * Fintype.card G⌋₊ := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, div_le_iff₀ hN,
      Nat.le_floor_iff (mul_nonneg hα hN.le)]
  rw [hfilt]; refine div_le_div_of_nonneg_right ?_ hN.le
  exact_mod_cast card_filter_card_le_le f ⌊α * Fintype.card G⌋₊

/-- For any finite type `G`, `f : G → ℝ`, and `α ≥ 0`, the fraction of `g : G` whose upper-tail
fraction `#{h | f g ≤ f h} / |G|` is at most `α` is itself at most `α`. -/
theorem card_filter_upperFrac_le (f : G → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ((Finset.univ.filter fun g : G ↦
        ((Finset.univ.filter fun h : G ↦ f g ≤ f h).card : ℝ) / Fintype.card G ≤ α).card : ℝ) /
      Fintype.card G ≤ α := by
  rcases isEmpty_or_nonempty G with _ | _
  · simpa using hα
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact (card_filter_upperFrac_le_floor f hα).trans
    ((div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hα hN.le)))

private abbrev gtCount (f : G → ℝ) (v : ℝ) : ℕ :=
  (Finset.univ.filter fun h : G ↦ v < f h).card

private abbrev eqCount (f : G → ℝ) (v : ℝ) : ℕ :=
  (Finset.univ.filter fun h : G ↦ f h = v).card

/-- Strict exceedances and ties partition the weak exceedances `{h | v ≤ f h}`. -/
private theorem gtCount_add_eqCount_eq (f : G → ℝ) (v : ℝ) :
    gtCount f v + eqCount f v = (Finset.univ.filter fun h : G ↦ v ≤ f h).card := by
  rw [gtCount, eqCount, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hlt : v < f h
  · simp [hlt, hlt.le, hlt.ne']
  · by_cases heq : f h = v
    · simp [heq]
    · have hlt' : f h < v := lt_of_le_of_ne (not_lt.mp hlt) heq
      simp [hlt, heq, hlt']

/-- For `v₁ < v₂`, every element with `v₂ ≤ f h` satisfies `v₁ < f h`. -/
private theorem gtCount_add_eqCount_le_gtCount (f : G → ℝ) {v₁ v₂ : ℝ} (hv : v₁ < v₂) :
    gtCount f v₂ + eqCount f v₂ ≤ gtCount f v₁ := by
  rw [gtCount_add_eqCount_eq]
  refine Finset.card_le_card fun h hh ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact hv.trans_le hh

/-- Natural-number rank blocks `[gtCount f v, gtCount f v + eqCount f v)` are pairwise disjoint. -/
private theorem pairwiseDisjoint_orbitIco_nat (f : G → ℝ) (s : Set ℝ) :
    s.PairwiseDisjoint fun v ↦ Finset.Ico (gtCount f v) (gtCount f v + eqCount f v) := by
  intro v₁ _ v₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  intro k hk₁ hk₂; simp only [Finset.mem_Ico] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := gtCount_add_eqCount_le_gtCount f hlt; omega
  · have := gtCount_add_eqCount_le_gtCount f hgt; omega

/-- Real rank blocks `[gtCount f v, gtCount f v + eqCount f v)` are pairwise disjoint. -/
private theorem pairwiseDisjoint_orbitIco_real (f : G → ℝ) (s : Set ℝ) :
    s.PairwiseDisjoint fun v ↦ Ico (gtCount f v : ℝ) ((gtCount f v + eqCount f v : ℕ) : ℝ) := by
  intro v₁ _ v₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ((gtCount f v₂ + eqCount f v₂ : ℕ) : ℝ) ≤ gtCount f v₁ := by
      exact_mod_cast gtCount_add_eqCount_le_gtCount f hlt
    linarith [hy₁.left, hy₂.right]
  · have : ((gtCount f v₁ + eqCount f v₁ : ℕ) : ℝ) ≤ gtCount f v₂ := by
      exact_mod_cast gtCount_add_eqCount_le_gtCount f hgt
    linarith [hy₂.left, hy₁.right]

/-- The natural-number rank blocks partition `Finset.range (Fintype.card G)`. -/
private theorem biUnion_orbitIco_nat_eq_range (f : G → ℝ) :
    (Finset.univ.image f).biUnion (fun v ↦ Finset.Ico (gtCount f v) (gtCount f v + eqCount f v)) =
      Finset.range (Fintype.card G) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_range] at hk ⊢
    obtain ⟨v, _, _, hklt⟩ := hk
    exact hklt.trans_le (by
      rw [gtCount_add_eqCount_eq]; exact (Finset.card_le_univ _).trans_eq Finset.card_univ)
  · rw [Finset.card_range, Finset.card_biUnion (pairwiseDisjoint_orbitIco_nat f _),
      Finset.sum_congr rfl fun v _ ↦ by rw [Nat.card_Ico, Nat.add_sub_cancel_left],
      ← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ.image f)
        (fun g _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ g)), Finset.card_univ]

/-- The real rank blocks over `Finset.univ.image f` partition `[0, Fintype.card G)`. -/
private theorem iUnion_orbitIco_real_eq (f : G → ℝ) :
    (⋃ v ∈ Finset.univ.image f, Ico (gtCount f v : ℝ) ((gtCount f v + eqCount f v : ℕ) : ℝ)) =
      Ico (0 : ℝ) (Fintype.card G : ℝ) := by
  ext y; simp only [mem_iUnion, mem_Ico, exists_prop]
  constructor
  · rintro ⟨v, _, hlo, hhi⟩
    have hle : ((gtCount f v + eqCount f v : ℕ) : ℝ) ≤ Fintype.card G := by
      exact_mod_cast (by
        rw [gtCount_add_eqCount_eq]; exact (Finset.card_le_univ _).trans_eq Finset.card_univ)
    exact ⟨le_trans (Nat.cast_nonneg _) hlo, hhi.trans_le hle⟩
  · rintro ⟨hy0, hyN⟩
    have hfl : ⌊y⌋₊ ∈ (Finset.univ.image f).biUnion
        (fun v ↦ Finset.Ico (gtCount f v) (gtCount f v + eqCount f v)) := by
      rw [biUnion_orbitIco_nat_eq_range]; exact Finset.mem_range.mpr ((Nat.floor_lt hy0).mpr hyN)
    obtain ⟨v, hv, hmem⟩ := Finset.mem_biUnion.mp hfl
    rw [Finset.mem_Ico] at hmem
    exact ⟨v, hv, (Nat.le_floor_iff hy0).mp hmem.left, (Nat.floor_lt hy0).mp hmem.right⟩

/-- Lebesgue measure of `[a, b) ∩ (-∞, x]` equals `ENNReal.ofReal (min b x - a)`. -/
private theorem volume_Ico_inter_Iic (a b x : ℝ) :
    volume (Ico a b ∩ Iic x) = ENNReal.ofReal (min b x - a) := by
  by_cases h : x < b
  · have hset : Ico a b ∩ Iic x = Icc a x := by
      ext u; simp only [mem_inter_iff, mem_Ico, mem_Iic, mem_Icc]
      exact ⟨fun ⟨⟨ha, _⟩, hx⟩ ↦ ⟨ha, hx⟩, fun ⟨ha, hx⟩ ↦ ⟨⟨ha, hx.trans_lt h⟩, hx⟩⟩
    rw [hset, Real.volume_Icc, min_eq_right h.le]
  · push Not at h
    have hset : Ico a b ∩ Iic x = Ico a b := inter_eq_left.mpr fun _ hu ↦ hu.right.le.trans h
    rw [hset, Real.volume_Ico, min_eq_left h]

/-- Scaling a uniform `[0, 1]` tail event to the rank block `[a, a + m)`. -/
private theorem volumeReal_restrict_Icc_Iic_div {a m : ℕ} (hm : 0 < m) (x : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic ((x - a) / m)) =
      volume.real (Ico (a : ℝ) ((a + m : ℕ) : ℝ) ∩ Iic x) / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hI : Iic ((x - a) / m) ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) (min 1 ((x - a) / m)) := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc, sub_zero,
    Measure.real_def, volume_Ico_inter_Iic]
  have hmin : min (1 : ℝ) ((x - a) / m) = (min ((a + m : ℕ) : ℝ) x - a) / m := by
    rw [Nat.cast_add, ← min_sub_sub_right, add_sub_cancel_left, ← min_div_div_right hm'.le,
      div_self hm'.ne']
  rw [hmin, ENNReal.ofReal_div_of_pos hm', ENNReal.toReal_div, ENNReal.toReal_ofReal hm'.le]

private theorem eqCount_pos (f : G → ℝ) (g : G) : 0 < eqCount f (f g) :=
  Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, rfl⟩⟩

/-- Rewriting one summand of `sum_volumeReal_randomizedRank_le` as a scaled rank-block measure. -/
private theorem volumeReal_randomizedRank_term [Nonempty G] (f : G → ℝ) (α : ℝ) (g : G) :
    (volume.restrict (Icc (0 : ℝ) 1)).real
        {u : ℝ | ((gtCount f (f g) : ℝ) + u * (eqCount f (f g) : ℝ)) / Fintype.card G ≤ α} =
      volume.real (Ico (gtCount f (f g) : ℝ)
        ((gtCount f (f g) + eqCount f (f g) : ℕ) : ℝ) ∩ Iic (α * Fintype.card G)) /
        eqCount f (f g) := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hm := eqCount_pos f g
  have hset : {u : ℝ | ((gtCount f (f g) : ℝ) + u * (eqCount f (f g) : ℝ)) / Fintype.card G ≤ α} =
      Iic ((α * Fintype.card G - gtCount f (f g)) / eqCount f (f g)) := by
    ext u; simp only [mem_ofPred_eq, mem_Iic, div_le_iff₀ hN,
      le_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hm)]
    constructor <;> intro h <;> linarith
  rw [hset]; exact volumeReal_restrict_Icc_Iic_div hm (α * Fintype.card G)

/-- Summing scaled rank-block measures over a tie fiber recovers the block's full measure. -/
private theorem sum_fiber_volumeReal_rankBlock (f : G → ℝ) (x : ℝ) {v : ℝ}
    (hv : v ∈ Finset.univ.image f) :
    (∑ g ∈ Finset.univ.filter fun g ↦ f g = v,
      volume.real (Ico (gtCount f (f g) : ℝ)
        ((gtCount f (f g) + eqCount f (f g) : ℕ) : ℝ) ∩ Iic x) / eqCount f (f g)) =
    volume.real (Ico (gtCount f v : ℝ) ((gtCount f v + eqCount f v : ℕ) : ℝ) ∩ Iic x) := by
  obtain ⟨g₀, _, rfl⟩ := Finset.mem_image.mp hv
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).right], Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (eqCount_pos f g₀).ne')]

/-- **Deterministic finite-orbit uniformity of randomized ranks.** For any nonempty finite type
`G`, any `f : G → ℝ`, and any `α ∈ [0, 1]`, averaging over `g : G` the uniform `[0, 1]`
probability that the randomized upper-tail rank of `f g` is at most `α` gives exactly `α`. -/
theorem sum_volumeReal_randomizedRank_le [Nonempty G] (f : G → ℝ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (volume.restrict (Icc (0 : ℝ) 1)).real
        {u : ℝ | (((Finset.univ.filter fun h : G ↦ f g < f h).card : ℝ) +
          u * ((Finset.univ.filter fun h : G ↦ f h = f g).card : ℝ)) / Fintype.card G ≤ α} =
      α := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [volumeReal_randomizedRank_term f α]
  have hunion : (⋃ v ∈ Finset.univ.image f,
      Ico (gtCount f v : ℝ) ((gtCount f v + eqCount f v : ℕ) : ℝ) ∩ Iic (α * Fintype.card G)) =
      Ico (0 : ℝ) (Fintype.card G : ℝ) ∩ Iic (α * Fintype.card G) := by
    rw [← iUnion_orbitIco_real_eq f]; ext y; simp
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f) (g := f)
    (fun g _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ g)),
    Finset.sum_congr rfl fun v hv ↦ sum_fiber_volumeReal_rankBlock f (α * Fintype.card G) hv,
    ← measureReal_biUnion_finset
      ((pairwiseDisjoint_orbitIco_real f _).mono fun _ ↦ inter_subset_left)
      (fun _ _ ↦ measurableSet_Ico.inter measurableSet_Iic)
      (fun _ _ ↦ ((measure_mono inter_subset_left).trans_lt
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne),
    hunion, Measure.real_def, volume_Ico_inter_Iic,
    min_eq_right (mul_le_of_le_one_left hN.le hα.right), sub_zero,
    ENNReal.toReal_ofReal (mul_nonneg hα.left hN.le), mul_comm α]
  exact inv_mul_cancel_left₀ hN.ne' α

end FiniteOrbit

/-! ### Randomization p-values for a finite family of transformations -/

section GroupPValue

variable {G Ω : Type*} [Fintype G]

/-- Unrandomized p-value of `T` at `ω` under `act : G → Ω → Ω`: fraction of `g` with
`T ω ≤ T (act g ω)`. -/
def groupPValue (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) : ℝ :=
  ((Finset.univ.filter fun g : G ↦ T ω ≤ T (act g ω)).card : ℝ) / Fintype.card G

/-- Defining formula of `groupPValue`. -/
theorem groupPValue_def (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) :
    groupPValue act T ω =
      ((Finset.univ.filter fun g : G ↦ T ω ≤ T (act g ω)).card : ℝ) / Fintype.card G := (rfl)

/-- Randomized p-value of `T` at `ω` with tie-breaker `u : ℝ` under `act : G → Ω → Ω`. -/
def randomizedGroupPValue (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) (u : ℝ) : ℝ :=
  (((Finset.univ.filter fun g : G ↦ T ω < T (act g ω)).card : ℝ) +
    u * ((Finset.univ.filter fun g : G ↦ T (act g ω) = T ω).card : ℝ)) / Fintype.card G

/-- Defining formula of `randomizedGroupPValue`. -/
theorem randomizedGroupPValue_def (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) (u : ℝ) :
    randomizedGroupPValue act T ω u =
      (((Finset.univ.filter fun g : G ↦ T ω < T (act g ω)).card : ℝ) +
        u * ((Finset.univ.filter fun g : G ↦ T (act g ω) = T ω).card : ℝ)) / Fintype.card G :=
  (rfl)

/-- `groupPValue` is nonnegative. -/
theorem groupPValue_nonneg (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) : 0 ≤ groupPValue act T ω :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `groupPValue` is at most `1`. -/
theorem groupPValue_le_one (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) : groupPValue act T ω ≤ 1 := by
  rw [groupPValue_def]
  rcases Nat.eq_zero_or_pos (Fintype.card G) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast (Finset.card_le_univ _).trans_eq Finset.card_univ

/-- Whenever some transformation fixes `ω`, `groupPValue` is at least `(|G| : ℝ)⁻¹`. -/
theorem inv_card_le_groupPValue {act : G → Ω → Ω} {ω : Ω} (hfix : ∃ e : G, act e ω = ω)
    (T : Ω → ℝ) : (Fintype.card G : ℝ)⁻¹ ≤ groupPValue act T ω := by
  obtain ⟨e, he⟩ := hfix; rw [groupPValue_def, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by rw [he]⟩⟩)

/-- For a constant test statistic on a nonempty family, `groupPValue` equals `1`. -/
theorem groupPValue_const [Nonempty G] (act : G → Ω → Ω) (c : ℝ) (ω : Ω) :
    groupPValue act (fun _ ↦ c) ω = 1 := by
  simp [groupPValue_def, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- At `u = 1`, `randomizedGroupPValue` coincides with `groupPValue`. -/
theorem randomizedGroupPValue_one (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω) :
    randomizedGroupPValue act T ω 1 = groupPValue act T ω := by
  rw [randomizedGroupPValue_def, groupPValue_def, one_mul]
  congr 1; exact_mod_cast gtCount_add_eqCount_eq (fun g ↦ T (act g ω)) (T ω)

/-- For `u ∈ [0, 1]`, `randomizedGroupPValue` takes values in `[0, 1]`. -/
theorem randomizedGroupPValue_mem_Icc (act : G → Ω → Ω) (T : Ω → ℝ) (ω : Ω)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : randomizedGroupPValue act T ω u ∈ Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hu.left (Nat.cast_nonneg _)))
    (Nat.cast_nonneg _), ?_⟩
  calc randomizedGroupPValue act T ω u
      ≤ randomizedGroupPValue act T ω 1 := by
        rw [randomizedGroupPValue_def, randomizedGroupPValue_def]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _); gcongr; exact hu.right
    _ = groupPValue act T ω := randomizedGroupPValue_one act T ω
    _ ≤ 1 := groupPValue_le_one act T ω

/-- For a constant test statistic on a nonempty family, `randomizedGroupPValue` equals `u`. -/
theorem randomizedGroupPValue_const [Nonempty G] (act : G → Ω → Ω) (c : ℝ) (ω : Ω) (u : ℝ) :
    randomizedGroupPValue act (fun _ ↦ c) ω u = u := by
  simp [randomizedGroupPValue_def, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- `groupPValue` is measurable when `T` and every transformation `act g` are measurable. -/
@[fun_prop]
theorem measurable_groupPValue [MeasurableSpace Ω] {act : G → Ω → Ω}
    (hact : ∀ g, Measurable (act g)) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable (groupPValue act T) := by
  have hfun : groupPValue act T = fun ω ↦
      (∑ g : G, if T ω ≤ T (act g ω) then (1 : ℝ) else 0) / Fintype.card G := by
    ext ω; simp only [groupPValue_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [hfun]
  exact (Finset.measurable_sum Finset.univ fun g _ ↦ Measurable.ite
    (measurableSet_le hT (hT.comp (hact g))) measurable_const measurable_const).div_const _

/-- `Function.uncurry (randomizedGroupPValue act T)` is measurable on `Ω × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_randomizedGroupPValue [MeasurableSpace Ω] {act : G → Ω → Ω}
    (hact : ∀ g, Measurable (act g)) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable (Function.uncurry (randomizedGroupPValue act T)) := by
  have hfun : Function.uncurry (randomizedGroupPValue act T) = fun p : Ω × ℝ ↦
      ((∑ g : G, if T p.fst < T (act g p.fst) then (1 : ℝ) else 0) +
        p.snd * (∑ g : G, if T (act g p.fst) = T p.fst then (1 : ℝ) else 0)) /
        Fintype.card G := by
    ext ⟨ω, u⟩; simp only [Function.uncurry, randomizedGroupPValue_def, Finset.card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hfun]
  exact ((Finset.measurable_sum Finset.univ fun g _ ↦ Measurable.ite
    (measurableSet_lt (hT.comp measurable_fst) (hT.comp ((hact g).comp measurable_fst)))
    measurable_const measurable_const).add
    (measurable_snd.mul (Finset.measurable_sum Finset.univ fun g _ ↦ Measurable.ite
      (measurableSet_eq_fun (hT.comp ((hact g).comp measurable_fst)) (hT.comp measurable_fst))
      measurable_const measurable_const))).div_const _

/-- Re-indexing a filtered count along an orbit closed under composition. -/
private theorem card_filter_act {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (P : Ω → Prop) [DecidablePred P] (h : G) (ω : Ω) :
    (Finset.univ.filter fun g : G ↦ P (act g (act h ω))).card =
      (Finset.univ.filter fun k : G ↦ P (act k ω)).card := by
  obtain ⟨e, he⟩ := hcomp h; simp_rw [Finset.card_filter, he]
  exact Equiv.sum_comp e fun k ↦ if P (act k ω) then 1 else 0

private theorem groupPValue_act {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (T : Ω → ℝ) (h : G) (ω : Ω) :
    groupPValue act T (act h ω) =
      ((Finset.univ.filter fun k : G ↦ T (act h ω) ≤ T (act k ω)).card : ℝ) / Fintype.card G := by
  rw [groupPValue_def, card_filter_act hcomp (fun z ↦ T (act h ω) ≤ T z) h ω]

private theorem randomizedGroupPValue_act {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (T : Ω → ℝ) (h : G) (ω : Ω) (u : ℝ) :
    randomizedGroupPValue act T (act h ω) u =
      (((Finset.univ.filter fun k : G ↦ T (act h ω) < T (act k ω)).card : ℝ) +
        u * ((Finset.univ.filter fun k : G ↦ T (act k ω) = T (act h ω)).card : ℝ)) /
        Fintype.card G := by
  rw [randomizedGroupPValue_def, card_filter_act hcomp (fun z ↦ T (act h ω) < T z) h ω,
    card_filter_act hcomp (fun z ↦ T z = T (act h ω)) h ω]

end GroupPValue

/-- Modifying an `AEMeasurable` statistic on a null set preserves its orbit values a.e. -/
private theorem ae_eq_mk_orbit {G Ω : Type*} [Finite G] [MeasurableSpace Ω] {μ : Measure Ω}
    {act : G → Ω → Ω} (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) :
    ∀ᵐ ω ∂μ, T ω = hT.mk T ω ∧ ∀ g : G, T (act g ω) = hT.mk T (act g ω) :=
  hT.ae_eq_mk.and (ae_all_iff.mpr fun g ↦ (hinv g).quasiMeasurePreserving.ae_eq_comp hT.ae_eq_mk)

section GroupValidity

variable {G Ω : Type*} [Fintype G] [Nonempty G] [MeasurableSpace Ω]

/-- Averaging an integrable function over a finite family of measure-preserving transformations
leaves its integral unchanged. -/
private theorem integral_eq_avg_act {μ : Measure Ω} {act : G → Ω → Ω}
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ) {F : Ω → ℝ} (hF : Integrable F μ) :
    ∫ ω, F ω ∂μ = ∫ ω, (Fintype.card G : ℝ)⁻¹ * ∑ h : G, F (act h ω) ∂μ := by
  have hinvF : ∀ h : G, ∫ ω, F (act h ω) ∂μ = ∫ ω, F ω ∂μ := fun h ↦ by
    rw [← integral_map (hinv h).measurable.aemeasurable
      (by rw [(hinv h).map_eq]; exact hF.aestronglyMeasurable), (hinv h).map_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun h ω ↦ F (act h ω))
    fun h _ ↦ (hinv h).integrable_comp_of_integrable hF]
  simp_rw [hinvF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _).symm

/-- Sharp discrete validity for a measurable test statistic under an invariant law. -/
private theorem measureReal_groupPValue_le_floor_of_measurable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | groupPValue act T ω ≤ α} ≤ (⌊α * Fintype.card G⌋₊ : ℝ) / Fintype.card G := by
  set S : Set Ω := {ω | groupPValue act T ω ≤ α}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_groupPValue (fun g ↦ (hinv g).measurable) hT) measurable_const
  have hint : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hS
  calc
    μ.real S = ∫ ω, (Fintype.card G : ℝ)⁻¹ * ∑ h : G, S.indicator (1 : Ω → ℝ) (act h ω) ∂μ := by
      rw [← integral_indicator_one hS, integral_eq_avg_act hinv hint]
    _ ≤ ∫ _ω, ((⌊α * Fintype.card G⌋₊ : ℝ) / Fintype.card G) ∂μ := by
      refine integral_mono ((integrable_finsetSum Finset.univ (f := fun h ω ↦ S.indicator 1
        (act h ω)) fun h _ ↦ (hinv h).integrable_comp_of_integrable hint).const_mul _)
        (integrable_const _) fun ω ↦ ?_
      have hpt : (Fintype.card G : ℝ)⁻¹ * ∑ h : G, S.indicator (1 : Ω → ℝ) (act h ω) =
          ((Finset.univ.filter fun h : G ↦
            ((Finset.univ.filter fun k : G ↦ T (act h ω) ≤ T (act k ω)).card : ℝ) /
              Fintype.card G ≤ α).card : ℝ) / Fintype.card G := by
        classical
        rw [div_eq_inv_mul]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Set.indicator_apply, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        simp only [S, mem_ofPred_eq, groupPValue_act hcomp T h ω]
      rw [hpt]; exact card_filter_upperFrac_le_floor (fun k ↦ T (act k ω)) hα
    _ = (⌊α * Fintype.card G⌋₊ : ℝ) / Fintype.card G := by simp

/-- **Discrete Hoeffding bound**: `μ.real {ω | groupPValue act T ω ≤ α} ≤ ⌊α * |G|⌋₊ / |G|`. -/
theorem measureReal_groupPValue_le_floor {μ : Measure Ω} [IsProbabilityMeasure μ]
    {act : G → Ω → Ω} (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | groupPValue act T ω ≤ α} ≤ (⌊α * Fintype.card G⌋₊ : ℝ) / Fintype.card G := by
  have hae : {ω | groupPValue act T ω ≤ α} =ᵐ[μ] {ω | groupPValue act (hT.mk T) ω ≤ α} := by
    filter_upwards [ae_eq_mk_orbit hinv hT] with ω ⟨hω, hact⟩; simp only [groupPValue_def, hω, hact]
  rw [measureReal_congr hae]
  exact measureReal_groupPValue_le_floor_of_measurable hcomp hinv hT.measurable_mk hα

/-- **Hoeffding's exact finite-sample validity** under a transformation-invariant law `μ`. -/
theorem measureReal_groupPValue_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {act : G → Ω → Ω} (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | groupPValue act T ω ≤ α} ≤ α := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  exact (measureReal_groupPValue_le_floor hcomp hinv hT hα).trans
    ((div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg hα hN.le)))

private theorem isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Fubini expression for the product measure of a measurable subset of `Ω × ℝ` via sections. -/
private theorem measureReal_prod_eq_integral_section {μ : Measure Ω} {ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {E : Set (Ω × ℝ)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ ω, ν.real (Prod.mk ω ⁻¹' E) ∂μ ∧
      Integrable (fun ω ↦ ν.real (Prod.mk ω ⁻¹' E)) μ := by
  have hEint : Integrable (E.indicator (1 : Ω × ℝ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hsec : ∀ ω, ν.real (Prod.mk ω ⁻¹' E) = ∫ u, E.indicator (1 : Ω × ℝ → ℝ) (ω, u) ∂ν :=
    fun ω ↦ by
      rw [← integral_indicator_one (hE.preimage measurable_prodMk_left)]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by classical simp [Set.indicator_apply])
  refine ⟨?_, by simpa only [← hsec] using hEint.integral_prod_left⟩
  rw [← integral_indicator_one hE, integral_prod _ hEint]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (hsec ω).symm)

/-- Exact uniformity of `randomizedGroupPValue` for a measurable test statistic. -/
private theorem measureReal_randomizedGroupPValue_eq_of_measurable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : Measurable T) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : Ω × ℝ | randomizedGroupPValue act T p.fst p.snd ≤ α} = α := by
  have := isProbabilityMeasure_volume_restrict_Icc
  set U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  set E : Set (Ω × ℝ) := {p | randomizedGroupPValue act T p.fst p.snd ≤ α}
  have hE : MeasurableSet E := measurableSet_le
    (measurable_uncurry_randomizedGroupPValue (fun g ↦ (hinv g).measurable) hT) measurable_const
  obtain ⟨hprod, hFint⟩ := measureReal_prod_eq_integral_section (μ := μ) (ν := U) hE
  set F : Ω → ℝ := fun ω ↦ U.real (Prod.mk ω ⁻¹' E)
  calc
    (μ.prod U).real E = ∫ ω, (Fintype.card G : ℝ)⁻¹ * ∑ h : G, F (act h ω) ∂μ := by
      rw [hprod, integral_eq_avg_act hinv hFint]
    _ = ∫ _ω, α ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hterm : ∀ h : G, F (act h ω) = U.real {u : ℝ |
          (((Finset.univ.filter fun k : G ↦ T (act h ω) < T (act k ω)).card : ℝ) +
            u * ((Finset.univ.filter fun k : G ↦ T (act k ω) = T (act h ω)).card : ℝ)) /
            Fintype.card G ≤ α} := fun h ↦ by
        dsimp only [F]; congr 1; ext u
        simp only [Set.mem_preimage, E, mem_ofPred_eq, randomizedGroupPValue_act hcomp T h ω u]
      simp_rw [hterm]; exact sum_volumeReal_randomizedRank_le (fun k ↦ T (act k ω)) hα
    _ = α := by simp

/-- **Exact uniformity of the randomized p-value** on `μ ⊗ Unif[0, 1]`. -/
theorem measureReal_randomizedGroupPValue_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {act : G → Ω → Ω} (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    (hinv : ∀ g : G, MeasurePreserving (act g) μ μ)
    {T : Ω → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : Ω × ℝ | randomizedGroupPValue act T p.fst p.snd ≤ α} = α := by
  have := isProbabilityMeasure_volume_restrict_Icc
  have hae : {p : Ω × ℝ | randomizedGroupPValue act T p.fst p.snd ≤ α} =ᵐ[
      μ.prod (volume.restrict (Icc (0 : ℝ) 1))]
      {p : Ω × ℝ | randomizedGroupPValue act (hT.mk T) p.fst p.snd ≤ α} := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_eq_mk_orbit hinv hT)] with p hp
    simp only [randomizedGroupPValue_def, hp.left, hp.right]
  rw [measureReal_congr hae]
  exact measureReal_randomizedGroupPValue_eq_of_measurable hcomp hinv hT.measurable_mk hα

/-- **Exact uniformity of the randomized p-value** for an independent pair `(Z, U)`. -/
theorem measureReal_randomizedGroupPValue_indep_eq {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω'} [IsProbabilityMeasure P] {act : G → Ω → Ω}
    (hcomp : ∀ h : G, ∃ e : G ≃ G, ∀ g ω, act g (act h ω) = act (e g) ω)
    {Z : Ω' → Ω} {U : Ω' → ℝ} (hZ : AEMeasurable Z P) (hU : AEMeasurable U P)
    (hindep : IndepFun Z U P) (hinv : ∀ g : G, MeasurePreserving (act g) (P.map Z) (P.map Z))
    (hUlaw : P.map U = volume.restrict (Icc (0 : ℝ) 1))
    {T : Ω → ℝ} (hT : AEMeasurable T (P.map Z)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {ω' | randomizedGroupPValue act T (Z ω') (U ω') ≤ α} = α := by
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have := isProbabilityMeasure_volume_restrict_Icc
  have hae : {ω' | randomizedGroupPValue act T (Z ω') (U ω') ≤ α} =ᵐ[P]
      (fun ω' ↦ (Z ω', U ω')) ⁻¹'
        {p : Ω × ℝ | randomizedGroupPValue act (hT.mk T) p.fst p.snd ≤ α} := by
    filter_upwards [ae_of_ae_map hZ (ae_eq_mk_orbit hinv hT)] with ω' ⟨hω, hact⟩
    simp only [Set.mem_preimage, mem_ofPred_eq, randomizedGroupPValue_def, hω, hact]
  have hmeas : MeasurableSet {p : Ω × ℝ | randomizedGroupPValue act (hT.mk T) p.fst p.snd ≤ α} :=
    measurableSet_le (measurable_uncurry_randomizedGroupPValue (fun g ↦ (hinv g).measurable)
      hT.measurable_mk) measurable_const
  rw [measureReal_congr hae, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable (hZ.prodMk hU) hmeas,
    hindep.map_prod_eq_prod_map_map hZ hU, hUlaw, ← Measure.real_def]
  exact measureReal_randomizedGroupPValue_eq_of_measurable hcomp hinv hT.measurable_mk hα

end GroupValidity

/-! ### Coordinate permutation tests -/

private theorem measurable_comp_perm {ι X : Type*} [MeasurableSpace X] (σ : Equiv.Perm ι) :
    Measurable (fun z : ι → X ↦ z ∘ σ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)

section PermutationPValue

variable {ι X : Type*} [Fintype ι] [DecidableEq ι]

/-- **Unrandomized permutation p-value** of `T : (ι → X) → ℝ` at `z : ι → X`. -/
def permutationPValue (T : (ι → X) → ℝ) (z : ι → X) : ℝ :=
  groupPValue (fun σ : Equiv.Perm ι ↦ fun w : ι → X ↦ w ∘ σ) T z

/-- Defining formula of `permutationPValue`. -/
theorem permutationPValue_def (T : (ι → X) → ℝ) (z : ι → X) : permutationPValue T z =
    ((Finset.univ.filter fun σ : Equiv.Perm ι ↦ T z ≤ T (z ∘ σ)).card : ℝ) /
      Fintype.card (Equiv.Perm ι) := (rfl)

/-- `permutationPValue` with `(Fintype.card ι)!` in the denominator. -/
theorem permutationPValue_eq_div_factorial (T : (ι → X) → ℝ) (z : ι → X) : permutationPValue T z =
    ((Finset.univ.filter fun σ : Equiv.Perm ι ↦ T z ≤ T (z ∘ σ)).card : ℝ) /
      (Fintype.card ι).factorial := by
  rw [permutationPValue_def, Fintype.card_perm]

/-- **Randomized permutation p-value** of `T : (ι → X) → ℝ` at `z : ι → X` with tie-breaker `u`. -/
def randomizedPermutationPValue (T : (ι → X) → ℝ) (z : ι → X) (u : ℝ) : ℝ :=
  randomizedGroupPValue (fun σ : Equiv.Perm ι ↦ fun w : ι → X ↦ w ∘ σ) T z u

/-- Defining formula of `randomizedPermutationPValue`. -/
theorem randomizedPermutationPValue_def (T : (ι → X) → ℝ) (z : ι → X) (u : ℝ) :
    randomizedPermutationPValue T z u =
      (((Finset.univ.filter fun σ : Equiv.Perm ι ↦ T z < T (z ∘ σ)).card : ℝ) +
        u * ((Finset.univ.filter fun σ : Equiv.Perm ι ↦ T (z ∘ σ) = T z).card : ℝ)) /
        Fintype.card (Equiv.Perm ι) := (rfl)

/-- The identity permutation always counts, so `permutationPValue` is at least `(|ι|!)⁻¹`. -/
theorem inv_factorial_le_permutationPValue (T : (ι → X) → ℝ) (z : ι → X) :
    ((Fintype.card ι).factorial : ℝ)⁻¹ ≤ permutationPValue T z := by
  rw [← Fintype.card_perm]; exact inv_card_le_groupPValue ⟨(1 : Equiv.Perm ι), rfl⟩ T

/-- `permutationPValue` is nonnegative. -/
theorem permutationPValue_nonneg (T : (ι → X) → ℝ) (z : ι → X) : 0 ≤ permutationPValue T z :=
  groupPValue_nonneg _ T z

/-- `permutationPValue` is at most `1`. -/
theorem permutationPValue_le_one (T : (ι → X) → ℝ) (z : ι → X) : permutationPValue T z ≤ 1 :=
  groupPValue_le_one _ T z

/-- For a constant statistic, `permutationPValue` equals `1`. -/
theorem permutationPValue_const (c : ℝ) (z : ι → X) : permutationPValue (fun _ : ι → X ↦ c) z = 1 :=
  groupPValue_const _ c z

/-- At `u = 1`, `randomizedPermutationPValue` equals `permutationPValue`. -/
theorem randomizedPermutationPValue_one (T : (ι → X) → ℝ) (z : ι → X) :
    randomizedPermutationPValue T z 1 = permutationPValue T z := randomizedGroupPValue_one _ T z

/-- For `u ∈ [0, 1]`, `randomizedPermutationPValue` takes values in `[0, 1]`. -/
theorem randomizedPermutationPValue_mem_Icc (T : (ι → X) → ℝ) (z : ι → X)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : randomizedPermutationPValue T z u ∈ Icc (0 : ℝ) 1 :=
  randomizedGroupPValue_mem_Icc _ T z hu

/-- For a constant statistic, `randomizedPermutationPValue` equals `u`. -/
theorem randomizedPermutationPValue_const (c : ℝ) (z : ι → X) (u : ℝ) :
    randomizedPermutationPValue (fun _ : ι → X ↦ c) z u = u := randomizedGroupPValue_const _ c z u

/-- `permutationPValue T` is measurable when `T` is measurable. -/
@[fun_prop]
theorem measurable_permutationPValue [MeasurableSpace X] {T : (ι → X) → ℝ} (hT : Measurable T) :
    Measurable (permutationPValue T) := measurable_groupPValue measurable_comp_perm hT

/-- `Function.uncurry (randomizedPermutationPValue T)` is measurable when `T` is measurable. -/
@[fun_prop]
theorem measurable_uncurry_randomizedPermutationPValue [MeasurableSpace X] {T : (ι → X) → ℝ}
    (hT : Measurable T) : Measurable (Function.uncurry (randomizedPermutationPValue T)) :=
  measurable_uncurry_randomizedGroupPValue measurable_comp_perm hT

/-- **Sharp discrete Hoeffding bound for permutation tests**. -/
theorem measureReal_permutationPValue_le_floor [MeasurableSpace X] {μ : Measure (ι → X)}
    [IsProbabilityMeasure μ] (hinv : ∀ σ : Equiv.Perm ι, μ.map (fun z ↦ z ∘ σ) = μ)
    {T : (ι → X) → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {z | permutationPValue T z ≤ α} ≤
      (⌊α * (Fintype.card ι).factorial⌋₊ : ℝ) / (Fintype.card ι).factorial := by
  rw [← Fintype.card_perm]
  exact measureReal_groupPValue_le_floor (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩)
    (fun σ ↦ ⟨measurable_comp_perm σ, hinv σ⟩) hT hα

/-- **Hoeffding's exact finite-sample validity for permutation tests**: under a
permutation-invariant probability law `μ`, `μ.real {z | permutationPValue T z ≤ α} ≤ α`. -/
theorem measureReal_permutationPValue_le [MeasurableSpace X] {μ : Measure (ι → X)}
    [IsProbabilityMeasure μ] (hinv : ∀ σ : Equiv.Perm ι, μ.map (fun z ↦ z ∘ σ) = μ)
    {T : (ι → X) → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : 0 ≤ α) :
    μ.real {z | permutationPValue T z ≤ α} ≤ α :=
  measureReal_groupPValue_le (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩)
    (fun σ ↦ ⟨measurable_comp_perm σ, hinv σ⟩) hT hα

/-- **Exact uniformity of the randomized permutation p-value** on `μ ⊗ Unif[0, 1]`. -/
theorem measureReal_randomizedPermutationPValue_eq [MeasurableSpace X] {μ : Measure (ι → X)}
    [IsProbabilityMeasure μ] (hinv : ∀ σ : Equiv.Perm ι, μ.map (fun z ↦ z ∘ σ) = μ)
    {T : (ι → X) → ℝ} (hT : AEMeasurable T μ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : (ι → X) × ℝ | randomizedPermutationPValue T p.fst p.snd ≤ α} = α :=
  measureReal_randomizedGroupPValue_eq (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩)
    (fun σ ↦ ⟨measurable_comp_perm σ, hinv σ⟩) hT hα

/-- **Exact uniformity of the randomized permutation p-value** for an independent pair `(Z, U)`. -/
theorem measureReal_randomizedPermutationPValue_indep_eq {Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ι → X} {U : Ω → ℝ} (hZ : AEMeasurable Z P) (hU : AEMeasurable U P)
    (hindep : IndepFun Z U P) (hinv : ∀ σ : Equiv.Perm ι, (P.map Z).map (fun z ↦ z ∘ σ) = P.map Z)
    (hUlaw : P.map U = volume.restrict (Icc (0 : ℝ) 1))
    {T : (ι → X) → ℝ} (hT : AEMeasurable T (P.map Z)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    P.real {ω | randomizedPermutationPValue T (Z ω) (U ω) ≤ α} = α :=
  measureReal_randomizedGroupPValue_indep_eq (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩) hZ hU
    hindep (fun σ ↦ ⟨measurable_comp_perm σ, hinv σ⟩) hUlaw hT hα

end PermutationPValue

/-! ### Applications: pooled i.i.d. samples and paired independence tests -/

/-- Permuting only the second coordinates of a sample of pairs `z : ι → X × Y`. -/
def permSnd {ι X Y : Type*} (σ : Equiv.Perm ι) (z : ι → X × Y) : ι → X × Y :=
  fun i ↦ ((z i).fst, (z (σ i)).snd)

/-- Defining formula of `permSnd`. -/
theorem permSnd_def {ι X Y : Type*} (σ : Equiv.Perm ι) (z : ι → X × Y) (i : ι) :
    permSnd σ z i = ((z i).fst, (z (σ i)).snd) := (rfl)

section Applications

variable {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]

/-- Coordinate permutations preserve an i.i.d. product measure `Measure.pi (fun _ : ι ↦ P)`. -/
theorem measurePreserving_pi_comp_perm (P : Measure X) [SigmaFinite P] (σ : Equiv.Perm ι) :
    MeasurePreserving (fun z : ι → X ↦ z ∘ σ)
      (Measure.pi fun _ : ι ↦ P) (Measure.pi fun _ : ι ↦ P) := by
  have h : (fun z : ι → X ↦ z ∘ σ) = MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) σ.symm := by
    ext z i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [h]; exact measurePreserving_piCongrLeft (fun _ : ι ↦ P) σ.symm

/-- **Pooled i.i.d. permutation test validity** (including two-sample tests on `Fin m ⊕ Fin n`). -/
theorem measureReal_pi_permutationPValue_le [DecidableEq ι] (P : Measure X) [IsProbabilityMeasure P]
    {T : (ι → X) → ℝ} (hT : AEMeasurable T (Measure.pi fun _ : ι ↦ P)) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : ι ↦ P).real {z | permutationPValue T z ≤ α} ≤ α :=
  measureReal_permutationPValue_le (fun σ ↦ (measurePreserving_pi_comp_perm P σ).map_eq) hT hα

/-- **Pooled i.i.d. randomized permutation test exactness**. -/
theorem measureReal_pi_randomizedPermutationPValue_eq [DecidableEq ι] (P : Measure X)
    [IsProbabilityMeasure P] {T : (ι → X) → ℝ} (hT : AEMeasurable T (Measure.pi fun _ : ι ↦ P))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ((Measure.pi fun _ : ι ↦ P).prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : (ι → X) × ℝ | randomizedPermutationPValue T p.fst p.snd ≤ α} = α :=
  measureReal_randomizedPermutationPValue_eq
    (fun σ ↦ (measurePreserving_pi_comp_perm P σ).map_eq) hT hα

/-- Permuting second coordinates preserves `Measure.pi (fun i ↦ (P i).prod Q)`. -/
theorem measurePreserving_pi_prod_permSnd [MeasurableSpace Y] (P : ι → Measure X) (Q : Measure Y)
    [∀ i, SigmaFinite (P i)] [SigmaFinite Q] (σ : Equiv.Perm ι) :
    MeasurePreserving (permSnd σ)
      (Measure.pi fun i : ι ↦ (P i).prod Q) (Measure.pi fun i : ι ↦ (P i).prod Q) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X Y ι
  have hcomp : permSnd σ = e.symm ∘ Prod.map id (fun y : ι → Y ↦ y ∘ σ) ∘ e := by ext z i <;> rfl
  rw [hcomp]
  have he := measurePreserving_arrowProdEquivProdArrow X Y ι P (fun _ ↦ Q)
  exact he.symm.comp (((MeasurePreserving.id (Measure.pi P)).prod
    (measurePreserving_pi_comp_perm Q σ)).comp he)

/-- **Paired independence permutation test validity** under `Measure.pi (fun i ↦ (P i).prod Q)`. -/
theorem measureReal_pi_prod_permSnd_groupPValue_le [DecidableEq ι] [MeasurableSpace Y]
    (P : ι → Measure X) (Q : Measure Y) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    {T : (ι → X × Y) → ℝ} (hT : AEMeasurable T (Measure.pi fun i : ι ↦ (P i).prod Q))
    {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun i : ι ↦ (P i).prod Q).real {z | groupPValue permSnd T z ≤ α} ≤ α :=
  measureReal_groupPValue_le (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩)
    (measurePreserving_pi_prod_permSnd P Q) hT hα

/-- **Paired independence randomized permutation test exactness**. -/
theorem measureReal_pi_prod_permSnd_randomizedGroupPValue_eq [DecidableEq ι] [MeasurableSpace Y]
    (P : ι → Measure X) (Q : Measure Y) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    {T : (ι → X × Y) → ℝ} (hT : AEMeasurable T (Measure.pi fun i : ι ↦ (P i).prod Q))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ((Measure.pi fun i : ι ↦ (P i).prod Q).prod (volume.restrict (Icc (0 : ℝ) 1))).real
      {p : (ι → X × Y) × ℝ | randomizedGroupPValue permSnd T p.fst p.snd ≤ α} = α :=
  measureReal_randomizedGroupPValue_eq (fun τ ↦ ⟨Equiv.mulLeft τ, fun _ _ ↦ rfl⟩)
    (measurePreserving_pi_prod_permSnd P Q) hT hα

end Applications

/-! ### Two-observation formulas, Bernoulli tie example, and sharpness -/

private theorem one_ne_swap_finTwo : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
  intro h; have := Equiv.Perm.congr_fun h 0; simp at this

private theorem univ_perm_finTwo :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [Finset.card_pair one_ne_swap_finTwo, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- For `N = 2`, `T(z) = z 0 - z 1`, and `z 1 < z 0`, `permutationPValue T z = 1 / 2`. -/
theorem permutationPValue_finTwo_sub_of_gt {z : Fin 2 → ℝ} (hz : z 1 < z 0) :
    permutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) z = 1 / 2 := by
  rw [permutationPValue_eq_div_factorial, Fintype.card_fin, univ_perm_finTwo]
  have hnot : ¬ (z 0 - z 1 ≤ z 1 - z 0) := by linarith
  simp only [Finset.filter_insert, Finset.filter_singleton, Function.comp_apply,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, le_refl, ↓reduceIte,
    hnot, Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty, zero_add,
    Nat.cast_one, Nat.factorial_two, Nat.cast_ofNat]

/-- For `N = 2`, `T(z) = z 0 - z 1`, and `z 0 ≤ z 1`, `permutationPValue T z = 1`. -/
theorem permutationPValue_finTwo_sub_of_le {z : Fin 2 → ℝ} (hz : z 0 ≤ z 1) :
    permutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) z = 1 := by
  rw [permutationPValue_eq_div_factorial, Fintype.card_fin, univ_perm_finTwo]
  have hle : z 0 - z 1 ≤ z 1 - z 0 := by linarith
  simp only [Finset.filter_insert, Finset.filter_singleton, Function.comp_apply,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, le_refl, ↓reduceIte,
    hle, Finset.card_pair one_ne_swap_finTwo, Nat.factorial_two, Nat.cast_ofNat]; norm_num

/-- For `N = 2`, `T(z) = z 0 - z 1`, and `z 1 < z 0`,
`randomizedPermutationPValue T z u = u / 2`. -/
theorem randomizedPermutationPValue_finTwo_sub_of_gt {z : Fin 2 → ℝ} (hz : z 1 < z 0) (u : ℝ) :
    randomizedPermutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) z u = u / 2 := by
  rw [randomizedPermutationPValue_def, Fintype.card_perm, Fintype.card_fin, univ_perm_finTwo]
  have h1 : ¬ (z 0 - z 1 < z 1 - z 0) := by linarith
  have h2 : z 1 - z 0 ≠ z 0 - z 1 := by linarith
  simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]

/-- For `N = 2`, `T(z) = z 0 - z 1`, and `z 0 < z 1`,
`randomizedPermutationPValue T z u = (1 + u) / 2`. -/
theorem randomizedPermutationPValue_finTwo_sub_of_lt {z : Fin 2 → ℝ} (hz : z 0 < z 1) (u : ℝ) :
    randomizedPermutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) z u = (1 + u) / 2 := by
  rw [randomizedPermutationPValue_def, Fintype.card_perm, Fintype.card_fin, univ_perm_finTwo]
  have h1 : z 0 - z 1 < z 1 - z 0 := by linarith
  have h2 : z 1 - z 0 ≠ z 0 - z 1 := by linarith
  simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]

/-- For `N = 2`, `T(z) = z 0 - z 1`, and `z 0 = z 1`, `randomizedPermutationPValue T z u = u`. -/
theorem randomizedPermutationPValue_finTwo_sub_of_eq {z : Fin 2 → ℝ} (hz : z 0 = z 1) (u : ℝ) :
    randomizedPermutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) z u = u := by
  rw [randomizedPermutationPValue_def, Fintype.card_perm, Fintype.card_fin, univ_perm_finTwo]
  have h2 : z 1 - z 0 = z 0 - z 1 := by linarith
  simp only [Finset.filter_insert, Finset.filter_singleton, Function.comp_apply,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, h2, lt_self_iff_false,
    ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_add,
    Finset.card_pair one_ne_swap_finTwo, Nat.cast_ofNat, Nat.factorial_two]; ring

/-- Concrete tie example: for two i.i.d. fair Bernoulli observations in `{0, 1}` and
`T(z) = z 0 - z 1`, ties occur with probability `1/2`, making the unrandomized rejection
probability at level `1/2` equal `1/4 < 1/2`, while the randomized p-value achieves `1/2`. -/
example :
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let T : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 - z 1
    (Measure.pi fun _ : Fin 2 ↦ P).real {z | permutationPValue T z ≤ 1 / 2} = 1 / 4 ∧
      ((Measure.pi fun _ : Fin 2 ↦ P).prod (volume.restrict (Icc (0 : ℝ) 1))).real
        {p : (Fin 2 → ℝ) × ℝ | randomizedPermutationPValue T p.fst p.snd ≤ 1 / 2} = 1 / 2 := by
  intro P T
  have : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, one_div]; exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨?_, measureReal_pi_randomizedPermutationPValue_eq P
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).aemeasurable (by norm_num)⟩
  have hset : {z : Fin 2 → ℝ | permutationPValue T z ≤ 1 / 2} =
      MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.snd < p.fst} := by
    ext z; simp only [mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply]
    by_cases h : z 1 < z 0
    · rw [show permutationPValue T z = 1 / 2 from permutationPValue_finTwo_sub_of_gt h]; simp [h]
    · push Not at h
      rw [show permutationPValue T z = 1 from permutationPValue_finTwo_sub_of_le h]
      simp only [not_lt.mpr h, iff_false, not_le]; norm_num
  rw [hset, Measure.real_def, (measurePreserving_finTwoArrow (μ := P)).measure_preimage
      (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet,
    Measure.prod_apply (measurableSet_lt measurable_snd measurable_fst)]
  simp only [P, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
  rw [show Prod.mk (0 : ℝ) ⁻¹' {p : ℝ × ℝ | p.snd < p.fst} = Iio 0 from rfl,
    show Prod.mk (1 : ℝ) ⁻¹' {p : ℝ × ℝ | p.snd < p.fst} = Iio 1 from rfl,
    Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
    Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio]
  norm_num

/-- Sharpness of permutation invariance: for the non-exchangeable Dirac mass at `![1, 0]` and
`T(z) = z 0 - z 1`, `permutationPValue T z = 1 / 2` a.s., so `P(p ≤ 1 / 2) = 1 > 1 / 2`. -/
example :
    let μ : Measure (Fin 2 → ℝ) := Measure.dirac ![(1 : ℝ), 0]
    let T : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 - z 1
    μ.real {z | permutationPValue T z ≤ 1 / 2} = 1 := by
  intro μ T
  have hmem : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ {z | permutationPValue T z ≤ 1 / 2} := by
    change permutationPValue (fun w : Fin 2 → ℝ ↦ w 0 - w 1) ![(1 : ℝ), 0] ≤ 1 / 2
    rw [permutationPValue_finTwo_sub_of_gt (by norm_num)]
  have hmeas : MeasurableSet {z | permutationPValue T z ≤ 1 / 2} :=
    measurableSet_le (measurable_permutationPValue
      ((measurable_pi_apply 0).sub (measurable_pi_apply 1))) measurable_const
  rw [Measure.real_def, show μ = Measure.dirac ![(1 : ℝ), 0] from rfl,
    Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]

end TauCeti

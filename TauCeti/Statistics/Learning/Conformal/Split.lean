/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Exchangeability.Family
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Split conformal prediction

For calibration scores `s : Fin n → ℝ`, the conformal threshold `S_(k)` is the `k`-th smallest
score, with `S_(0) = -∞` and `S_(k) = +∞` for `k > n`. If the calibration scores and a test score
`S₀, …, Sₙ` form an exchangeable family, the test score `Sₙ` is at most the threshold of rank `k`
of the calibration scores with probability at least `k / (n + 1)`, for `k ≤ n + 1`, and exactly
`k / (n + 1)` if the scores are almost surely distinct. At `k = ⌈(n + 1)(1 - α)⌉` this is the
coverage guarantee of split conformal prediction (Vovk, Gammerman and Shafer, *Algorithmic
learning in a random world*, 2005; Lei, G'Sell, Rinaldo, Tibshirani and Wasserman,
*Distribution-free predictive inference for regression*, 2018).

The test score is at most `S_(k)` exactly when fewer than `k` calibration scores lie strictly
below it, that is, when its strict rank among all `n + 1` scores is below `k`. By exchangeability
every position has the same probability of strict rank below `k`, so `n + 1` times the coverage
is the expected number of positions of strict rank below `k`. That number is at least `k`, ties
only lowering strict ranks, and exactly `k` for distinct scores.

## Main definitions

* `TauCeti.conformalThreshold s k`: the conformal threshold `S_(k)` in `EReal`.

## Main results

* `TauCeti.coe_le_conformalThreshold_iff`: `x ≤ S_(k)` iff fewer than `k` scores are below `x`.
* `TauCeti.div_le_measureReal_le_conformalThreshold`: coverage at least `k / (n + 1)`.
* `TauCeti.measureReal_le_conformalThreshold_eq_div`: coverage exactly `k / (n + 1)` for almost
  surely distinct scores.
* `TauCeti.splitConformal_coverage`: coverage between `1 - α` and `1 - α + 1 / (n + 1)` at
  `k = ⌈(n + 1)(1 - α)⌉`.

The rank argument is adapted from `CKSD/Learning/Generalization/Conformal.lean` in the lean-CKSD
project, https://github.com/bjbraams/lean-CKSD.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

/-- The **conformal threshold** `S_(k)`: the `k`-th smallest of the calibration scores `s`, with
`S_(0) = -∞` and `S_(k) = +∞` for `k > n`. -/
def conformalThreshold {n : ℕ} (s : Fin n → ℝ) (k : ℕ) : EReal :=
  if h : k = 0 then ⊥ else
    if hk : k ≤ n then ((orderStatistic ⟨k - 1, by omega⟩ s : ℝ) : EReal) else ⊤

@[simp]
theorem conformalThreshold_zero {n : ℕ} (s : Fin n → ℝ) : conformalThreshold s 0 = ⊥ := by
  simp [conformalThreshold]

theorem conformalThreshold_of_lt {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk : n < k) :
    conformalThreshold s k = ⊤ := by
  unfold conformalThreshold
  split_ifs <;> first | rfl | omega

theorem conformalThreshold_of_le {n : ℕ} (s : Fin n → ℝ) {k : ℕ} (hk0 : k ≠ 0) (hk : k ≤ n) :
    conformalThreshold s k = ((orderStatistic ⟨k - 1, by omega⟩ s : ℝ) : EReal) := by
  unfold conformalThreshold
  split_ifs <;> first | rfl | omega

/-- A real number `x` is at most the conformal threshold `S_(k)` exactly when fewer than `k` of the
scores lie strictly below `x`. -/
theorem coe_le_conformalThreshold_iff {n : ℕ} (s : Fin n → ℝ) (k : ℕ) (x : ℝ) :
    (x : EReal) ≤ conformalThreshold s k ↔ #{i | s i < x} < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases le_or_gt k n with hk | hk
  · rw [conformalThreshold_of_le s hk0.ne' hk, EReal.coe_le_coe_iff, ← not_lt,
      orderStatistic_lt_iff]
    change ¬k - 1 < _ ↔ _
    omega
  · rw [conformalThreshold_of_lt s hk]
    simp only [le_top, true_iff]
    exact (card_le_univ _).trans_lt (by simpa using hk)

/-- The strict rank of a coordinate: the number of coordinates with a strictly smaller value. -/
private def strictRank {m : ℕ} (v : Fin m → ℝ) (i : Fin m) : ℕ :=
  #{j | v j < v i}

/-- At least `k` coordinates have strict rank below `k`, whatever the ties. -/
private theorem le_card_strictRank_lt {m : ℕ} (v : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    k ≤ #{i | strictRank v i < k} := by
  set T := ({i | strictRank v i < k} : Finset (Fin m))
  by_contra hlt
  push Not at hlt
  have hne : (Finset.univ \ T).Nonempty := by
    rw [← card_pos, card_univ_sdiff, Fintype.card_fin]
    omega
  obtain ⟨a, ha, hamin⟩ := (Finset.univ \ T).exists_min_image v hne
  have haT : ¬strictRank v a < k := by simpa [T] using (mem_sdiff.mp ha).2
  have hsub : ({j | v j < v a} : Finset (Fin m)) ⊆ T := by
    intro j hj
    by_contra hjT
    have := hamin j (mem_sdiff.mpr ⟨mem_univ _, hjT⟩)
    simp only [mem_filter, mem_univ, true_and] at hj
    linarith
  have := card_le_card hsub
  unfold strictRank at haT
  omega

/-- For distinct coordinates exactly `k` coordinates have strict rank below `k`. -/
private theorem card_strictRank_lt_of_injective {m : ℕ} (v : Fin m → ℝ)
    (hv : Function.Injective v) {k : ℕ} (hk : k ≤ m) : #{i | strictRank v i < k} = k := by
  have hmono (i i' : Fin m) (h : v i < v i') : strictRank v i < strictRank v i' := by
    refine card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [mem_filter_univ] at hj ⊢
      exact hj.trans h
    · have := hsub (show i ∈ ({j | v j < v i'} : Finset (Fin m)) by simpa using h)
      simp at this
  have hlt (i : Fin m) : strictRank v i < m :=
    (card_lt_card ⟨subset_univ _, fun h ↦ by simpa using h (mem_univ i)⟩).trans_eq (by simp)
  let f : Fin m → Fin m := fun i ↦ ⟨strictRank v i, hlt i⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.mp fun i i' h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (hv.ne hne) with hl | hl
    · exact (hmono _ _ hl).ne (congrArg Fin.val h)
    · exact (hmono _ _ hl).ne' (congrArg Fin.val h)
  have e : ({i | strictRank v i < k} : Finset (Fin m)) =
      ({r | (r : ℕ) < k} : Finset (Fin m)).map (Equiv.ofBijective f hf).symm.toEmbedding := by
    ext i
    simp [f]
  rw [e, card_map, Fin.card_filter_val_lt, min_eq_right hk]

/-- Swapping two coordinates transports the strict rank. -/
private theorem strictRank_comp_swap {m : ℕ} (v : Fin m → ℝ) (i l : Fin m) :
    strictRank (fun j ↦ v (Equiv.swap i l j)) l = strictRank v i := by
  unfold strictRank
  simp only [Equiv.swap_apply_right]
  exact card_bij (fun j _ ↦ Equiv.swap i l j) (by simp)
    (fun a _ b _ h ↦ (Equiv.swap i l).injective h)
    (fun b hb ↦ ⟨Equiv.swap i l b, by simpa using hb, by simp⟩)

/-- The events `{strict rank of coordinate i < k}` are measurable. -/
private theorem measurableSet_strictRank_lt {m : ℕ} (i : Fin m) (k : ℕ) :
    MeasurableSet {v : Fin m → ℝ | strictRank v i < k} := by
  have hm : Measurable fun v : Fin m → ℝ ↦ (strictRank v i : ℝ) := by
    have e : (fun v : Fin m → ℝ ↦ (strictRank v i : ℝ)) =
        fun v ↦ ∑ j, if v j < v i then (1 : ℝ) else 0 := by
      funext v
      rw [strictRank, natCast_card_filter]
    rw [e]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)) measurable_const
      measurable_const
  convert hm (measurableSet_Iio (a := (k : ℝ))) using 1
  ext v
  simp

variable {Ω : Type*}

/-- The test score is at most the conformal threshold of rank `k` exactly when its strict rank
among all `n + 1` scores is below `k`. -/
private theorem setOf_le_conformalThreshold_eq {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (k : ℕ) :
    {ω | (S (Fin.last n) ω : EReal) ≤ conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) k} =
      {ω | strictRank (fun j ↦ S j ω) (Fin.last n) < k} := by
  ext ω
  simp only [Set.mem_ofPred_eq, coe_le_conformalThreshold_iff, strictRank]
  have e : ({j | S j ω < S (Fin.last n) ω} : Finset (Fin (n + 1))) =
      ({i | S i.castSucc ω < S (Fin.last n) ω} : Finset (Fin n)).map Fin.castSuccEmb := by
    ext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [e, card_map]

variable [MeasurableSpace Ω]

/-- Under exchangeability, `n + 1` times the coverage is the expected number of positions of
strict rank below `k`. -/
private theorem natCast_add_one_mul_measureReal_le_conformalThreshold (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hex : Probability.ExchangeableFamily μ S) (k : ℕ) :
    (n + 1) * μ.real {ω | (S (Fin.last n) ω : EReal) ≤
        conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) k} =
      ∫ ω, (#{i | strictRank (fun j ↦ S j ω) i < k} : ℝ) ∂μ := by
  rw [setOf_le_conformalThreshold_eq]
  set V : Ω → Fin (n + 1) → ℝ := fun ω i ↦ S i ω
  have hV : Measurable V := measurable_pi_iff.mpr hS
  set A : Fin (n + 1) → Set Ω := fun i ↦ V ⁻¹' {v | strictRank v i < k}
  have hAm (i : Fin (n + 1)) : MeasurableSet (A i) := hV (measurableSet_strictRank_lt i k)
  have hAeq (i : Fin (n + 1)) : μ.real (A i) = μ.real (A (Fin.last n)) := by
    set σ := Equiv.swap i (Fin.last n)
    have hW : Measurable fun ω (j : Fin (n + 1)) ↦ S (σ j) ω :=
      measurable_pi_iff.mpr fun j ↦ hS (σ j)
    have hmap := congrArg (fun ν : Measure (Fin (n + 1) → ℝ) ↦
      ν.real {v | strictRank v (Fin.last n) < k})
      (hex.blockLaw_eq σ id σ.injective Function.injective_id)
    simp only [Probability.blockLaw_def, id_eq] at hmap
    rw [map_measureReal_apply hW (measurableSet_strictRank_lt _ k),
      map_measureReal_apply hV (measurableSet_strictRank_lt _ k)] at hmap
    rw [← hmap]
    congr 1
    ext ω
    simp only [A, V, Set.mem_preimage, Set.mem_ofPred_eq, σ]
    rw [← strictRank_comp_swap (fun j ↦ S j ω) i (Fin.last n)]
  have hsum : ∑ i, μ.real (A i) = ∫ ω, ∑ i, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hAm i)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_indicator_const _ (hAm i), smul_eq_mul, mul_one]
  have hcount (ω : Ω) : ∑ i, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
      (#{i | strictRank (V ω) i < k} : ℝ) := by
    rw [natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator, A]
  have hsumA : ∑ i, μ.real (A i) = (n + 1) * μ.real (A (Fin.last n)) := by
    simp only [hAeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hA : {ω | strictRank (fun j ↦ S j ω) (Fin.last n) < k} = A (Fin.last n) := rfl
  rw [hA, ← hsumA, hsum]
  exact integral_congr_ae (ae_of_all _ hcount)

/-- **Conformal coverage.** For an exchangeable family of measurable scores `S₀, …, Sₙ` and
`k ≤ n + 1`, the test score `Sₙ` is at most the conformal threshold of rank `k` of the
calibration scores `S₀, …, Sₙ₋₁` with probability at least `k / (n + 1)`. -/
theorem div_le_measureReal_le_conformalThreshold (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hex : Probability.ExchangeableFamily μ S) {k : ℕ} (hk : k ≤ n + 1) :
    (k : ℝ) / (n + 1) ≤ μ.real {ω | (S (Fin.last n) ω : EReal) ≤
      conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) k} := by
  rw [div_le_iff₀' (by positivity),
    natCast_add_one_mul_measureReal_le_conformalThreshold μ S hS hex k]
  have hm : Measurable fun ω ↦ (#{i | strictRank (fun j ↦ S j ω) i < k} : ℝ) := by
    simp_rw [natCast_card_filter]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      ((measurable_pi_iff.mpr hS) (measurableSet_strictRank_lt i k)) measurable_const
      measurable_const
  have hb (ω : Ω) : (#{i | strictRank (fun j ↦ S j ω) i < k} : ℝ) ∈ Set.Icc 0 ((n : ℝ) + 1) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast (card_filter_le _ _).trans (by simp)⟩
  calc (k : ℝ) = ∫ _ω, (k : ℝ) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _)
        (Integrable.of_mem_Icc 0 ((n : ℝ) + 1) hm.aemeasurable (ae_of_all _ hb))
        fun ω ↦ by exact_mod_cast le_card_strictRank_lt _ hk

/-- **Conformal coverage for distinct scores.** If moreover the scores are almost surely
distinct, the coverage probability is exactly `k / (n + 1)`. -/
theorem measureReal_le_conformalThreshold_eq_div (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hex : Probability.ExchangeableFamily μ S) {k : ℕ} (hk : k ≤ n + 1)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun i ↦ S i ω) :
    μ.real {ω | (S (Fin.last n) ω : EReal) ≤
      conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) k} = (k : ℝ) / (n + 1) := by
  rw [eq_div_iff (by positivity), mul_comm,
    natCast_add_one_mul_measureReal_le_conformalThreshold μ S hS hex k]
  calc _ = ∫ _ω, (k : ℝ) ∂μ := integral_congr_ae (hinj.mono fun ω hω ↦ by
          dsimp only
          exact_mod_cast card_strictRank_lt_of_injective _ hω hk)
    _ = k := by simp

/-- **Split conformal prediction.** For an exchangeable family of measurable scores
`S₀, …, Sₙ` and `0 ≤ α ≤ 1`, the test score `Sₙ` is at most the conformal threshold of rank
`⌈(n + 1)(1 - α)⌉` of the calibration scores with probability at least `1 - α`, and at most
`1 - α + 1 / (n + 1)` when the scores are almost surely distinct. -/
theorem splitConformal_coverage (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (S : Fin (n + 1) → Ω → ℝ) (hS : ∀ i, Measurable (S i))
    (hex : Probability.ExchangeableFamily μ S) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | (S (Fin.last n) ω : EReal) ≤
        conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) ⌈(n + 1 : ℝ) * (1 - α)⌉₊} ∧
      ((∀ᵐ ω ∂μ, Function.Injective fun i ↦ S i ω) →
        μ.real {ω | (S (Fin.last n) ω : EReal) ≤
          conformalThreshold (fun i : Fin n ↦ S i.castSucc ω) ⌈(n + 1 : ℝ) * (1 - α)⌉₊} ≤
            1 - α + 1 / (n + 1)) := by
  set k := ⌈(n + 1 : ℝ) * (1 - α)⌉₊
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hx0 : 0 ≤ (n + 1 : ℝ) * (1 - α) := mul_nonneg hn.le (by linarith)
  have hk : k ≤ n + 1 := Nat.ceil_le.2 (by push_cast; nlinarith)
  have hkge : (n + 1 : ℝ) * (1 - α) ≤ k := Nat.le_ceil _
  have hklt : (k : ℝ) < (n + 1 : ℝ) * (1 - α) + 1 := Nat.ceil_lt_add_one hx0
  refine ⟨le_trans ?_ (div_le_measureReal_le_conformalThreshold μ S hS hex hk), fun hinj ↦ ?_⟩
  · rw [le_div_iff₀ hn]
    linarith
  · rw [measureReal_le_conformalThreshold_eq_div μ S hS hex hk hinj, div_le_iff₀ hn,
      add_mul, div_mul_cancel₀ _ hn.ne']
    linarith

end TauCeti

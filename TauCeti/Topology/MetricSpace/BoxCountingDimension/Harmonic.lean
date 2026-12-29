/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimension of harmonic and power-decay sequences

For every real exponent `p > 0`, the sequence `{(n + 1) ^ (-p) | n : ℕ}` in `ℝ`, and hence also
its compact closure `{0} ∪ {(n + 1) ^ (-p) | n : ℕ}`, has lower and upper box-counting dimension
`(p + 1)⁻¹`. The first `N` points, where `N ≈ (p / (2 ε)) ^ (p + 1)⁻¹`, are pairwise separated
by more than `2 ε` because consecutive gaps satisfy
`p * (k + 2) ^ (-(p + 1)) < (k + 1) ^ (-p) - (k + 2) ^ (-p)`. Conversely, taking
`N ≈ ε ^ (-(p + 1)⁻¹)` separates the sequence into `N` initial points and a tail contained in
`[0, (N + 1) ^ (-p)]`, which is covered by `O(ε ^ (-(p + 1)⁻¹))` balls of radius `ε`.

Specializing to `p = 1` shows that the compact countable set `{0} ∪ {1 / (n + 1) | n : ℕ}` has
both box-counting dimensions equal to `1 / 2`, whereas its Hausdorff dimension is `0` by
countability. Consequently, the inequality `dimH A ≤ lowerBoxDim A` can be strict even for a
countable compact subset of `ℝ`, and neither box-counting dimension is countably stable.

## Main results

* `TauCeti.lowerBoxDim_range_add_one_rpow_neg` and `TauCeti.upperBoxDim_range_add_one_rpow_neg`:
  for `p > 0`, the set `range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)` has both box-counting dimensions
  equal to `(ENNReal.ofReal (p + 1))⁻¹`.
* `TauCeti.lowerBoxDim_harmonic` and `TauCeti.upperBoxDim_harmonic`: the harmonic set
  `insert 0 (range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)` has lower and upper box-counting dimension
  `2⁻¹`.
* `TauCeti.exists_isCompact_countable_dimH_lt_lowerBoxDim`: there exists a countable compact
  subset of `ℝ` with `dimH K < lowerBoxDim K`.
* `TauCeti.not_lowerBoxDim_iUnion_eq_iSup` and `TauCeti.not_upperBoxDim_iUnion_eq_iSup`: neither
  box-counting dimension is countably stable.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, Examples 1.1.4 and 1.2.7.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

private theorem strictAnti_add_one_rpow_neg {p : ℝ} (hp : 0 < p) :
    StrictAnti fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p) := fun _ _ hij ↦
  Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
    (neg_lt_zero.2 hp)

/-- Consecutive terms of `n ↦ (n + 1) ^ (-p)` satisfy the strict gap lower bound
`p * (k + 2) ^ (-(p + 1)) < (k + 1) ^ (-p) - (k + 2) ^ (-p)` for `p > 0`. -/
private theorem mul_rpow_lt_sub_add_one_rpow_neg {p : ℝ} (hp : 0 < p) (k : ℕ) :
    p * ((k : ℝ) + 2) ^ (-(p + 1)) < ((k : ℝ) + 1) ^ (-p) - ((k : ℝ) + 2) ^ (-p) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set u : ℝ := ((k : ℝ) + 2)⁻¹ with hu_def
  have hu : 0 < u := inv_pos.2 hk2
  have h1u : 1 - u = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    rw [hu_def]
    field_simp
    ring
  have hexp_le : Real.exp (p * u) ≤ (1 - u) ^ (-p) := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    calc Real.exp (p * u)
        = (Real.exp (-u)) ^ (-p) := by rw [← Real.exp_mul]; ring_nf
      _ ≤ (1 - u) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by rw [h1u]; positivity) h1 (by linarith)
  have hlt : 1 + p * u < (1 - u) ^ (-p) := by
    linarith [Real.add_one_lt_exp (mul_pos hp hu).ne', hexp_le]
  have hmul := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hk2 (-p))
  rw [h1u, Real.div_rpow hk1.le hk2.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk2 (-p)).ne',
    add_mul, one_mul, mul_assoc] at hmul
  have hu_mul : u * ((k : ℝ) + 2) ^ (-p) = ((k : ℝ) + 2) ^ (-(p + 1)) := by
    rw [hu_def, ← Real.rpow_neg_one, ← Real.rpow_add hk2]
    ring_nf
  rw [hu_mul] at hmul
  linarith

/-- The first `⌊(p / (2 * ε)) ^ (p + 1)⁻¹⌋₊` terms of `n ↦ (n + 1) ^ (-p)` are pairwise
`(2 * ε)`-separated. -/
private theorem isSeparated_image_range_add_one_rpow_neg {p : ℝ} (hp : 0 < p) {ε : ℝ≥0}
    (hε : 0 < ε) :
    IsSeparated (2 * ε) ((fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) ''
      (Finset.range ⌊(p / (2 * (ε : ℝ))) ^ (p + 1)⁻¹⌋₊ : Set ℕ)) := by
  set N : ℕ := ⌊(p / (2 * (ε : ℝ))) ^ (p + 1)⁻¹⌋₊
  have hp1 : 0 < p + 1 := by linarith
  have hanti := strictAnti_add_one_rpow_neg hp
  have hlt_dist {i j : ℕ} (hij : i < j) (hj : j < N) :
      2 * (ε : ℝ) < dist (((i : ℝ) + 1) ^ (-p)) (((j : ℝ) + 1) ^ (-p)) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    have hi2N : (i : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ N)
    have hpow : (N : ℝ) ^ (p + 1) ≤ p / (2 * (ε : ℝ)) :=
      calc (N : ℝ) ^ (p + 1)
          ≤ ((p / (2 * (ε : ℝ))) ^ (p + 1)⁻¹) ^ (p + 1) :=
            Real.rpow_le_rpow hNpos.le (Nat.floor_le (by positivity)) hp1.le
        _ = p / (2 * (ε : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
    have h2ε : 2 * (ε : ℝ) ≤ p * (N : ℝ) ^ (-(p + 1)) := by
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))).1 hpow
      linarith
    have hmono : p * (N : ℝ) ^ (-(p + 1)) ≤ p * ((i : ℝ) + 2) ^ (-(p + 1)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hi2N (by linarith)) hp.le
    have hstep := mul_rpow_lt_sub_add_one_rpow_neg hp i
    have htail : ((i + 1 : ℕ) + 1 : ℝ) ^ (-p) = ((i : ℝ) + 2) ^ (-p) := by push_cast; ring_nf
    have hja : ((j : ℝ) + 1) ^ (-p) ≤ ((i : ℝ) + 2) ^ (-p) := by
      rw [← htail]
      exact hanti.antitone (Nat.succ_le_of_lt hij)
    have hdist : dist (((i : ℝ) + 1) ^ (-p)) (((j : ℝ) + 1) ^ (-p)) =
        ((i : ℝ) + 1) ^ (-p) - ((j : ℝ) + 1) ^ (-p) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hanti hij))]
    linarith
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
  have hreal : 2 * (ε : ℝ) < dist (((i : ℝ) + 1) ^ (-p)) (((j : ℝ) + 1) ^ (-p)) := by
    rcases lt_or_gt_of_ne (fun h : i = j ↦
      hne (congrArg (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) h)) with hij | hji
    · exact hlt_dist hij (Finset.mem_range.1 hj)
    · rw [dist_comm]
      exact hlt_dist hji (Finset.mem_range.1 hi)
  have h2 : (2 * ε : ℝ≥0∞) = ENNReal.ofReal (2 * (ε : ℝ)) := by
    simp [ENNReal.ofReal_mul]
  rw [edist_dist, h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (dist_pos.2 hne)).2 hreal

/-- Lower bound on the lower box-counting dimension of `{(n + 1) ^ (-p) | n : ℕ}`. -/
private theorem le_lowerBoxDim_range_add_one_rpow_neg {p : ℝ} (hp : 0 < p) :
    (ENNReal.ofReal (p + 1))⁻¹ ≤ lowerBoxDim (range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
  have hp1 : 0 < p + 1 := by linarith
  set q : ℝ≥0 := ⟨(p + 1)⁻¹, by positivity⟩
  have hq : (ENNReal.ofReal (p + 1))⁻¹ = (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hq]
  set c : ℝ≥0∞ := ENNReal.ofReal (2⁻¹ * (p / 2) ^ (q : ℝ)) with hc_def
  refine le_lowerBoxDim_of_eventually_mul_le (c := c) (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
  set ε₀ : ℝ≥0 := ⟨p / (2 * 2 ^ (p + 1)), by positivity⟩
  have hε₀ : 0 < ε₀ := by
    rw [← NNReal.coe_pos]
    exact div_pos hp (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε0, hε⟩
  set N : ℕ := ⌊(p / (2 * (ε : ℝ))) ^ (q : ℝ)⌋₊
  have hgt2 : (2 : ℝ) < (p / (2 * (ε : ℝ))) ^ (q : ℝ) := by
    have hdiv : 2 ^ (p + 1) < p / (2 * (ε : ℝ)) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))]
      have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * 2 ^ (p + 1))).1
        (NNReal.coe_lt_coe.2 hε)
      linarith
    calc (2 : ℝ) = (2 ^ (p + 1)) ^ (p + 1)⁻¹ := by
          rw [← Real.rpow_mul two_pos.le, mul_inv_cancel₀ hp1.ne', Real.rpow_one]
      _ < (p / (2 * (ε : ℝ))) ^ (q : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hdiv (inv_pos.2 hp1)
  have hNge : 2⁻¹ * (p / (2 * (ε : ℝ))) ^ (q : ℝ) ≤ (N : ℝ) := by
    linarith [Nat.sub_one_lt_floor ((p / (2 * (ε : ℝ))) ^ (q : ℝ))]
  have hcard : ((fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) '' (Finset.range N : Set ℕ)).encard = N := by
    rw [(strictAnti_add_one_rpow_neg hp).injective.encard_image,
      Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  have hN_le : (N : ℝ≥0∞) ≤ coveringNumber ε (range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) := by
    rw [← ENat.toENNReal_coe, ← hcard]
    exact ENat.toENNReal_le.2 <|
      ((isSeparated_image_range_add_one_rpow_neg hp hε0).encard_le_packingNumber
        (image_subset_range _ _)).trans <|
      (packingNumber_two_mul_le_externalCoveringNumber ε _).trans
        (externalCoveringNumber_le_coveringNumber ε _)
  have hlhs : c * (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) =
      ENNReal.ofReal (2⁻¹ * (p / (2 * (ε : ℝ))) ^ (q : ℝ)) := by
    have hsplit : p / (2 * (ε : ℝ)) = p / 2 * (ε : ℝ)⁻¹ := by field_simp
    rw [hc_def,
      ← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 hε0),
      ENNReal.ofReal_rpow_of_pos (inv_pos.2 (NNReal.coe_pos.2 hε0)),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← Real.mul_rpow (by positivity) (inv_pos.2 (NNReal.coe_pos.2 hε0)).le, ← hsplit]
  have hle : ENNReal.ofReal (2⁻¹ * (p / (2 * (ε : ℝ))) ^ (q : ℝ)) ≤ N := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hNge
  exact (hlhs.trans_le hle).trans hN_le

/-- Covering-number bound on the tail `{(n + 1) ^ (-p) | n ≥ N}` where
`N = ⌊ε ^ (-(p + 1)⁻¹)⌋₊`. -/
private theorem coveringNumber_tail_add_one_rpow_neg_le {p : ℝ} (hp : 0 < p) {ε : ℝ≥0}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (coveringNumber ε ((fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) ''
      Ici ⌊(ε : ℝ)⁻¹ ^ (p + 1)⁻¹⌋₊) : ℝ≥0∞) ≤ 3 * (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ := by
  have hp1 : 0 < p + 1 := by linarith
  have hεr : (0 : ℝ) < ε := hε0
  set N : ℕ := ⌊(ε : ℝ)⁻¹ ^ (p + 1)⁻¹⌋₊
  set r : ℝ≥0 := ⟨((N : ℝ) + 1) ^ (-p), by positivity⟩
  have htail_sub : (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) '' Ici N ⊆ closedBall (0 : ℝ) r := by
    rintro _ ⟨n, hn, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1) (by linarith)
  have hreal : (r : ℝ) / (ε : ℝ) ≤ (ε : ℝ)⁻¹ ^ (p + 1)⁻¹ := by
    have hr_le : (r : ℝ) ≤ ((ε : ℝ)⁻¹ ^ (p + 1)⁻¹) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.lt_floor_add_one _).le (by linarith)
    calc (r : ℝ) / (ε : ℝ)
        ≤ ((ε : ℝ)⁻¹ ^ (p + 1)⁻¹) ^ (-p) * (ε : ℝ)⁻¹ := by rw [div_eq_mul_inv]; gcongr
      _ = (ε : ℝ)⁻¹ ^ ((p + 1)⁻¹ * (-p)) * (ε : ℝ)⁻¹ ^ (1 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), Real.rpow_one]
      _ = (ε : ℝ)⁻¹ ^ ((p + 1)⁻¹ * (-p) + 1) := (Real.rpow_add (inv_pos.2 hεr) _ _).symm
      _ = (ε : ℝ)⁻¹ ^ (p + 1)⁻¹ := by congr 1; field_simp [hp1.ne']; ring
  have hratio : (r : ℝ≥0∞) / ε ≤ (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ := by
    have hdiv : (r : ℝ≥0∞) / ε = ENNReal.ofReal ((r : ℝ) / ε) := by
      rw [ENNReal.ofReal_div_of_pos hεr, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    rw [hdiv]
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq <| by
      rw [← ENNReal.ofReal_rpow_of_pos (inv_pos.2 hεr), ENNReal.ofReal_inv_of_pos hεr,
        ENNReal.ofReal_coe_nnreal]
  have h1le : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ := by
    have : (1 : ℝ≥0∞) ≤ (ε : ℝ≥0∞)⁻¹ := ENNReal.one_le_inv.2 (ENNReal.coe_le_one_iff.2 hε1)
    simpa using ENNReal.rpow_le_rpow this (inv_nonneg.2 hp1.le)
  calc (coveringNumber ε ((fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) '' Ici N) : ℝ≥0∞)
      ≤ 1 + 2 * (r : ℝ≥0∞) / ε := by
        simpa [Module.finrank_self] using coveringNumber_le_of_subset_closedBall htail_sub
    _ = 1 + 2 * ((r : ℝ≥0∞) / ε) := by rw [mul_div_assoc]
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ + 2 * (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ := by gcongr
    _ = 3 * (ε : ℝ≥0∞)⁻¹ ^ (p + 1)⁻¹ := by ring

/-- Upper bound on the upper box-counting dimension of `{(n + 1) ^ (-p) | n : ℕ}`. -/
private theorem upperBoxDim_range_add_one_rpow_neg_le {p : ℝ} (hp : 0 < p) :
    upperBoxDim (range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) ≤ (ENNReal.ofReal (p + 1))⁻¹ := by
  have hp1 : 0 < p + 1 := by linarith
  set q : ℝ≥0 := ⟨(p + 1)⁻¹, by positivity⟩
  have hq : (ENNReal.ofReal (p + 1))⁻¹ = (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hq]
  refine upperBoxDim_le_of_eventually_le_mul (C := 4) (by norm_num) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hεr : (0 : ℝ) < ε := hε0
  set a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-p)
  set N : ℕ := ⌊(ε : ℝ)⁻¹ ^ (q : ℝ)⌋₊
  have hsplit : range a = a '' (Finset.range N : Set ℕ) ∪ a '' Ici N := by
    ext x
    simp only [mem_range, mem_union, mem_image, Finset.mem_coe, Finset.mem_range, mem_Ici]
    exact ⟨fun ⟨n, hx⟩ ↦ (lt_or_ge n N).elim (fun h ↦ .inl ⟨n, h, hx⟩) (fun h ↦ .inr ⟨n, h, hx⟩),
      fun h ↦ h.elim (fun ⟨n, _, hx⟩ ↦ ⟨n, hx⟩) (fun ⟨n, _, hx⟩ ↦ ⟨n, hx⟩)⟩
  have hhead : (coveringNumber ε (a '' (Finset.range N : Set ℕ)) : ℝ≥0∞) ≤
      (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) :=
    calc (coveringNumber ε (a '' (Finset.range N : Set ℕ)) : ℝ≥0∞)
        ≤ (a '' (Finset.range N : Set ℕ)).encard :=
          ENat.toENNReal_le.2 (coveringNumber_le_encard_self _)
      _ ≤ (Finset.range N : Set ℕ).encard := ENat.toENNReal_le.2 (Set.encard_image_le _ _)
      _ = ENNReal.ofReal (N : ℝ) := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range, ENat.toENNReal_coe,
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((ε : ℝ)⁻¹ ^ (q : ℝ)) :=
          ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
      _ = (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) := by
          rw [← ENNReal.ofReal_rpow_of_pos (inv_pos.2 hεr), ENNReal.ofReal_inv_of_pos hεr,
            ENNReal.ofReal_coe_nnreal]
  calc (coveringNumber ε (range a) : ℝ≥0∞)
      ≤ (coveringNumber ε (a '' (Finset.range N : Set ℕ)) : ℝ≥0∞) +
          (coveringNumber ε (a '' Ici N) : ℝ≥0∞) := by
        rw [hsplit, ← ENat.toENNReal_add]
        exact ENat.toENNReal_le.2 (coveringNumber_union_le ε _ _)
    _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) + 3 * (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) :=
        add_le_add hhead (coveringNumber_tail_add_one_rpow_neg_le hp hε0 hε1)
    _ = 4 * (ε : ℝ≥0∞)⁻¹ ^ (q : ℝ) := by ring

/-- For `p > 0`, the power-decay sequence `{(n + 1) ^ (-p) | n : ℕ}` in `ℝ` has lower
box-counting dimension `(p + 1)⁻¹`. -/
theorem lowerBoxDim_range_add_one_rpow_neg {p : ℝ} (hp : 0 < p) :
    lowerBoxDim (range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) = (ENNReal.ofReal (p + 1))⁻¹ :=
  le_antisymm (lowerBoxDim_le_upperBoxDim.trans (upperBoxDim_range_add_one_rpow_neg_le hp))
    (le_lowerBoxDim_range_add_one_rpow_neg hp)

/-- For `p > 0`, the power-decay sequence `{(n + 1) ^ (-p) | n : ℕ}` in `ℝ` has upper
box-counting dimension `(p + 1)⁻¹`. -/
theorem upperBoxDim_range_add_one_rpow_neg {p : ℝ} (hp : 0 < p) :
    upperBoxDim (range fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-p)) = (ENNReal.ofReal (p + 1))⁻¹ :=
  le_antisymm (upperBoxDim_range_add_one_rpow_neg_le hp)
    ((le_lowerBoxDim_range_add_one_rpow_neg hp).trans lowerBoxDim_le_upperBoxDim)

/-- The countable compact harmonic set `{0} ∪ {1 / (n + 1) | n : ℕ}` in `ℝ` has lower
box-counting dimension `1 / 2` (Bishop and Peres, Example 1.1.4). -/
theorem lowerBoxDim_harmonic :
    lowerBoxDim (insert 0 (range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) = 2⁻¹ := by
  rw [lowerBoxDim_insert]
  have h : (ENNReal.ofReal (1 + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
  simpa [Real.rpow_neg_one, h] using lowerBoxDim_range_add_one_rpow_neg zero_lt_one

/-- The countable compact harmonic set `{0} ∪ {1 / (n + 1) | n : ℕ}` in `ℝ` has upper
box-counting dimension `1 / 2` (Bishop and Peres, Example 1.1.4). -/
theorem upperBoxDim_harmonic :
    upperBoxDim (insert 0 (range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) = 2⁻¹ := by
  rw [upperBoxDim_insert]
  have h : (ENNReal.ofReal (1 + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by norm_num
  simpa [Real.rpow_neg_one, h] using upperBoxDim_range_add_one_rpow_neg zero_lt_one

/-- There exists a countable compact subset of `ℝ` whose Hausdorff dimension is strictly smaller
than its lower box-counting dimension (Bishop and Peres, Example 1.2.7). -/
theorem exists_isCompact_countable_dimH_lt_lowerBoxDim :
    ∃ K : Set ℝ, IsCompact K ∧ K.Countable ∧ dimH K < lowerBoxDim K := by
  refine ⟨insert 0 (range fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹), ?_, (countable_range _).insert 0, ?_⟩
  · simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
  · rw [dimH_countable ((countable_range _).insert 0), lowerBoxDim_harmonic]
    exact ENNReal.inv_pos.2 ENNReal.ofNat_ne_top

/-- The lower box-counting dimension is not countably stable (Bishop and Peres, Example 1.2.7). -/
theorem not_lowerBoxDim_iUnion_eq_iSup :
    ¬ ∀ s : ℕ → Set ℝ, lowerBoxDim (⋃ n, s n) = ⨆ n, lowerBoxDim (s n) := by
  intro h
  have h0 := h fun n : ℕ ↦ {((n : ℝ) + 1)⁻¹}
  rw [iUnion_singleton_eq_range, ← lowerBoxDim_insert 0, lowerBoxDim_harmonic] at h0
  simp only [lowerBoxDim_singleton, iSup_const] at h0
  exact (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).ne' h0

/-- The upper box-counting dimension is not countably stable (Bishop and Peres, Example 1.2.7). -/
theorem not_upperBoxDim_iUnion_eq_iSup :
    ¬ ∀ s : ℕ → Set ℝ, upperBoxDim (⋃ n, s n) = ⨆ n, upperBoxDim (s n) := by
  intro h
  have h0 := h fun n : ℕ ↦ {((n : ℝ) + 1)⁻¹}
  rw [iUnion_singleton_eq_range, ← upperBoxDim_insert 0, upperBoxDim_harmonic] at h0
  simp only [upperBoxDim_singleton, iSup_const] at h0
  exact (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).ne' h0

end TauCeti

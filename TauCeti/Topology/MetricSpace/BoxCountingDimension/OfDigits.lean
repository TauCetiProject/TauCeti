/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimensions of sets with restricted digit positions

For a base `b > 1` and a set `S ⊆ ℕ` of allowed digit positions, consider the compact subset of
`[0, 1]` consisting of all real numbers `Real.ofDigits a` whose base-`b` digits vanish outside
`S`. At scale `b ^ (-n)` the allowed prefixes of length `n` number `b ^ #(S ∩ Iio n)`: they give
a cover by sets of diameter at most `b ^ (-n)`, and extending them by zeros produces a set of
the same cardinality whose distinct points are at distance at least `b ^ (-n)`.

Consequently the upper and lower box-counting dimensions of this set equal the upper and lower
natural densities of `S`, that is, the `limsup` and `liminf` of `#(S ∩ Iio n) / n` as `n → ∞`.
For the union of the factorial intervals `[(2k)!, (2k + 1)!)` these densities are `1` and `0`,
producing a compact subset of `[0, 1]` with lower box-counting dimension (and hence Hausdorff
dimension) `0` and upper box-counting dimension `1`. In particular, the two box-counting
dimensions can differ.

## Main results

* `TauCeti.isCompact_ofDigits_support`: the set of reals with base-`b` digits supported on `S` is
  compact.
* `TauCeti.coveringNumber_ofDigits_support_le` and
  `TauCeti.pow_ncard_le_coveringNumber_ofDigits_support`: matching upper and lower bounds on its
  covering numbers at scale `b ^ (-n)`.
* `TauCeti.upperBoxDim_ofDigits_support` and `TauCeti.lowerBoxDim_ofDigits_support`: its upper
  and lower box-counting dimensions equal the upper and lower natural densities of `S`.
* `TauCeti.upperBoxDim_ofDigits_two_support` and `TauCeti.lowerBoxDim_ofDigits_two_support`: the
  binary specialization.
* `TauCeti.limsup_ncard_inter_Iio_div_iUnion_Ico_factorial` and
  `TauCeti.liminf_ncard_inter_Iio_div_iUnion_Ico_factorial`: the factorial-interval set has upper
  density `1` and lower density `0`.
* `TauCeti.lowerBoxDim_ofDigits_iUnion_Ico_factorial`,
  `TauCeti.upperBoxDim_ofDigits_iUnion_Ico_factorial`, and
  `TauCeti.dimH_ofDigits_iUnion_Ico_factorial`: the resulting compact set has lower box-counting
  dimension `0`, upper box-counting dimension `1`, and Hausdorff dimension `0`.
* `TauCeti.exists_isCompact_lowerBoxDim_eq_zero_upperBoxDim_eq_one`: there exists a compact
  subset of `[0, 1]` with lower box-counting dimension `0` and upper box-counting dimension `1`.

## References

* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Example 1.3.2.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Compactness and covering-number bounds -/

/-- The set of real numbers in `[0, 1]` admitting a base-`b` expansion whose digits vanish
outside `S` is compact. -/
theorem isCompact_ofDigits_support (b : ℕ) (S : Set ℕ) :
    IsCompact (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) := by
  have hclosed : IsClosed {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0} := by
    have heq : {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0} =
        ⋂ (k : ℕ) (_ : k ∉ S), (fun a : ℕ → Fin b ↦ (a k : ℕ)) ⁻¹' {0} := by
      ext a
      simp
    rw [heq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      (isClosed_discrete {0}).preimage (continuous_of_discreteTopology.comp (continuous_apply k))
  exact hclosed.isCompact.image Real.continuous_ofDigits

/-- The number of length-`n` base-`b` prefixes supported on `S` is `b ^ #(S ∩ Iio n)`. -/
private theorem encard_prefixSupport {b : ℕ} (hb : 0 < b) (S : Set ℕ) (n : ℕ) :
    ({p : Fin n → Fin b | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0}).encard =
      (b ^ (S ∩ Iio n).ncard : ℕ) := by
  classical
  let P : Finset (Fin n → Fin b) :=
    Fintype.piFinset fun i : Fin n ↦ if (i : ℕ) ∈ S then Finset.univ else {⟨0, hb⟩}
  have hP : ({p : Fin n → Fin b | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0}) = (P : Set _) := by
    ext p
    simp only [P, mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact Finset.mem_univ _
      · exact Finset.mem_singleton.2 (Fin.ext (h i hi))
    · have := h i
      simp only [hi, ↓reduceIte, Finset.mem_singleton] at this
      exact congrArg Fin.val this
  have hcard : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S).card = (S ∩ Iio n).ncard := by
    have hmap : (((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S).map Fin.valEmbedding :
        Finset ℕ) : Set ℕ) = S ∩ Iio n := by
      ext k
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, mem_inter_iff, mem_Iio]
      exact ⟨fun ⟨i, hi, hik⟩ ↦ hik ▸ ⟨hi, i.isLt⟩, fun ⟨hk, hkn⟩ ↦ ⟨⟨k, hkn⟩, hk, rfl⟩⟩
    rw [← hmap, Set.ncard_coe_finset, Finset.card_map]
  rw [hP, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  calc P.card = ∏ i : Fin n,
        (if (i : ℕ) ∈ S then Finset.univ else ({⟨0, hb⟩} : Finset (Fin b))).card :=
        Fintype.card_piFinset _
    _ = ∏ i : Fin n, if (i : ℕ) ∈ S then b else 1 := by
        congr 1; ext i; split_ifs <;> simp
    _ = b ^ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) ∈ S).card := by
        simp [Finset.prod_ite]
    _ = b ^ (S ∩ Iio n).ncard := by rw [hcard]

/-- At scale `b ^ (-n)`, the set of reals with base-`b` digits supported on `S` is covered by at
most `b ^ #(S ∩ Iio n)` points. -/
theorem coveringNumber_ofDigits_support_le (b : ℕ) (S : Set ℕ) (n : ℕ) :
    coveringNumber ((b : ℝ≥0)⁻¹ ^ n)
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) ≤
      (b ^ (S ∩ Iio n).ncard : ℕ) := by
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · have hemp : {a : ℕ → Fin 0 | ∀ k, k ∉ S → (a k : ℕ) = 0} = ∅ := by
      ext a
      exact ⟨fun _ ↦ (a 0).elim0, False.elim⟩
    simp [hemp]
  let P : Set (Fin n → Fin b) := {p | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0}
  let t : (Fin n → Fin b) → Set ℝ := fun p ↦
    Real.ofDigits '' {a : ℕ → Fin b | ∀ i : Fin n, a i = p i}
  have hcov : Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0} ⊆
      ⋃ p ∈ P, t p := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_iUnion₂.2 ⟨fun i ↦ a i, fun i hi ↦ ha i hi, ⟨a, fun _ ↦ rfl, rfl⟩⟩
  have hdiam : ∀ p ∈ P, ediam (t p) ≤ ((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) := fun p _ ↦
    ediam_le fun _ ⟨a, ha, hax⟩ _ ⟨a', ha', ha'y⟩ ↦ by
      rw [← hax, ← ha'y, edist_dist, Real.dist_eq]
      have hle : |Real.ofDigits a - Real.ofDigits a'| ≤ ((b : ℝ) ^ n)⁻¹ :=
        Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ (ha ⟨i, hi⟩).trans (ha' ⟨i, hi⟩).symm
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (by
        rw [← inv_pow, ← NNReal.coe_natCast b, ← NNReal.coe_inv, ← NNReal.coe_pow,
          ENNReal.ofReal_coe_nnreal])
  exact (coveringNumber_le_encard_of_subset_biUnion hcov hdiam).trans_eq
    (encard_prefixSupport hb S n)

/-- Whenever `2 * ε < b ^ (-n)`, the covering number at scale `ε` of the set of reals with
base-`b` digits supported on `S` is at least `b ^ #(S ∩ Iio n)`. -/
theorem pow_ncard_le_coveringNumber_ofDigits_support {b : ℕ} (hb : 0 < b) (S : Set ℕ) (n : ℕ)
    {ε : ℝ≥0} (hε : 2 * ε < (b : ℝ≥0)⁻¹ ^ n) :
    ((b ^ (S ∩ Iio n).ncard : ℕ) : ℕ∞) ≤
      coveringNumber ε (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) := by
  let P : Set (Fin n → Fin b) := {p | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0}
  let ext0 : (Fin n → Fin b) → (ℕ → Fin b) :=
    fun p k ↦ if h : k < n then p ⟨k, h⟩ else ⟨0, hb⟩
  have hext_term : ∀ p i, i ≥ n → (ext0 p i : ℕ) = 0 := fun p i hi ↦ by
    simp [ext0, not_lt.2 hi]
  have hsub : (fun p ↦ Real.ofDigits (ext0 p)) '' P ⊆
      Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0} := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨ext0 p, fun k hk ↦ ?_, rfl⟩
    by_cases hkn : k < n
    · simpa [ext0, hkn] using hp ⟨k, hkn⟩ hk
    · simp [ext0, hkn]
  have hsep : IsSeparated (2 * ε : ℝ≥0) ((fun p ↦ Real.ofDigits (ext0 p)) '' P) := by
    rintro _ ⟨p, _, rfl⟩ _ ⟨p', _, rfl⟩ hne
    have hpne : ext0 p ≠ ext0 p' := fun h ↦ hne (congrArg Real.ofDigits h)
    have hdist : ((b : ℝ) ^ n)⁻¹ ≤ dist (Real.ofDigits (ext0 p)) (Real.ofDigits (ext0 p')) := by
      rw [Real.dist_eq]
      exact Real.inv_pow_le_abs_ofDigits_sub (hext_term p) (hext_term p') hpne
    rw [edist_dist]
    calc ((2 * ε : ℝ≥0) : ℝ≥0∞) < (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hε
      _ = ENNReal.ofReal (((b : ℝ) ^ n)⁻¹) := by
          rw [← inv_pow, ← NNReal.coe_natCast b, ← NNReal.coe_inv, ← NNReal.coe_pow,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (dist (Real.ofDigits (ext0 p)) (Real.ofDigits (ext0 p'))) :=
          ENNReal.ofReal_le_ofReal hdist
  have hinj : Function.Injective (fun p ↦ Real.ofDigits (ext0 p)) := by
    intro p p' h
    by_contra hpne
    have hext_ne : ext0 p ≠ ext0 p' := fun h' ↦ hpne (funext fun i ↦ by
      have := congrFun h' i.val
      simpa [ext0, i.isLt] using this)
    have hdist := Real.inv_pow_le_abs_ofDigits_sub (hext_term p) (hext_term p') hext_ne
    dsimp only at h
    rw [h, sub_self, abs_zero] at hdist
    have hpos : (0 : ℝ) < ((b : ℝ) ^ n)⁻¹ := by positivity
    linarith
  calc ((b ^ (S ∩ Iio n).ncard : ℕ) : ℕ∞) = P.encard := (encard_prefixSupport hb S n).symm
    _ = ((fun p ↦ Real.ofDigits (ext0 p)) '' P).encard := (hinj.encard_image P).symm
    _ ≤ packingNumber (2 * ε) _ := hsep.encard_le_packingNumber hsub
    _ ≤ externalCoveringNumber ε _ := packingNumber_two_mul_le_externalCoveringNumber ε _
    _ ≤ coveringNumber ε _ := externalCoveringNumber_le_coveringNumber ε _

/-! ### Box-counting dimensions via upper and lower natural density -/

private theorem inv_pow_inv_rpow_eq {b : ℕ} (hb : b ≠ 0) (m : ℕ) (d : ℝ≥0) :
    (((b : ℝ≥0)⁻¹ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) = (b : ℝ≥0∞) ^ ((d : ℝ) * m) := by
  have hb0 : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hb
  rw [ENNReal.coe_pow, ENNReal.coe_inv hb0, ENNReal.coe_natCast,
    ENNReal.inv_pow, inv_inv, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

private theorem tendsto_inv_natCast_pow_nhdsGT_zero {b : ℕ} (hb : 1 < b) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (b : ℝ≥0)⁻¹ ^ (n + k)) atTop (𝓝[>] 0) := by
  have hlt : (b : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  have hpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ pow_pos hpos (n + k)⟩
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt).comp (tendsto_add_atTop_nat k)

private theorem two_mul_inv_pow_add_two_lt {b : ℕ} (hb : 1 < b) (n : ℕ) :
    2 * (b : ℝ≥0)⁻¹ ^ (n + 2) < (b : ℝ≥0)⁻¹ ^ n := by
  have hpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  have hb2 : (2 : ℝ≥0) < (b : ℝ≥0) ^ 2 := by
    have : 2 < b ^ 2 := by nlinarith
    exact_mod_cast this
  rw [pow_add, ← mul_assoc, mul_comm 2, mul_assoc]
  refine mul_lt_of_lt_one_right (pow_pos hpos n) ?_
  rw [inv_pow]
  exact (mul_inv_lt_iff₀ (pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hb)) 2)).2 (by simpa using hb2)

private theorem ncard_inter_Iio_div_le_of_pow_le {b : ℕ} (hb : 1 < b) (S : Set ℕ) {n k : ℕ}
    (hn : 1 ≤ n) {d : ℝ≥0}
    (h : (b : ℝ≥0∞) ^ (S ∩ Iio n).ncard ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * (n + k))) :
    ((S ∩ Iio n).ncard : ℝ≥0∞) / n ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n := by
  have hb1 : (1 : ℝ≥0∞) < b := by exact_mod_cast hb
  have hbtop : (b : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top b
  have hexp : ((S ∩ Iio n).ncard : ℝ) ≤ (d : ℝ) * (n + k) := by
    by_contra! hlt
    exact (ENNReal.rpow_lt_rpow_of_exponent_lt hb1 hbtop hlt).not_ge
      (by simpa [ENNReal.rpow_natCast] using h)
  have hcast : ((S ∩ Iio n).ncard : ℝ≥0∞) ≤ (d : ℝ≥0∞) * n + (d : ℝ≥0∞) * k := by
    have hnn : ((S ∩ Iio n).ncard : ℝ≥0) ≤ d * n + d * k := by
      rw [← mul_add]
      exact_mod_cast hexp
    exact_mod_cast hnn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  calc ((S ∩ Iio n).ncard : ℝ≥0∞) / n
      ≤ ((d : ℝ≥0∞) * n + (d : ℝ≥0∞) * k) / n := ENNReal.div_le_div_right hcast _
    _ = (d : ℝ≥0∞) * n / n + (d : ℝ≥0∞) * k / n := ENNReal.add_div
    _ = (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n := by
        rw [ENNReal.mul_div_cancel_right hn0 hntop]

private theorem tendsto_add_mul_div_natCast (d : ℝ≥0) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n) atTop (𝓝 (d : ℝ≥0∞)) := by
  have hfin : (d : ℝ≥0∞) * k ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top k)
  have h0 : Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) * k / n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr hfin)
  simpa using tendsto_const_nhds.add h0

/-- A density bound `#(S ∩ Iio n) / n ≤ d` turns into a covering-number bound at scale
`b ^ (-n)`. -/
private theorem coveringNumber_ofDigits_support_le_inv_rpow {b : ℕ} (hb : 1 < b) (S : Set ℕ)
    {n : ℕ} (hn1 : 1 ≤ n) {d : ℝ≥0}
    (hn : ((S ∩ Iio n).ncard : ℝ≥0∞) / n ≤ d) :
    (coveringNumber ((b : ℝ≥0)⁻¹ ^ n)
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞) ≤
      (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hb0 : b ≠ 0 := by omega
  have hb1 : (1 : ℝ≥0∞) ≤ b := by exact_mod_cast hb.le
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hle : ((S ∩ Iio n).ncard : ℝ) ≤ (d : ℝ) * n := by
    have : ((S ∩ Iio n).ncard : ℝ≥0∞) ≤ (d : ℝ≥0∞) * n :=
      (ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl hntop)).1 hn
    exact_mod_cast this
  calc (coveringNumber ((b : ℝ≥0)⁻¹ ^ n)
          (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞)
      ≤ ((b ^ (S ∩ Iio n).ncard : ℕ) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (coveringNumber_ofDigits_support_le b S n)
    _ = (b : ℝ≥0∞) ^ ((S ∩ Iio n).ncard : ℝ) := by norm_cast
    _ ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * n) := ENNReal.rpow_le_rpow_of_exponent_le hb1 hle
    _ = (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := (inv_pow_inv_rpow_eq hb0 n d).symm

/-- The upper box-counting dimension of the set of real numbers in `[0, 1]` whose base-`b` digits
vanish outside `S` equals the upper natural density of `S` (Bishop and Peres, Example 1.3.2). -/
theorem upperBoxDim_ofDigits_support {b : ℕ} (hb : 1 < b) (S : Set ℕ) :
    upperBoxDim (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) =
      limsup (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  set A := Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  have hb0 : b ≠ 0 := by omega
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hdlim, hdA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hAd : upperBoxDim A ≤ d := by
      refine upperBoxDim_le_of_eventually_geometric_le_mul (c := 1) (r := (b : ℝ≥0)⁻¹)
        one_pos (inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb)))
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)) ENNReal.one_ne_top ?_
      filter_upwards [eventually_lt_of_limsup_lt hdlim, eventually_ge_atTop 1] with n hn hn1
      simpa using coveringNumber_ofDigits_support_le_inv_rpow hb S hn1 hn.le
    exact (hdA.trans_le hAd).false
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hAd, hdlim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hev := (tendsto_inv_natCast_pow_nhdsGT_zero hb 2).eventually
      (eventually_coveringNumber_le_of_upperBoxDim_lt hAd)
    have hbound : ∀ᶠ n in atTop, ρ n ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * 2 / n := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hpow : (b : ℝ≥0∞) ^ (S ∩ Iio n).ncard ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * (n + 2)) := by
        calc (b : ℝ≥0∞) ^ (S ∩ Iio n).ncard
            = ((b ^ (S ∩ Iio n).ncard : ℕ) : ℝ≥0∞) := by norm_cast
          _ ≤ (coveringNumber ((b : ℝ≥0)⁻¹ ^ (n + 2)) A : ℝ≥0∞) := by
              exact_mod_cast pow_ncard_le_coveringNumber_ofDigits_support
                (zero_lt_one.trans hb) S n (two_mul_inv_pow_add_two_lt hb n)
          _ ≤ (((b : ℝ≥0)⁻¹ ^ (n + 2) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hn
          _ = (b : ℝ≥0∞) ^ ((d : ℝ) * (n + 2)) := by
              simpa [Nat.cast_add, Nat.cast_ofNat] using inv_pow_inv_rpow_eq hb0 (n + 2) d
      exact ncard_inter_Iio_div_le_of_pow_le hb S hn1 hpow
    have hle : limsup ρ atTop ≤ (d : ℝ≥0∞) :=
      (limsup_le_limsup hbound).trans_eq (tendsto_add_mul_div_natCast d 2).limsup_eq
    exact (hdlim.trans_le hle).false

/-- A covering-number bound at a sufficiently small radius `ε` gives an upper bound on the
density `#(S ∩ Iio m) / m` at a large index `m`. -/
private theorem exists_ge_ncard_inter_Iio_div_lt_of_le {b : ℕ} (hb : 1 < b) (S : Set ℕ)
    {d : ℝ≥0} {D : ℝ≥0∞} {M : ℕ} (hM1 : 1 ≤ M)
    (hM : ∀ m ≥ M, (d : ℝ≥0∞) + (d : ℝ≥0∞) * 3 / m < D)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hεhi : ε < (b : ℝ≥0)⁻¹ ^ (M + 3))
    (hcov : (coveringNumber ε
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞) ≤
      (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    ∃ m ≥ M, ((S ∩ Iio m).ncard : ℝ≥0∞) / m < D := by
  have hb0 : b ≠ 0 := by omega
  have hbpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  have hb1lt : (b : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := ε) hε0
    (hεhi.le.trans (pow_le_one₀ hbpos.le hb1lt.le)) hbpos hb1lt
  have hk1' : (b : ℝ≥0)⁻¹ ^ (k + 1) < ε := by exact_mod_cast hk1
  have hMk : M + 3 ≤ k + 1 := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ hbpos hb1lt).1 (hk1'.trans hεhi)
    omega
  -- Use `j = k - 2` so that `2 * ε ≤ 2 * b^(-(j+2)) < b^(-j)` and `j ≥ M ≥ 1`.
  set j := k - 2
  have hkj : k = j + 2 := by omega
  have h2ε : 2 * ε < (b : ℝ≥0)⁻¹ ^ j := by
    calc 2 * ε ≤ 2 * (b : ℝ≥0)⁻¹ ^ (j + 2) := by rw [← hkj]; gcongr
      _ < (b : ℝ≥0)⁻¹ ^ j := two_mul_inv_pow_add_two_lt hb j
  have hpow : (b : ℝ≥0∞) ^ (S ∩ Iio j).ncard ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * (j + 3)) := by
    calc (b : ℝ≥0∞) ^ (S ∩ Iio j).ncard
        = ((b ^ (S ∩ Iio j).ncard : ℕ) : ℝ≥0∞) := by norm_cast
      _ ≤ (coveringNumber ε _ : ℝ≥0∞) := by
          exact_mod_cast pow_ncard_le_coveringNumber_ofDigits_support
            (zero_lt_one.trans hb) S j h2ε
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hcov
      _ ≤ (((b : ℝ≥0)⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by gcongr
      _ = (b : ℝ≥0∞) ^ ((d : ℝ) * (j + 3)) := by
          have : k + 1 = j + 3 := by omega
          rw [this]
          simpa [Nat.cast_add, Nat.cast_ofNat] using inv_pow_inv_rpow_eq hb0 (j + 3) d
  exact ⟨j, by omega, (ncard_inter_Iio_div_le_of_pow_le hb S (by omega) hpow).trans_lt
    (hM j (by omega))⟩

/-- The lower box-counting dimension of the set of real numbers in `[0, 1]` whose base-`b` digits
vanish outside `S` equals the lower natural density of `S` (Bishop and Peres, Example 1.3.2). -/
theorem lowerBoxDim_ofDigits_support {b : ℕ} (hb : 1 < b) (S : Set ℕ) :
    lowerBoxDim (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) =
      liminf (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  set A := Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  have hbpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  refine le_antisymm ?_ ?_
  · refine lowerBoxDim_le_iff.2 fun d hd ↦ ?_
    have hfreq : ∃ᶠ n in atTop, ρ n < d := frequently_lt_of_liminf_lt (by isBoundedDefault) hd
    have hgood : ∃ᶠ n in atTop,
        (coveringNumber ((b : ℝ≥0)⁻¹ ^ (n + 0)) A : ℝ≥0∞) ≤
          (((b : ℝ≥0)⁻¹ ^ (n + 0) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
      (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ by
        simpa using coveringNumber_ofDigits_support_le_inv_rpow hb S hn1 hn.le
    exact (tendsto_inv_natCast_pow_nhdsGT_zero hb 0).frequently hgood
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hAd, hdlim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hle : liminf ρ atTop ≤ (d : ℝ≥0∞) := by
      refine (liminf_le_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun D hD ↦ ?_
      have hfreq := frequently_coveringNumber_le_of_lowerBoxDim_lt hAd
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
        ((tendsto_add_mul_div_natCast d 3).eventually_lt_const hD)
      rw [frequently_atTop]
      intro N
      set M := max N (max N₀ 1)
      have hmem : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioo 0 ((b : ℝ≥0)⁻¹ ^ (M + 3)) :=
        Ioo_mem_nhdsGT (pow_pos hbpos (M + 3))
      obtain ⟨ε, hcov, hε0, hεhi⟩ := (hfreq.and_eventually hmem).exists
      obtain ⟨j, hj, hρj⟩ := exists_ge_ncard_inter_Iio_div_lt_of_le hb S (by omega)
        (fun m hm ↦ hN₀ m (by omega)) hε0 hεhi hcov
      exact ⟨j, by omega, hρj⟩
    exact (hdlim.trans_le hle).false

/-- The upper box-counting dimension of the set of numbers in `[0, 1]` whose binary digits vanish
outside `S` equals the upper natural density of `S`. -/
theorem upperBoxDim_ofDigits_two_support (S : Set ℕ) :
    upperBoxDim (Real.ofDigits '' {a : ℕ → Fin 2 | ∀ k, k ∉ S → a k = 0}) =
      limsup (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  have heq : {a : ℕ → Fin 2 | ∀ k, k ∉ S → a k = 0} =
      {a : ℕ → Fin 2 | ∀ k, k ∉ S → (a k : ℕ) = 0} :=
    Set.ext fun _ ↦ forall₂_congr fun _ _ ↦ Fin.ext_iff
  rw [heq]
  exact upperBoxDim_ofDigits_support one_lt_two S

/-- The lower box-counting dimension of the set of numbers in `[0, 1]` whose binary digits vanish
outside `S` equals the lower natural density of `S`. -/
theorem lowerBoxDim_ofDigits_two_support (S : Set ℕ) :
    lowerBoxDim (Real.ofDigits '' {a : ℕ → Fin 2 | ∀ k, k ∉ S → a k = 0}) =
      liminf (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  have heq : {a : ℕ → Fin 2 | ∀ k, k ∉ S → a k = 0} =
      {a : ℕ → Fin 2 | ∀ k, k ∉ S → (a k : ℕ) = 0} :=
    Set.ext fun _ ↦ forall₂_congr fun _ _ ↦ Fin.ext_iff
  rw [heq]
  exact lowerBoxDim_ofDigits_support one_lt_two S

/-! ### The factorial-interval example -/

private theorem tendsto_two_mul_div_two_mul_add_one :
    Tendsto (fun k : ℕ ↦ (2 * (k : ℝ≥0∞)) / (2 * k + 1)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
  have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ≥0∞) - ((2 * k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hinv (Or.inl ENNReal.one_ne_top)
  refine hsub.congr fun k ↦ ?_
  have hne : ((2 * k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htop : ((2 * k + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hadd : (2 * (k : ℝ≥0∞)) + 1 = ((2 * k + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
  refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 hne) ?_
  calc (1 : ℝ≥0∞) = ((2 * k + 1 : ℕ) : ℝ≥0∞) / ((2 * k + 1 : ℕ) : ℝ≥0∞) :=
        (ENNReal.div_self hne htop).symm
    _ = (2 * (k : ℝ≥0∞) + 1) / ((2 * k + 1 : ℕ) : ℝ≥0∞) := by rw [hadd]
    _ = 2 * (k : ℝ≥0∞) / (2 * k + 1) + ((2 * k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.add_div, one_div]; push_cast; rfl

/-- The union `⋃ k, [(2k)!, (2k + 1)!)` has upper natural density `1`. -/
theorem limsup_ncard_inter_Iio_div_iUnion_Ico_factorial :
    limsup (fun n : ℕ ↦
      (((⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial) ∩ Iio n).ncard : ℝ≥0∞) / n)
      atTop = 1 := by
  set S : Set ℕ := ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  have hle : limsup ρ atTop ≤ 1 := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcard : (S ∩ Iio n).ncard ≤ n :=
      (ncard_le_ncard inter_subset_right (finite_Iio n)).trans_eq (ncard_Iio_nat n)
    calc ρ n ≤ (n : ℝ≥0∞) / n := ENNReal.div_le_div_right (by exact_mod_cast hcard) _
      _ = 1 := ENNReal.div_self (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)
  have hge : 1 ≤ limsup ρ atTop := by
    refine (le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun y hy ↦ ?_
    rw [frequently_atTop]
    intro N
    obtain ⟨k, hkN, hky⟩ :=
      ((eventually_ge_atTop N).and (tendsto_two_mul_div_two_mul_add_one.eventually
        (Ioi_mem_nhds hy))).exists
    set n := (2 * k + 1).factorial
    have hn : N ≤ n := hkN.trans ((by omega : k ≤ 2 * k + 1).trans (Nat.self_le_factorial _))
    have hsub : Ico (2 * k).factorial n ⊆ S ∩ Iio n := fun x hx ↦
      ⟨mem_iUnion.2 ⟨k, hx⟩, hx.2⟩
    have hcard : (2 * k) * (2 * k).factorial ≤ (S ∩ Iio n).ncard := by
      calc (2 * k) * (2 * k).factorial
          = n - (2 * k).factorial := by
            simp only [n, Nat.factorial_succ]
            rw [add_mul, one_mul, Nat.add_sub_cancel]
        _ = (Ico (2 * k).factorial n).ncard := (ncard_Ico_nat _ _).symm
        _ ≤ (S ∩ Iio n).ncard := ncard_le_ncard hsub ((finite_Iio n).subset inter_subset_right)
    have hfac0 : ((2 * k).factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
    have hfactop : ((2 * k).factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hρge : (2 * (k : ℝ≥0∞)) / (2 * k + 1) ≤ ρ n := by
      calc (2 * (k : ℝ≥0∞)) / (2 * k + 1)
          = (2 * (k : ℝ≥0∞) * (2 * k).factorial) / ((2 * k + 1) * (2 * k).factorial) := by
            rw [ENNReal.mul_div_mul_right _ _ hfac0 hfactop]
        _ = (((2 * k) * (2 * k).factorial : ℕ) : ℝ≥0∞) / n := by
            simp only [n, Nat.factorial_succ]; push_cast; rfl
        _ ≤ ρ n := ENNReal.div_le_div_right (by exact_mod_cast hcard) _
    exact ⟨n, hn, hky.trans_le hρge⟩
  exact le_antisymm hle hge

/-- The union `⋃ k, [(2k)!, (2k + 1)!)` has lower natural density `0`. -/
theorem liminf_ncard_inter_Iio_div_iUnion_Ico_factorial :
    liminf (fun n : ℕ ↦
      (((⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial) ∩ Iio n).ncard : ℝ≥0∞) / n)
      atTop = 0 := by
  set S : Set ℕ := ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  refine le_antisymm ?_ bot_le
  have hinv : Tendsto (fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 2 by omega) tendsto_id)
  refine (liminf_le_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun y hy ↦ ?_
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hkN, hky⟩ :=
    ((eventually_ge_atTop N).and (hinv.eventually_lt_const hy)).exists
  set n := (2 * k + 2).factorial
  have hn : N ≤ n := hkN.trans ((by omega : k ≤ 2 * k + 2).trans (Nat.self_le_factorial _))
  have hsub : S ∩ Iio n ⊆ Iio (2 * k + 1).factorial := by
    rintro x ⟨hxS, hxn⟩
    obtain ⟨j, hj1, hj2⟩ := mem_iUnion.1 hxS
    by_cases hjk : j ≤ k
    · exact hj2.trans_le (Nat.factorial_le (by omega))
    · have : n ≤ (2 * j).factorial := Nat.factorial_le (by omega)
      exact False.elim ((this.trans hj1).not_gt hxn)
  have hcard : (S ∩ Iio n).ncard ≤ (2 * k + 1).factorial :=
    (ncard_le_ncard hsub (finite_Iio _)).trans_eq (ncard_Iio_nat _)
  have hfac0 : ((2 * k + 1).factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have hfactop : ((2 * k + 1).factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hρle : ρ n ≤ ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    calc ρ n ≤ ((2 * k + 1).factorial : ℝ≥0∞) / n :=
          ENNReal.div_le_div_right (by exact_mod_cast hcard) _
      _ = ((2 * k + 1).factorial : ℝ≥0∞) / ((2 * k + 2) * (2 * k + 1).factorial) := by
          simp only [n, Nat.factorial_succ]; push_cast; rw [add_assoc]; norm_num
      _ = 1 / (2 * k + 2 : ℕ) := by
          simpa using ENNReal.mul_div_mul_right 1 ((2 * k + 2 : ℕ) : ℝ≥0∞) hfac0 hfactop
      _ = ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹ := one_div _
  exact ⟨n, hn, hρle.trans_lt hky⟩

/-- For any base `b > 1`, the set of numbers in `[0, 1]` whose base-`b` digits vanish outside
`⋃ k, [(2k)!, (2k + 1)!)` has lower box-counting dimension `0`. -/
theorem lowerBoxDim_ofDigits_iUnion_Ico_factorial {b : ℕ} (hb : 1 < b) :
    lowerBoxDim (Real.ofDigits '' {a : ℕ → Fin b |
      ∀ m, m ∉ ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial → (a m : ℕ) = 0}) = 0 := by
  rw [lowerBoxDim_ofDigits_support hb, liminf_ncard_inter_Iio_div_iUnion_Ico_factorial]

/-- For any base `b > 1`, the set of numbers in `[0, 1]` whose base-`b` digits vanish outside
`⋃ k, [(2k)!, (2k + 1)!)` has upper box-counting dimension `1`. -/
theorem upperBoxDim_ofDigits_iUnion_Ico_factorial {b : ℕ} (hb : 1 < b) :
    upperBoxDim (Real.ofDigits '' {a : ℕ → Fin b |
      ∀ m, m ∉ ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial → (a m : ℕ) = 0}) = 1 := by
  rw [upperBoxDim_ofDigits_support hb, limsup_ncard_inter_Iio_div_iUnion_Ico_factorial]

/-- For any base `b > 1`, the set of numbers in `[0, 1]` whose base-`b` digits vanish outside
`⋃ k, [(2k)!, (2k + 1)!)` has Hausdorff dimension `0`. -/
theorem dimH_ofDigits_iUnion_Ico_factorial {b : ℕ} (hb : 1 < b) :
    dimH (Real.ofDigits '' {a : ℕ → Fin b |
      ∀ m, m ∉ ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial → (a m : ℕ) = 0}) = 0 :=
  le_antisymm ((dimH_le_lowerBoxDim _).trans_eq (lowerBoxDim_ofDigits_iUnion_Ico_factorial hb))
    bot_le

/-- There exists a compact subset of `[0, 1]` with lower box-counting dimension `0` and upper
box-counting dimension `1`; in particular, the two box-counting dimensions can differ. -/
theorem exists_isCompact_lowerBoxDim_eq_zero_upperBoxDim_eq_one :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc 0 1 ∧ lowerBoxDim K = 0 ∧ upperBoxDim K = 1 := by
  set S : Set ℕ := ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial
  refine ⟨Real.ofDigits '' {a : ℕ → Fin 2 | ∀ m, m ∉ S → (a m : ℕ) = 0},
    isCompact_ofDigits_support 2 S, ?_,
    lowerBoxDim_ofDigits_iUnion_Ico_factorial one_lt_two,
    upperBoxDim_ofDigits_iUnion_Ico_factorial one_lt_two⟩
  rintro _ ⟨a, -, rfl⟩
  exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

end TauCeti

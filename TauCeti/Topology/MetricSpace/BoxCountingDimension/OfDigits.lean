/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.OfDigits
public import TauCeti.Topology.MetricSpace.BoxCountingDimension

import Mathlib.Order.Interval.Set.Fin
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.Real.OfDigits
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecificLimits.ENNReal
import TauCeti.Data.Fin.Extend
import TauCeti.Data.Finset.Update
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Box-counting dimensions of sets with restricted digit positions

For a base `b > 1` and a set `S ⊆ ℕ` of allowed digit positions, consider the compact subset of
`[0, 1]` consisting of all real numbers `Real.ofDigits a` whose base-`b` digits vanish outside
`S`. The allowed prefixes of length `n` number `b ^ #(S ∩ Iio n)`: they give a cover by sets of
diameter at most `b ^ (-n)`, and extending them by zeros produces a set of the same cardinality
whose distinct points are at distance at least `b ^ (-n)`.

Consequently the upper and lower box-counting dimensions of this set equal the upper and lower
natural densities of `S`, that is, the `limsup` and `liminf` of `#(S ∩ Iio n) / n` as `n → ∞`.
For the union of the factorial intervals `[(2k)!, (2k + 1)!)` these densities are `1` and `0`,
producing a compact subset of `[0, 1]` with lower box-counting dimension (and hence Hausdorff
dimension) `0` and upper box-counting dimension `1`. In particular, the two box-counting
dimensions can differ.

## Main results

* `Nat.coveringNumber_ofDigits_support_le`: upper bound `b ^ #(S ∩ Iio n)` on the covering number
  at radius `b ^ (-n)`.
* `TauCeti.pow_ncard_le_coveringNumber_ofDigits_support`: lower bound `b ^ #(S ∩ Iio n)` on the
  covering number at every radius `ε` with `2 * ε < b ^ (-n)`.
* `TauCeti.upperBoxDim_ofDigits_support` and `TauCeti.lowerBoxDim_ofDigits_support`: its upper
  and lower box-counting dimensions equal the upper and lower natural densities of `S`.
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

/-! ### Covering-number bounds -/

/-- The number of length-`n` base-`b` prefixes supported on `S` is `b ^ #(S ∩ Iio n)`. -/
private theorem encard_prefixSupport {b : ℕ} (hb : 0 < b) (S : Set ℕ) (n : ℕ) :
    ({p : Fin n → Fin b | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0}).encard =
      (b ^ (S ∩ Iio n).ncard : ℕ) := by
  classical
  let s : Finset (Fin n) := (Fin.val ⁻¹' S : Set (Fin n)).toFinset
  have hset : {p : Fin n → Fin b | ∀ i : Fin n, (i : ℕ) ∉ S → (p i : ℕ) = 0} =
      {p : Fin n → Fin b | ∀ i ∉ s, p i = ⟨0, hb⟩} := by
    ext p
    simp [s, Fin.ext_iff]
  have hcard : s.card = (S ∩ Iio n).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset,
      ← Set.ncard_image_of_injective _ Fin.val_injective,
      Set.image_preimage_eq_inter_range, Fin.range_val]
  rw [hset, s.encard_setOf_forall_notMem_eq (fun _ : Fin n ↦ (⟨0, hb⟩ : Fin b))]
  simp [hcard]

/-- At scale `b ^ (-n)`, the set of reals with base-`b` digits supported on `S` is covered by at
most `b ^ #(S ∩ Iio n)` points. -/
theorem _root_.Nat.coveringNumber_ofDigits_support_le (b : ℕ) (S : Set ℕ) (n : ℕ) :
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
  let g0 : ℕ → Fin b := fun _ ↦ ⟨0, hb⟩
  let ext0 : (Fin n → Fin b) → (ℕ → Fin b) := fun p ↦ Function.extend Fin.val p g0
  have hext_term : ∀ p i, i ≥ n → (ext0 p i : ℕ) = 0 := fun p i hi ↦ by
    simp [ext0, g0, Fin.extend_val_apply_of_le p g0 hi]
  have hsub : (fun p ↦ Real.ofDigits (ext0 p)) '' P ⊆
      Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0} := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨ext0 p, fun k hk ↦ ?_, rfl⟩
    by_cases hkn : k < n
    · have : ext0 p k = p ⟨k, hkn⟩ := Fin.val_injective.extend_apply p g0 ⟨k, hkn⟩
      simpa [this] using hp ⟨k, hkn⟩ hk
    · exact hext_term p k (not_lt.1 hkn)
  have hpair : P.Pairwise fun p p' ↦
      ((2 * ε : ℝ≥0) : ℝ≥0∞) < edist (Real.ofDigits (ext0 p)) (Real.ofDigits (ext0 p')) := by
    intro p _ p' _ hpne
    have hne : ext0 p ≠ ext0 p' := (Function.extend_injective Fin.val_injective g0).ne hpne
    have hdist : ((b : ℝ) ^ n)⁻¹ ≤ dist (Real.ofDigits (ext0 p)) (Real.ofDigits (ext0 p')) := by
      rw [Real.dist_eq]
      exact Real.inv_pow_le_abs_ofDigits_sub (hext_term p) (hext_term p') hne
    rw [edist_dist]
    calc ((2 * ε : ℝ≥0) : ℝ≥0∞) < (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hε
      _ = ENNReal.ofReal (((b : ℝ) ^ n)⁻¹) := by
          rw [← inv_pow, ← NNReal.coe_natCast b, ← NNReal.coe_inv, ← NNReal.coe_pow,
            ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (dist (Real.ofDigits (ext0 p)) (Real.ofDigits (ext0 p'))) :=
          ENNReal.ofReal_le_ofReal hdist
  have hsep : IsSeparated (2 * ε : ℝ≥0) ((fun p ↦ Real.ofDigits (ext0 p)) '' P) := hpair.image
  have hinj : InjOn (fun p ↦ Real.ofDigits (ext0 p)) P :=
    Set.injOn_iff_pairwise_ne.2 fun p hp p' hp' hne ↦
      edist_pos.1 ((zero_le (a := ((2 * ε : ℝ≥0) : ℝ≥0∞))).trans_lt (hpair hp hp' hne))
  calc ((b ^ (S ∩ Iio n).ncard : ℕ) : ℕ∞) = P.encard := (encard_prefixSupport hb S n).symm
    _ = ((fun p ↦ Real.ofDigits (ext0 p)) '' P).encard := (hinj.encard_image).symm
    _ ≤ packingNumber (2 * ε) _ := hsep.encard_le_packingNumber hsub
    _ ≤ externalCoveringNumber ε _ := packingNumber_two_mul_le_externalCoveringNumber ε _
    _ ≤ coveringNumber ε _ := externalCoveringNumber_le_coveringNumber ε _

/-! ### Box-counting dimensions via upper and lower natural density -/

private theorem inv_pow_inv_rpow_eq {b : ℕ} (hb : b ≠ 0) (m : ℕ) (d : ℝ≥0) :
    (((b : ℝ≥0)⁻¹ ^ m : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) = (b : ℝ≥0∞) ^ ((d : ℝ) * m) := by
  have hb0 : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hb
  rw [ENNReal.coe_pow, ENNReal.coe_inv hb0, ENNReal.coe_natCast,
    ENNReal.inv_pow, inv_inv, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]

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

/-- A density bound `#(S ∩ Iio n) / n ≤ d` turns into a covering-number bound at scale
`b ^ (-n)`. -/
private theorem coveringNumber_ofDigits_support_le_inv_rpow {b : ℕ} (hb : 1 < b) (S : Set ℕ)
    {n : ℕ} {d : ℝ≥0} (hn : ((S ∩ Iio n).ncard : ℝ≥0∞) / n ≤ d) :
    (coveringNumber ((b : ℝ≥0)⁻¹ ^ n)
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞) ≤
      (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by
  have hb0 : b ≠ 0 := by omega
  have hb1 : (1 : ℝ≥0∞) ≤ b := by exact_mod_cast hb.le
  have hle : ((S ∩ Iio n).ncard : ℝ) ≤ (d : ℝ) * n := by
    have : ((S ∩ Iio n).ncard : ℝ≥0∞) ≤ (d : ℝ≥0∞) * n :=
      (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.coe_ne_top)
        (Or.inl (ENNReal.natCast_ne_top n))).1 hn
    exact_mod_cast this
  calc (coveringNumber ((b : ℝ≥0)⁻¹ ^ n)
          (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞)
      ≤ ((b ^ (S ∩ Iio n).ncard : ℕ) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (Nat.coveringNumber_ofDigits_support_le b S n)
    _ = (b : ℝ≥0∞) ^ ((S ∩ Iio n).ncard : ℝ) := by norm_cast
    _ ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * n) := ENNReal.rpow_le_rpow_of_exponent_le hb1 hle
    _ = (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := (inv_pow_inv_rpow_eq hb0 n d).symm

/-- A covering-number bound at radius `ε` with `b ^ (-(n + k)) ≤ ε` and `2 * ε < b ^ (-n)` yields
the shifted density bound `#(S ∩ Iio n) / n ≤ d + d * k / n`. -/
private theorem ncard_inter_Iio_div_le_of_coveringNumber_le {b : ℕ} (hb : 1 < b) (S : Set ℕ)
    {n k : ℕ} {d ε : ℝ≥0} (h2ε : 2 * ε < (b : ℝ≥0)⁻¹ ^ n)
    (hε : (b : ℝ≥0)⁻¹ ^ (n + k) ≤ ε)
    (hcov : (coveringNumber ε
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞) ≤
      (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    ((S ∩ Iio n).ncard : ℝ≥0∞) / n ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * k / n := by
  have hb0 : b ≠ 0 := by omega
  have hb1 : (1 : ℝ≥0∞) < b := by exact_mod_cast hb
  have hpow : (b : ℝ≥0∞) ^ (S ∩ Iio n).ncard ≤ (b : ℝ≥0∞) ^ ((d : ℝ) * (n + k)) := by
    calc (b : ℝ≥0∞) ^ (S ∩ Iio n).ncard
        = ((b ^ (S ∩ Iio n).ncard : ℕ) : ℝ≥0∞) := by norm_cast
      _ ≤ (coveringNumber ε _ : ℝ≥0∞) := by
          exact_mod_cast pow_ncard_le_coveringNumber_ofDigits_support
            (zero_lt_one.trans hb) S n h2ε
      _ ≤ (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ) := hcov
      _ ≤ (((b : ℝ≥0)⁻¹ ^ (n + k) : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) := by gcongr
      _ = (b : ℝ≥0∞) ^ ((d : ℝ) * (n + k)) := by
          simpa [Nat.cast_add] using inv_pow_inv_rpow_eq hb0 (n + k) d
  exact ENNReal.natCast_div_le_add_mul_div_of_pow_le_rpow hb1 (ENNReal.natCast_ne_top b) hpow

/-- The upper box-counting dimension of the set of real numbers in `[0, 1]` whose base-`b` digits
vanish outside `S` equals the upper natural density of `S` (Bishop and Peres, Example 1.3.2). -/
theorem upperBoxDim_ofDigits_support {b : ℕ} (hb : 1 < b) (S : Set ℕ) :
    upperBoxDim (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) =
      limsup (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  set A := Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  have hpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  have hlt1 : (b : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  refine le_antisymm ?_ ?_
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hdlim, hdA⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hAd : upperBoxDim A ≤ d := by
      refine upperBoxDim_le_of_eventually_geometric_le_mul (c := 1) (r := (b : ℝ≥0)⁻¹)
        one_pos hpos hlt1 ENNReal.one_ne_top ?_
      filter_upwards [eventually_lt_of_limsup_lt hdlim] with n hn
      simpa using coveringNumber_ofDigits_support_le_inv_rpow hb S hn.le
    exact (hdA.trans_le hAd).false
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hAd, hdlim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hev := ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hpos hlt1).comp
      (tendsto_add_atTop_nat 2)).eventually (eventually_coveringNumber_le_of_upperBoxDim_lt hAd)
    have hbound : ∀ᶠ n in atTop, ρ n ≤ (d : ℝ≥0∞) + (d : ℝ≥0∞) * (2 : ℕ) / n := by
      filter_upwards [hev] with n hn
      exact ncard_inter_Iio_div_le_of_coveringNumber_le hb S
        (two_mul_inv_pow_add_two_lt hb n) le_rfl hn
    have hlim : Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) + (d : ℝ≥0∞) * (2 : ℕ) / n) atTop (𝓝 d) := by
      have hfin : (d : ℝ≥0∞) * (2 : ℕ) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top 2)
      simpa using tendsto_const_nhds.add (ENNReal.tendsto_const_div_atTop_nhds_zero_nat hfin)
    have hle : limsup ρ atTop ≤ (d : ℝ≥0∞) :=
      (limsup_le_limsup hbound).trans_eq hlim.limsup_eq
    exact (hdlim.trans_le hle).false

/-- A covering-number bound at a sufficiently small radius `ε` gives an upper bound on the
density `#(S ∩ Iio m) / m` at a large index `m`. -/
private theorem exists_ge_ncard_inter_Iio_div_lt_of_le {b : ℕ} (hb : 1 < b) (S : Set ℕ)
    {d : ℝ≥0} {D : ℝ≥0∞} {M : ℕ}
    (hM : ∀ m ≥ M, (d : ℝ≥0∞) + (d : ℝ≥0∞) * (3 : ℕ) / m < D)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hεhi : ε < (b : ℝ≥0)⁻¹ ^ (M + 3))
    (hcov : (coveringNumber ε
        (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) : ℝ≥0∞) ≤
      (ε : ℝ≥0∞)⁻¹ ^ (d : ℝ)) :
    ∃ m ≥ M, ((S ∩ Iio m).ncard : ℝ≥0∞) / m < D := by
  have hbpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  have hb1lt : (b : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (x := ε) hε0
    (hεhi.le.trans (pow_le_one₀ hbpos.le hb1lt.le)) hbpos hb1lt
  have hk1' : (b : ℝ≥0)⁻¹ ^ (k + 1) < ε := by exact_mod_cast hk1
  have hMk : M + 3 ≤ k + 1 := by
    have := (pow_lt_pow_iff_right_of_lt_one₀ hbpos hb1lt).1 (hk1'.trans hεhi)
    omega
  -- Use `j = k - 2` so that `2 * ε ≤ 2 * b^(-(j+2)) < b^(-j)` and `j ≥ M`.
  set j := k - 2
  have hkj : k = j + 2 := by omega
  have h2ε : 2 * ε < (b : ℝ≥0)⁻¹ ^ j := by
    calc 2 * ε ≤ 2 * (b : ℝ≥0)⁻¹ ^ (j + 2) := by rw [← hkj]; gcongr
      _ < (b : ℝ≥0)⁻¹ ^ j := two_mul_inv_pow_add_two_lt hb j
  have hεlo : (b : ℝ≥0)⁻¹ ^ (j + 3) ≤ ε := by
    rw [show j + 3 = k + 1 by omega]
    exact hk1'.le
  exact ⟨j, by omega, (ncard_inter_Iio_div_le_of_coveringNumber_le hb S h2ε hεlo hcov).trans_lt
    (hM j (by omega))⟩

/-- The lower box-counting dimension of the set of real numbers in `[0, 1]` whose base-`b` digits
vanish outside `S` equals the lower natural density of `S` (Bishop and Peres, Example 1.3.2). -/
theorem lowerBoxDim_ofDigits_support {b : ℕ} (hb : 1 < b) (S : Set ℕ) :
    lowerBoxDim (Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}) =
      liminf (fun n : ℕ ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n) atTop := by
  set A := Real.ofDigits '' {a : ℕ → Fin b | ∀ k, k ∉ S → (a k : ℕ) = 0}
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  have hbpos : (0 : ℝ≥0) < (b : ℝ≥0)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (zero_lt_one.trans hb))
  have hb1lt : (b : ℝ≥0)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hb)
  refine le_antisymm ?_ ?_
  · refine lowerBoxDim_le_iff.2 fun d hd ↦ ?_
    have hfreq : ∃ᶠ n in atTop, ρ n < d := frequently_lt_of_liminf_lt (by isBoundedDefault) hd
    have hgood : ∃ᶠ n in atTop,
        (coveringNumber ((b : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
          (((b : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ≥0∞)⁻¹ ^ (d : ℝ) :=
      hfreq.mono fun n hn ↦ coveringNumber_ofDigits_support_le_inv_rpow hb S hn.le
    exact (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one hbpos hb1lt).frequently hgood
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨d, hAd, hdlim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hle : liminf ρ atTop ≤ (d : ℝ≥0∞) := by
      refine (liminf_le_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun D hD ↦ ?_
      have hfreq := frequently_coveringNumber_le_of_lowerBoxDim_lt hAd
      have hlim : Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) + (d : ℝ≥0∞) * (3 : ℕ) / n) atTop (𝓝 d) := by
        have hfin : (d : ℝ≥0∞) * (3 : ℕ) ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top 3)
        simpa using tendsto_const_nhds.add (ENNReal.tendsto_const_div_atTop_nhds_zero_nat hfin)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hlim.eventually_lt_const hD)
      rw [frequently_atTop]
      intro N
      set M := max N N₀
      have hmem : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ∈ Ioo 0 ((b : ℝ≥0)⁻¹ ^ (M + 3)) :=
        Ioo_mem_nhdsGT (pow_pos hbpos (M + 3))
      obtain ⟨ε, hcov, hε0, hεhi⟩ := (hfreq.and_eventually hmem).exists
      obtain ⟨j, hj, hρj⟩ := exists_ge_ncard_inter_Iio_div_lt_of_le hb S
        (fun m hm ↦ hN₀ m (by omega)) hε0 hεhi hcov
      exact ⟨j, by omega, hρj⟩
    exact (hdlim.trans_le hle).false

/-! ### The factorial-interval example -/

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
  let v : ℕ → ℕ := fun k ↦ (2 * k + 1).factorial
  have hv : Tendsto v atTop atTop :=
    factorial_tendsto_atTop.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega)
      tendsto_id)
  have hρge : ∀ k : ℕ, ((2 * k : ℕ) : ℝ≥0∞) / ((2 * k : ℕ) + 1) ≤ ρ (v k) := fun k ↦ by
    have hsub : Ico (2 * k).factorial (v k) ⊆ S ∩ Iio (v k) := fun x hx ↦
      ⟨mem_iUnion.2 ⟨k, hx⟩, hx.2⟩
    have hcard : (2 * k) * (2 * k).factorial ≤ (S ∩ Iio (v k)).ncard := by
      calc (2 * k) * (2 * k).factorial
          = v k - (2 * k).factorial := by
            simp only [v, Nat.factorial_succ]
            rw [add_mul, one_mul, Nat.add_sub_cancel]
        _ = (Ico (2 * k).factorial (v k)).ncard := (ncard_Ico_nat _ _).symm
        _ ≤ (S ∩ Iio (v k)).ncard := ncard_le_ncard hsub ((finite_Iio _).subset inter_subset_right)
    have hfac0 : ((2 * k).factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
    have hfactop : ((2 * k).factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc ((2 * k : ℕ) : ℝ≥0∞) / ((2 * k : ℕ) + 1)
        = (((2 * k : ℕ) : ℝ≥0∞) * (2 * k).factorial) /
            ((((2 * k : ℕ) : ℝ≥0∞) + 1) * (2 * k).factorial) := by
          rw [ENNReal.mul_div_mul_right _ _ hfac0 hfactop]
      _ = (((2 * k) * (2 * k).factorial : ℕ) : ℝ≥0∞) / v k := by
          simp only [v, Nat.factorial_succ]; push_cast; rfl
      _ ≤ ρ (v k) := ENNReal.div_le_div_right (by exact_mod_cast hcard) _
  have htend : Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ≥0∞) / ((2 * k : ℕ) + 1)) atTop (𝓝 1) :=
    (ENNReal.tendsto_natCast_div_add_atTop ENNReal.one_ne_top).comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id)
  have hge : 1 ≤ limsup ρ atTop :=
    htend.limsup_eq.symm.le.trans
      ((limsup_le_limsup (Eventually.of_forall hρge)).trans (hv.limsup_comp_le_limsup (u := ρ)))
  exact le_antisymm hle hge

/-- The union `⋃ k, [(2k)!, (2k + 1)!)` has lower natural density `0`. -/
theorem liminf_ncard_inter_Iio_div_iUnion_Ico_factorial :
    liminf (fun n : ℕ ↦
      (((⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial) ∩ Iio n).ncard : ℝ≥0∞) / n)
      atTop = 0 := by
  set S : Set ℕ := ⋃ k : ℕ, Ico (2 * k).factorial (2 * k + 1).factorial
  set ρ : ℕ → ℝ≥0∞ := fun n ↦ ((S ∩ Iio n).ncard : ℝ≥0∞) / n
  let v : ℕ → ℕ := fun k ↦ (2 * k + 2).factorial
  have hv : Tendsto v atTop atTop :=
    factorial_tendsto_atTop.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 2 by omega)
      tendsto_id)
  have hρle : ∀ k : ℕ, ρ (v k) ≤ ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦ by
    have hsub : S ∩ Iio (v k) ⊆ Iio (2 * k + 1).factorial := by
      rintro x ⟨hxS, hxn⟩
      obtain ⟨j, hj1, hj2⟩ := mem_iUnion.1 hxS
      by_cases hjk : j ≤ k
      · exact hj2.trans_le (Nat.factorial_le (by omega))
      · have : v k ≤ (2 * j).factorial := Nat.factorial_le (by omega)
        exact False.elim ((this.trans hj1).not_gt hxn)
    have hcard : (S ∩ Iio (v k)).ncard ≤ (2 * k + 1).factorial :=
      (ncard_le_ncard hsub (finite_Iio _)).trans_eq (ncard_Iio_nat _)
    have hfac0 : ((2 * k + 1).factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
    have hfactop : ((2 * k + 1).factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc ρ (v k) ≤ ((2 * k + 1).factorial : ℝ≥0∞) / v k :=
          ENNReal.div_le_div_right (by exact_mod_cast hcard) _
      _ = (1 * ((2 * k + 1).factorial : ℝ≥0∞)) /
            ((2 * k + 2 : ℕ) * ((2 * k + 1).factorial : ℝ≥0∞)) := by
          simp only [v, Nat.factorial_succ]; push_cast; rw [add_assoc]; norm_num
      _ = ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_div_mul_right _ _ hfac0 hfactop, one_div]
  have hinv : Tendsto (fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 2 by omega) tendsto_id)
  refine le_antisymm ?_ bot_le
  exact (hv.liminf_le_liminf_comp.trans (liminf_le_liminf (Eventually.of_forall hρle))).trans_eq
    hinv.liminf_eq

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
    Nat.isCompact_ofDigits_support 2 S, ?_,
    lowerBoxDim_ofDigits_iUnion_Ico_factorial one_lt_two,
    upperBoxDim_ofDigits_iUnion_Ico_factorial one_lt_two⟩
  rintro _ ⟨a, -, rfl⟩
  exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

end TauCeti

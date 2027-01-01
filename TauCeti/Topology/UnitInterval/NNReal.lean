/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.UnitInterval
import TauCeti.Topology.Order.LeftRightLim

/-!
# The unit interval inside the nonnegative reals

Facts about `unitInterval.toNNReal : I → ℝ≥0`, the inclusion of the unit interval into the
nonnegative reals: it is a strictly increasing isometry with range `[0, 1]`, it sends the closed
interval `[a, b]` onto the closed interval with the same end points, it sends the reversal `σ s` to
`1 - s`, and clamping a real `t` to the unit interval with `Set.projIcc` and reading it back in
`ℝ≥0` gives `min t.toNNReal 1` (so `min t 1` for `t : ℝ≥0`).
For `T : ℝ≥0`, the map `s ↦ T * toNNReal s` has range `[0, T]` (`unitInterval.range_mul_toNNReal`).
It sends the left neighbourhoods of a point to those of its image
(`unitInterval.map_toNNReal_nhdsLT`), so left limits commute with precomposition by it
(`unitInterval.leftLim_comp_toNNReal`).
As an order isomorphism onto `[0, 1] ⊆ ℝ≥0` it is `unitInterval.orderIsoIic`.
Comparisons between its values reduce to the unit interval by `simp`, with
`unitInterval.toNNReal_le_toNNReal`, `unitInterval.toNNReal_lt_toNNReal` and
`unitInterval.toNNReal_inj`.
The lemma `unitInterval.coe_toNNReal_symm` computes the reversal after coercion to `ℝ≥0∞`.
In `ℝ≥0∞`, the number `ENNReal.ofReal s` vanishes only for `s = 0`
(`unitInterval.ofReal_eq_zero_iff`), and `ENNReal.ofReal (1 - s)` only for `s = 1`
(`unitInterval.ofReal_one_sub_eq_zero_iff`).
The times of the half-line whose clamping lies in a dense set containing `1` are dense
(`Dense.preimage_projIcc_coe_nnreal`).
The nonnegative real formulas let paths parametrized by the unit interval be reparametrized
by a nonnegative time, as in
`TauCeti.Topology.PathSpace.Moore.Comparison.Basic`.
-/

public section

open scoped NNReal ENNReal Topology
open Filter Set

namespace unitInterval

/-- The inclusion of the unit interval into the half-line is strictly increasing. -/
theorem strictMono_toNNReal : StrictMono toNNReal := fun _ _ h ↦ h

/-- The inclusion of the unit interval into `ℝ≥0` preserves and reflects `≤`. -/
@[simp]
theorem toNNReal_le_toNNReal {s t : I} : toNNReal s ≤ toNNReal t ↔ s ≤ t :=
  strictMono_toNNReal.le_iff_le

/-- The inclusion of the unit interval into `ℝ≥0` preserves and reflects `<`. -/
@[simp]
theorem toNNReal_lt_toNNReal {s t : I} : toNNReal s < toNNReal t ↔ s < t :=
  strictMono_toNNReal.lt_iff_lt

/-- The inclusion of the unit interval into `ℝ≥0` is injective. -/
@[simp]
theorem toNNReal_inj {s t : I} : toNNReal s = toNNReal t ↔ s = t :=
  strictMono_toNNReal.injective.eq_iff

/-- The image in `ℝ≥0` of a point of the unit interval is less than `1` exactly when the point
is. -/
@[simp]
theorem toNNReal_lt_one_iff {s : I} : toNNReal s < 1 ↔ s < 1 := by
  rw [← toNNReal_one, toNNReal_lt_toNNReal]

/-- The image in `ℝ≥0` of a point of the unit interval is at least `1` exactly when the point
is. -/
@[simp]
theorem one_le_toNNReal_iff {s : I} : 1 ≤ toNNReal s ↔ 1 ≤ s := by
  rw [← toNNReal_one, toNNReal_le_toNNReal]

/-- The inclusion of the unit interval into the half-line preserves distances. -/
theorem isometry_toNNReal : Isometry toNNReal :=
  Isometry.of_dist_eq fun s t ↦ by
    rw [NNReal.dist_eq, coe_toNNReal, coe_toNNReal, Subtype.dist_eq, Real.dist_eq]

/-- The inclusion of the unit interval into `ℝ≥0` takes values at most one. -/
@[simp]
theorem toNNReal_le_one (s : I) : toNNReal s ≤ 1 :=
  NNReal.coe_le_one.1 (le_one s)

/-- The times of the half-line that come from the unit interval are those up to `1`. -/
theorem mem_range_toNNReal {t : ℝ≥0} : t ∈ range toNNReal ↔ t ≤ 1 :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ toNNReal_le_one s, fun ht ↦ ⟨⟨t, t.coe_nonneg, by exact_mod_cast ht⟩, rfl⟩⟩

/-- The multiples `T * s` of the points `s` of the unit interval are exactly the times of the
half-line up to `T`. -/
theorem range_mul_toNNReal (T : ℝ≥0) : range (fun s ↦ T * toNNReal s) = Iic T := by
  have h : range toNNReal = Icc 0 1 := by
    ext t
    rw [mem_range_toNNReal, mem_Icc, and_iff_right zero_le]
  rw [range_comp' (T * ·) toNNReal, h, image_mul_left_Icc zero_le zero_le_one, mul_zero, mul_one,
    ← bot_eq_zero, Icc_bot]

/-- The inclusion of the unit interval into the half-line sends the left neighbourhoods of `t` to
the left neighbourhoods of its image. -/
@[simp]
theorem map_toNNReal_nhdsLT (t : I) : map toNNReal (𝓝[<] t) = 𝓝[<] (toNNReal t) := by
  have h0 : toNNReal ⊥ = ⊥ := toNNReal_zero
  rw [isometry_toNNReal.isUniformInducing.isInducing.map_nhdsWithin_eq, ← Ico_bot,
    toNNReal_continuous.image_Ico_of_strictMono strictMono_toNNReal, h0, Ico_bot]

/-- **The left limit commutes with precomposition by the inclusion of the unit interval into the
half-line**: `leftLim (x ∘ toNNReal) t = leftLim x (toNNReal t)`, including when the left limit does
not exist and both sides take the fallback value. -/
theorem leftLim_comp_toNNReal {E : Type*} [TopologicalSpace E] (x : ℝ≥0 → E) (t : I) :
    Function.leftLim (x ∘ toNNReal) t = Function.leftLim x (toNNReal t) :=
  TauCeti.leftLim_eq_of_map_eq (by rw [← map_toNNReal_nhdsLT, map_map]) rfl

/-- The unit interval as the interval `[0, 1]` of `ℝ≥0`. -/
noncomputable def orderIsoIic : I ≃o Iic (1 : ℝ≥0) :=
  (orderIsoOfEq _ _ (by rw [NNReal.coe_one])).trans (NNReal.orderIsoIccZeroCoe 1)

/-- The order isomorphism from the unit interval onto `[0, 1] ⊆ ℝ≥0` is the inclusion. -/
@[simp]
theorem coe_orderIsoIic_apply (s : I) : (orderIsoIic s : ℝ≥0) = toNNReal s := by
  ext
  rw [orderIsoIic, OrderIso.trans_apply, NNReal.orderIsoIccZeroCoe_apply_coe_coe,
    orderIsoOfEq_apply, coe_toNNReal]

/-- The point of the unit interval corresponding to `t ∈ [0, 1] ⊆ ℝ≥0` is `t`, read back
in `ℝ≥0`. -/
@[simp]
theorem toNNReal_orderIsoIic_symm_apply (t : Iic (1 : ℝ≥0)) :
    toNNReal (orderIsoIic.symm t) = t := by
  rw [← coe_orderIsoIic_apply, OrderIso.apply_symm_apply]

/-- The inclusion of the unit interval into `ℝ≥0` sends the closed interval `[a, b]` onto the closed
interval with the same end points. -/
@[simp]
theorem image_toNNReal_Icc (a b : I) : toNNReal '' Icc a b = Icc (toNNReal a) (toNNReal b) :=
  toNNReal_continuous.image_Icc_of_strictMono strictMono_toNNReal

/-- The inclusion of the unit interval into `ℝ≥0` sends the reversal `σ s` to `1 - s`. -/
theorem toNNReal_symm (s : I) : toNNReal (σ s) = 1 - toNNReal s :=
  eq_tsub_of_add_eq (toNNReal_symm_add_toNNReal s)

/-- The reversal `σ s`, read in `ℝ≥0∞`, is `ENNReal.ofReal (1 - (s : ℝ))`.
Not a simp rule: keeping the coercion lets `ENNReal.toNNReal_coe` simplify Bernoulli atom masses. -/
theorem coe_toNNReal_symm (s : I) : (toNNReal (σ s) : ℝ≥0∞) = ENNReal.ofReal (1 - (s : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_toNNReal, coe_symm_eq]

/-- A point of the unit interval, read in `ℝ≥0∞`, is `0` exactly when the point is. -/
theorem ofReal_eq_zero_iff {s : I} : ENNReal.ofReal s = 0 ↔ s = 0 := by
  rw [ENNReal.ofReal_eq_zero, (nonneg s).ge_iff_eq', Icc.coe_eq_zero]

/-- For a point `s` of the unit interval, `1 - s`, read in `ℝ≥0∞`, is `0` exactly when `s` is
`1`. -/
theorem ofReal_one_sub_eq_zero_iff {s : I} : ENNReal.ofReal (1 - s) = 0 ↔ s = 1 := by
  rw [← coe_symm_eq, ofReal_eq_zero_iff, symm_eq_zero]

/-- Clamping a real `t` to the unit interval, read back in `ℝ≥0`, is `min t.toNNReal 1`. -/
@[simp]
theorem toNNReal_projIcc (t : ℝ) :
    toNNReal (projIcc 0 1 zero_le_one t) = min t.toNNReal 1 := by
  ext
  simp only [coe_toNNReal, coe_projIcc, NNReal.coe_min, Real.coe_toNNReal', NNReal.coe_one]
  grind

end unitInterval

open unitInterval in
/-- If `S` is dense in the unit interval and contains `1`, the times `t : ℝ≥0` whose clamping
`min t 1` lies in `S` are dense in the half-line. -/
theorem Dense.preimage_projIcc_coe_nnreal {S : Set I} (hS : Dense S) (h1 : 1 ∈ S) :
    Dense ((fun t : ℝ≥0 ↦ projIcc (0 : ℝ) 1 zero_le_one t) ⁻¹' S) := by
  refine dense_iff_inter_open.2 fun U hU ⟨t, ht⟩ ↦ ?_
  rcases le_total t 1 with ht1 | ht1
  · obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 ht1
    obtain ⟨u, huU, huS⟩ := hS.inter_open_nonempty _
      (hU.preimage unitInterval.toNNReal_continuous) ⟨s, ht⟩
    exact ⟨unitInterval.toNNReal u, huU, by simpa using huS⟩
  · have hp : projIcc (0 : ℝ) 1 zero_le_one t = 1 := projIcc_eq_one.2 (by exact_mod_cast ht1)
    exact ⟨t, ht, by rwa [mem_preimage, hp]⟩

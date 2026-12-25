/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.Topology.Algebra.InfiniteSum.IntegralCoefficients

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The `X`-adic norm on Laurent series

For a field `K`, Mathlib equips `K⸨X⸩` with its `X`-adic valuation, for which it is complete.
This file packages the associated normed-field structure `‖f‖ = 2 ^ (-ord f)` as the named
structure `TauCeti.LaurentSeries.xAdicNormedField`, deliberately not an instance, since the base
`2` is a choice. Its uniform structure is the `X`-adic one, so it is complete and ultrametric.

A power series has norm at most one, and `X` has norm `1 / 2`, so every power series is the
convergent sum of its monomials (`TauCeti.LaurentSeries.xAdicNormedField_hasSum_coe`). In
particular, evaluating an integral power series at `X` by `TauCeti.evalIntSeries` recovers the
series itself (`TauCeti.LaurentSeries.evalIntSeries_xAdicNormedField`). This lets constructions
made over complete non-archimedean fields with a parameter of norm less than one, such as the
specialized Tate curve, be compared with formal constructions over `K⸨X⸩`.

## Main definitions

* `TauCeti.LaurentSeries.xAdicNormedField`: the `X`-adic normed-field structure on `K⸨X⸩`.

## Main results

* `TauCeti.LaurentSeries.xAdicNormedField_norm_eq`: `‖f‖ = 2 ^ (-ord f)` for `f ≠ 0`.
* `TauCeti.LaurentSeries.xAdicNormedField_hasSum_coe`: a power series is the sum of its
  monomials.
* `TauCeti.LaurentSeries.evalIntSeries_xAdicNormedField`: evaluation of integral power series at
  `X` is the coefficientwise cast into `K⸨X⸩`.
-/

public section

open scoped LaurentSeries PowerSeries WithZero
open PowerSeries Filter Topology

namespace TauCeti.LaurentSeries

variable (K : Type*) [Field K]

/-- The rank-one structure of the `X`-adic valuation of `K⸨X⸩` which sends `X` to `1 / 2`. -/
@[expose, implicit_reducible]
noncomputable def xAdicRankOne : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two

/-- The `X`-adic normed-field structure on `K⸨X⸩`, with `‖f‖ = 2 ^ (-ord f)`. -/
@[expose, implicit_reducible]
noncomputable def xAdicNormedField : NormedField K⸨X⸩ :=
  letI := xAdicRankOne K
  Valued.toNormedField K⸨X⸩ ℤᵐ⁰

variable {K}

/-- A nonzero Laurent series has `X`-adic norm `2 ^ (-ord f)`. -/
theorem xAdicNormedField_norm_eq {f : K⸨X⸩} (hf : f ≠ 0) :
    letI := xAdicNormedField K
    ‖f‖ = (2 : ℝ) ^ (-f.order) := by
  let _ := xAdicRankOne K
  have h :=
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (_root_.LaurentSeries.valuation_surjective K) f
  -- The norm of `Valued.toNormedField` is the rank-one map applied to the valuation; for the
  -- rank-one structure of `Valuation.IsRankOneDiscrete.rankOne` this map is, by definition,
  -- `WithZeroMulInt.toNNReal` after the identification of the value group with `ℤᵐ⁰`.
  change ((WithZeroMulInt.toNNReal two_ne_zero
    (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt _ (Valued.v.restrict f)) :
      NNReal) : ℝ) = _
  rw [h, valuation_eq_exp_neg_order hf, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
    WithZero.log_exp, NNReal.coe_zpow, NNReal.coe_ofNat]

/-- The closed unit ball of the `X`-adic norm is the unit ball of the valuation. -/
theorem xAdicNormedField_norm_le_one_iff {f : K⸨X⸩} :
    letI := xAdicNormedField K
    ‖f‖ ≤ 1 ↔ Valued.v f ≤ 1 :=
  letI := xAdicRankOne K
  Valued.toNormedField.norm_le_one_iff

/-- `K⸨X⸩` is complete for the `X`-adic norm. -/
theorem xAdicNormedField_completeSpace :
    letI := xAdicNormedField K
    CompleteSpace K⸨X⸩ :=
  inferInstance

/-- The `X`-adic norm is ultrametric. -/
theorem xAdicNormedField_isUltrametricDist :
    letI := xAdicNormedField K
    IsUltrametricDist K⸨X⸩ := by
  let _ := xAdicRankOne K
  exact (inferInstance :
    @IsUltrametricDist K⸨X⸩ (Valued.toNormedField K⸨X⸩ ℤᵐ⁰).toPseudoMetricSpace.toDist)

/-- A power series has `X`-adic norm at most one. -/
theorem xAdicNormedField_norm_coe_le_one (g : K⟦X⟧) :
    letI := xAdicNormedField K
    ‖(g : K⸨X⸩)‖ ≤ 1 :=
  xAdicNormedField_norm_le_one_iff.mpr
    ((_root_.LaurentSeries.val_le_one_iff_eq_coe K _).mpr ⟨g, rfl⟩)

/-- A nonzero constant has `X`-adic norm one. -/
theorem xAdicNormedField_norm_C {c : K} (hc : c ≠ 0) :
    letI := xAdicNormedField K
    ‖(HahnSeries.C c : K⸨X⸩)‖ = 1 := by
  rw [xAdicNormedField_norm_eq (by simpa using hc), HahnSeries.order_C, neg_zero, zpow_zero]

/-- The variable has `X`-adic norm `1 / 2`. -/
theorem xAdicNormedField_norm_X :
    letI := xAdicNormedField K
    ‖((X : K⟦X⟧) : K⸨X⸩)‖ = 2⁻¹ := by
  rw [xAdicNormedField_norm_eq (by simp), PowerSeries.coe_X, HahnSeries.order_single one_ne_zero]
  norm_num

/-- A power series is the `X`-adically convergent sum of its monomials. -/
theorem xAdicNormedField_hasSum_coe (g : K⟦X⟧) :
    letI := xAdicNormedField K
    HasSum (fun n ↦ ((monomial n (coeff n g) : K⟦X⟧) : K⸨X⸩)) (g : K⸨X⸩) := by
  let _ := xAdicNormedField K
  have hX : ‖((X : K⟦X⟧) : K⸨X⸩)‖ < 1 := by rw [xAdicNormedField_norm_X]; norm_num
  have hle (c : K) (n : ℕ) :
      ‖((monomial n c : K⟦X⟧) : K⸨X⸩)‖ ≤ ‖((X : K⟦X⟧) : K⸨X⸩)‖ ^ n := by
    rw [monomial_eq_C_mul_X_pow, map_mul, map_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (xAdicNormedField_norm_coe_le_one _)
  have hs : Summable fun n ↦ ‖((monomial n (coeff n g) : K⟦X⟧) : K⸨X⸩)‖ :=
    (summable_geometric_of_lt_one (norm_nonneg _) hX).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ hle _ n
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hX)
  have hsum : ∑ i ∈ Finset.range n, ((monomial i (coeff i g) : K⟦X⟧) : K⸨X⸩) =
      ((trunc n g : K⟦X⟧) : K⸨X⸩) := by
    rw [← map_sum, ← Polynomial.eval₂_C_X_eq_coe, eval₂_trunc_eq_sum_range]
    simp only [monomial_eq_C_mul_X_pow]
  have hdiff : (g : K⸨X⸩) - ((trunc n g : K⟦X⟧) : K⸨X⸩) =
      ((X : K⟦X⟧) : K⸨X⸩) ^ n * ((mk fun i ↦ coeff (i + n) g : K⟦X⟧) : K⸨X⸩) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (eq_X_pow_mul_shift_add_trunc n g)
    rw [map_add, map_mul, map_pow] at h
    rw [sub_eq_iff_eq_add]
    exact h
  rw [hsum, norm_sub_rev, hdiff, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (xAdicNormedField_norm_coe_le_one _)

/-- The variable lies in the open unit ball of the `X`-adic norm. -/
theorem xAdicNormedField_norm_X_lt_one :
    letI := xAdicNormedField K
    ‖((X : K⟦X⟧) : K⸨X⸩)‖ < 1 := by
  rw [xAdicNormedField_norm_X]; norm_num

/-- The unit `X` lies in the open unit ball of the `X`-adic norm. -/
theorem xAdicNormedField_norm_unitX_lt_one :
    letI := xAdicNormedField K
    ‖((unitX : K⸨X⸩ˣ) : K⸨X⸩)‖ < 1 := by
  simpa using xAdicNormedField_norm_X_lt_one (K := K)

/-- Evaluating an integral power series at `X`, for the `X`-adic norm, gives back the series
with its coefficients cast into `K`. -/
theorem evalIntSeries_xAdicNormedField :
    letI := xAdicNormedField K
    evalIntSeries ((X : K⟦X⟧) : K⸨X⸩) xAdicNormedField_norm_X_lt_one =
      (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (Int.castRingHom K)) := by
  let _ := xAdicNormedField K
  refine RingHom.ext fun f ↦ ?_
  rw [evalIntSeries_apply, RingHom.comp_apply]
  have h : HasSum (fun n : ℕ ↦ ((coeff n f : ℤ) : K⸨X⸩) * ((X : K⟦X⟧) : K⸨X⸩) ^ n)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map (Int.castRingHom K) f)) := by
    convert xAdicNormedField_hasSum_coe (PowerSeries.map (Int.castRingHom K) f) using 1
    funext n
    simp [monomial_eq_C_mul_X_pow]
  exact h.tsum_eq

end TauCeti.LaurentSeries

end

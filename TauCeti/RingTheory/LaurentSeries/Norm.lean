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

import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# The `X`-adic norm on Laurent series

For a field `K`, Mathlib equips `K⸨X⸩` with its `X`-adic valuation, for which it is complete.
This file packages the associated normed-field structure `‖f‖ = 2 ^ (-ord f)` as the named
structure `TauCeti.LaurentSeries.xAdicNormedField`, deliberately not an instance, since the base
`2` is a choice. Its uniform structure is the `X`-adic one, so it is complete and ultrametric.

A power series has norm at most one, and `X` has norm `1 / 2`. Evaluating an integral power series
at `X` by `TauCeti.evalIntSeries` recovers the series itself
(`TauCeti.LaurentSeries.xAdicNormedField_evalIntSeries_coe_X`). This lets constructions made over
complete non-archimedean fields with a parameter of norm less than one, such as the specialized
Tate curve, be compared with formal constructions over `K⸨X⸩`.

## Main definitions

* `TauCeti.LaurentSeries.xAdicNormedField`: the `X`-adic normed-field structure on `K⸨X⸩`.

## Main results

* `TauCeti.LaurentSeries.xAdicNormedField_norm_eq`: `‖f‖ = 2 ^ (-ord f)` for `f ≠ 0`.
* `TauCeti.LaurentSeries.xAdicNormedField_evalIntSeries_coe_X`: evaluation of integral power
  series at `X` is the coefficientwise cast into `K⸨X⸩`.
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

/-- The `X`-adic normed-field structure on `K⸨X⸩`, with `‖f‖ = 2 ^ (-ord f)`. Its uniform structure
is by definition that of the `X`-adic valuation on `K⸨X⸩`. The definition is exposed so that
convergence statements for the valuation topology, such as `PowerSeries.hasSum_coe_monomial`, apply
to this norm as they stand. -/
@[expose, implicit_reducible]
noncomputable def xAdicNormedField : NormedField K⸨X⸩ :=
  letI := xAdicRankOne K
  Valued.toNormedField K⸨X⸩ ℤᵐ⁰

variable {K}

/-- The rank-one map of `xAdicRankOne` identifies the value group with `ℤᵐ⁰` and then sends
`WithZero.exp 1` to `2`. -/
private theorem hom_xAdicRankOne_apply (x : (Valued.v : Valuation K⸨X⸩ ℤᵐ⁰).ValueGroup₀) :
    (xAdicRankOne K).hom _ x = WithZeroMulInt.toNNReal two_ne_zero
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt Valued.v x) := (rfl)

/-- A nonzero Laurent series has `X`-adic norm `2 ^ (-ord f)`. -/
theorem xAdicNormedField_norm_eq {f : K⸨X⸩} (hf : f ≠ 0) :
    letI := xAdicNormedField K
    ‖f‖ = (2 : ℝ) ^ (-f.order) := by
  let _ := xAdicRankOne K
  have h :=
    Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_restrict_apply_of_surjective
      (_root_.LaurentSeries.valuation_surjective K) f
  rw [Valued.toNormedField.norm_def, hom_xAdicRankOne_apply, h, valuation_eq_exp_neg_order hf,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    NNReal.coe_zpow, NNReal.coe_ofNat]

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
  -- by construction of `Valued.toNormedField` the uniformity is that of the valuation
  inferInstance

/-- The `X`-adic norm is ultrametric. -/
theorem xAdicNormedField_isUltrametricDist :
    letI := xAdicNormedField K
    IsUltrametricDist K⸨X⸩ := by
  let _ := xAdicRankOne K
  -- the ascription unfolds `xAdicNormedField` to `Valued.toNormedField`, for which Mathlib has the
  -- instance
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

/-- For `M ≥ 1` the unit `X ^ M` lies in the open unit ball of the `X`-adic norm. -/
theorem xAdicNormedField_norm_unitX_pow_lt_one (M : ℕ) [NeZero M] :
    letI := xAdicNormedField K
    ‖((unitX ^ M : K⸨X⸩ˣ) : K⸨X⸩)‖ < 1 := by
  let _ := xAdicNormedField K
  rw [Units.val_pow_eq_pow_val, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) xAdicNormedField_norm_unitX_lt_one (NeZero.ne M)

/-- Evaluating an integral power series at `X`, for the `X`-adic norm, gives back the series
with its coefficients cast into `K`. -/
theorem xAdicNormedField_evalIntSeries_coe_X :
    letI := xAdicNormedField K
    evalIntSeries ((X : K⟦X⟧) : K⸨X⸩) xAdicNormedField_norm_X_lt_one =
      (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (Int.castRingHom K)) := by
  let _ := xAdicNormedField K
  refine RingHom.ext fun f ↦ ?_
  rw [evalIntSeries_apply, RingHom.comp_apply]
  have h : HasSum (fun n : ℕ ↦ ((coeff n f : ℤ) : K⸨X⸩) * ((X : K⟦X⟧) : K⸨X⸩) ^ n)
      (HahnSeries.ofPowerSeries ℤ K (PowerSeries.map (Int.castRingHom K) f)) := by
    convert (PowerSeries.map (Int.castRingHom K) f).hasSum_coe_monomial using 1
    funext n
    simp [monomial_eq_C_mul_X_pow]
  exact h.tsum_eq

end TauCeti.LaurentSeries

end

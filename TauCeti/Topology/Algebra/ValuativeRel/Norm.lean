/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent
import Mathlib.Analysis.Normed.Field.Ultra
import TauCeti.Topology.Algebra.Valued.NormedValued

/-!
# A norm and a valuative relation defining the same topology

Let `K` be a normed field that also carries a valuative relation, and suppose the norm topology
is the valuative topology (`IsValuativeTopology K`). This is the situation of a nonarchimedean
local field presented with an absolute value, for instance `ℚ_[p]`: Mathlib states the local field
axioms (`IsNonarchimedeanLocalField`) for the valuative relation, while analytic constructions
such as power series evaluation use the norm.

When the value group is archimedean (the valuation has rank at most one, as for every
nonarchimedean local field), the two unit balls agree. Both open unit balls are the set of
topologically nilpotent elements: for the norm by `tendsto_pow_atTop_nhds_zero_iff_norm_lt_one`,
and for the valuation by `TauCeti.isTopologicallyNilpotent_iff_valuation_lt_one`. Passing to
inverses turns this into the statement for the closed unit balls, so the valuation ring of the
norm is the valuation ring `𝒪[K]` of the valuative relation. In particular the natural numbers have
norm at most `1`, so the norm is ultrametric.

The rank hypothesis cannot be dropped. On `k((s))((t))` with its rank-two valuation, in which `t`
is infinitely small compared with `s`, the valuative topology is the `t`-adic topology, yet `s` has
valuation `< 1` and `t`-adic norm `1`. Without it one inclusion remains: the valuation ring `𝒪[K]`
lies in the closed unit ball of the norm.

## Main results

* `TauCeti.norm_le_one_of_valuation_le_one`: the valuation ring lies in the closed unit ball of the
  norm, for a valuation of any rank.
* `TauCeti.valuation_lt_one_iff_norm_lt_one`: the open unit balls agree.
* `TauCeti.valuation_le_one_iff_norm_le_one`: the closed unit balls agree.
* `TauCeti.isUltrametricDist_of_isValuativeTopology`: the norm is ultrametric.
* `TauCeti.valued_integer_eq_integer`: the valuation ring of the norm is `𝒪[K]`.
-/

public section

open ValuativeRel

namespace TauCeti

/-- **The open unit balls of the norm and of the valuation agree** when the norm topology is the
valuative topology and the value group is archimedean: both are the topologically nilpotent
elements. -/
theorem valuation_lt_one_iff_norm_lt_one {R : Type*} [NormedCommRing R] [NormMulClass R]
    [ValuativeRel R] [IsValuativeTopology R] [MulArchimedean (ValueGroupWithZero R)] {x : R} :
    valuation R x < 1 ↔ ‖x‖ < 1 :=
  isTopologicallyNilpotent_iff_valuation_lt_one.symm.trans
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one

variable {K : Type*} [NormedField K] [ValuativeRel K] [IsValuativeTopology K]

/-- **The valuation ring lies in the closed unit ball of the norm** when the norm topology is the
valuative topology, for a valuation of any rank. -/
theorem norm_le_one_of_valuation_le_one {x : K} (hx : valuation K x ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! h
  -- The inverse of an element of norm greater than `1` is topologically nilpotent.
  have hinv : IsTopologicallyNilpotent x⁻¹ :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 (norm_inv x ▸ inv_lt_one_of_one_lt₀ h)
  have hx₀ : x ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
  have hlt := hinv.valuation_lt_one
  rw [map_inv₀, inv_lt_one₀ ((valuation K).pos_iff.2 hx₀)] at hlt
  exact hx.not_gt hlt

variable [MulArchimedean (ValueGroupWithZero K)]

/-- **The closed unit balls of the norm and of the valuation agree** when the norm topology is the
valuative topology and the value group is archimedean. -/
theorem valuation_le_one_iff_norm_le_one {x : K} : valuation K x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [← not_lt, ← not_lt, ← inv_lt_one₀ ((valuation K).pos_iff.mpr hx), ← map_inv₀,
    valuation_lt_one_iff_norm_lt_one, norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hx)]

variable (K) in
/-- **A norm defining the valuative topology is ultrametric** when the value group is archimedean,
for instance on a nonarchimedean local field: natural numbers lie in `𝒪[K]`, so they have norm at
most `1`. -/
theorem isUltrametricDist_of_isValuativeTopology : IsUltrametricDist K :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦
    valuation_le_one_iff_norm_le_one.1 (natCast_mem (valuation K).integer n)

open scoped _root_.NormedField in
/-- **The valuation ring of the norm is `𝒪[K]`** when the norm is ultrametric, the norm topology
is the valuative topology and the value group is archimedean. Here `Valued.integer K` is the
closed unit ball of the norm, for the valuation `NormedField.toValued`. -/
theorem valued_integer_eq_integer [IsUltrametricDist K] :
    Valued.integer K = (valuation K).integer := by
  ext x
  simp [Valued.integer, Valuation.mem_integer_iff, valuation_le_one_iff_norm_le_one,
    ← NNReal.coe_le_coe]

end TauCeti

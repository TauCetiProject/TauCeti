/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Cauchy coordinate truncations in `c₀`

If a cofinal subsequence of the coordinate truncations of a scalar or vector family is
Cauchy in the supremum norm, the family tends to zero. Completeness of the value space is
unnecessary: differences of truncations bound every sufficiently late coordinate.
-/

public section

open Filter Finset
open scoped Topology ZeroAtInfty

namespace ZeroAtInftyContinuousMap

/-- A family with Cauchy coordinate truncations along any cofinal sequence tends to zero.
The value space can be incomplete or merely seminormed. -/
theorem tendsto_zero_of_cauchySeq_sum_single {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (h : CauchySeq (fun n ↦ ∑ i ∈ range (ns n), single i (u i))) :
    Tendsto u atTop (𝓝 0) := by
  apply NormedAddGroup.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h ε hε
  filter_upwards [eventually_ge_atTop (ns N)] with j hj
  obtain ⟨k, hk, hjk⟩ := ((eventually_ge_atTop N).and
    (hns.eventually (eventually_gt_atTop j))).exists
  have heval : ((∑ i ∈ range (ns k), single i (u i)) -
      ∑ i ∈ range (ns N), single i (u i)) j = u j := by
    simp [hjk, not_lt_of_ge hj]
  have hb := norm_coe_le_norm ((∑ i ∈ range (ns k), single i (u i)) -
    ∑ i ∈ range (ns N), single i (u i)) j
  rw [heval] at hb
  exact hb.trans_lt (by simpa only [dist_eq_norm] using hN k hk N le_rfl)

end ZeroAtInftyContinuousMap

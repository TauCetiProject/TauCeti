/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite

/-!
# Uniform local finiteness of finite products

Coordinate ball bounds multiply for the supremum metric. The same bounds work for
finite ℓᵖ products since the identity into the supremum metric is nonexpanding.
In particular this covers the integer lattice with its ℓ¹ metric.
-/

public section

namespace Metric

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- A finite product of uniformly locally finite spaces is uniformly locally finite
for the supremum metric. -/
theorem IsUniformlyLocallyFinite.pi (h : ∀ i, IsUniformlyLocallyFinite (X i)) :
    IsUniformlyLocallyFinite (∀ i, X i) := by
  refine isUniformlyLocallyFinite_iff.mpr fun r => ?_
  choose n hn using fun i => isUniformlyLocallyFinite_iff.mp (h i) r
  refine ⟨∏ i, n i, fun x => ?_⟩
  have hsub : closedBall x r ⊆ Set.pi Set.univ (fun i => closedBall (x i) r) :=
    fun y hy i _ => mem_closedBall.mpr ((dist_le_pi_dist y x i).trans (mem_closedBall.mp hy))
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_pi_eq_prod_encard, Nat.cast_prod]
  exact Finset.prod_le_prod fun i _ => hn i (x i)

/-- Uniform local finiteness passes to finite ℓᵖ products for every exponent from one
through infinity. -/
theorem IsUniformlyLocallyFinite.piLp (p : ENNReal) [Fact (1 ≤ p)]
    (h : ∀ i, IsUniformlyLocallyFinite (X i)) : IsUniformlyLocallyFinite (PiLp p X) :=
  (IsUniformlyLocallyFinite.pi h).of_injective_lipschitzWith
    (WithLp.ofLp_injective p) (PiLp.lipschitzWith_ofLp p X)

/-- The integer lattice with the taxicab metric is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_int_lattice (ι : Type*) [Fintype ι] :
    IsUniformlyLocallyFinite (PiLp 1 fun _ : ι => ℤ) :=
  IsUniformlyLocallyFinite.piLp 1 fun _ => isUniformlyLocallyFinite_int

end Metric

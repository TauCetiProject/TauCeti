/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Topology.MetricSpace.Coarse.LocallyFinite

/-!
# Uniform local finiteness of finite ℓᵖ products

The bounds from `Metric.IsUniformlyLocallyFinite.pi` transfer to finite ℓᵖ products
since the identity into the supremum metric is nonexpanding.
In particular this covers the integer lattice with its ℓ¹ metric.
-/

public section

namespace Metric

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]

/-- Uniform local finiteness passes to finite ℓᵖ products for every exponent from one
through infinity. -/
theorem IsUniformlyLocallyFinite.piLp (p : ENNReal) [Fact (1 ≤ p)]
    (h : ∀ i, IsUniformlyLocallyFinite (X i)) : IsUniformlyLocallyFinite (PiLp p X) :=
  (IsUniformlyLocallyFinite.pi h).of_injective_lipschitzWith
    (WithLp.ofLp_injective p) (PiLp.lipschitzWith_ofLp p X)

/-- The integer lattice with the taxicab metric is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_piLp_one_int (ι : Type*) [Fintype ι] :
    IsUniformlyLocallyFinite (PiLp 1 fun _ : ι => ℤ) :=
  IsUniformlyLocallyFinite.piLp 1 fun _ => isUniformlyLocallyFinite_int

end Metric

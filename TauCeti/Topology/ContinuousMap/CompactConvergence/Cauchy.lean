/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A Cauchy criterion for compact convergence

Let `X` be a topological space and `Y` a pseudo-extended-metric space. The continuous maps `C(X, Y)`
carry the uniformity of compact convergence. This file shows that a sequence in `C(X, Y)` is Cauchy
as soon as a positive power of the pointwise distances between its terms is bounded, uniformly on
`X`, by a quantity that tends to zero. Pointwise bounds for the difference of two functions by
integrals of `p`-th powers, such as Morrey's inequality, have this form.

## Main results

* `ContinuousMap.cauchySeq_of_edist_rpow_le`: a sequence of continuous maps is Cauchy if a positive
  power of the pointwise distances is bounded by `C (I j + I k)` with `I → 0`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]

/-- A sequence of continuous maps is Cauchy for uniform convergence on compact sets if the `p`-th
powers, `p > 0`, of the pointwise distances of its terms are at most `C (I j + I k)`, where `C` is
finite and `I` tends to zero. On a compact space this is the uniform distance. -/
theorem cauchySeq_of_edist_rpow_le {p : ℝ} (hp : 0 < p)
    {g : ℕ → C(X, Y)} {C : ℝ≥0∞} (hC : C ≠ ∞) {I : ℕ → ℝ≥0∞} (hI : Tendsto I atTop (𝓝 0))
    (hg : ∀ j k x, edist (g j x) (g k x) ^ p ≤ C * (I j + I k)) : CauchySeq g := by
  have h0 : Tendsto (fun q : ℕ × ℕ ↦ (C * (I q.1 + I q.2)) ^ p⁻¹) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have h := ENNReal.Tendsto.const_mul ((hI.comp tendsto_fst).add (hI.comp tendsto_snd))
      (Or.inr hC)
    rw [add_zero, mul_zero] at h
    simpa [hp, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp h
  refine cauchySeq_iff_tendsto.2
    (hasBasis_compactConvergenceUniformity.tendsto_right_iff.2 fun V hV ↦ ?_)
  obtain ⟨ε, hε, hεV⟩ := mem_uniformity_edist.1 hV.2
  filter_upwards [h0.eventually_lt_const hε] with q hq x _
  exact hεV (((ENNReal.le_rpow_inv_iff hp).2 (hg q.1 q.2 x)).trans_lt hq)

end ContinuousMap

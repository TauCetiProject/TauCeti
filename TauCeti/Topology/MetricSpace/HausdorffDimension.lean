/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff dimension of images under maps Hölder of every exponent below a threshold

Mathlib's `dimH_image_le_of_locally_holder_on` says that a map which is locally Hölder of one
exponent `γ > 0` on `s` satisfies `dimH (f '' s) ≤ dimH s / γ`. Many natural maps, such as the
paths of Brownian motion, are Hölder of every exponent strictly below a threshold `r` but not of
exponent `r` itself. This file shows that the bound `dimH s / r` still holds for them.

## Main results

* `TauCeti.dimH_image_le_of_locally_holder_on_of_lt`: if `f` is locally Hölder on `s` of every
  exponent `γ` with `0 < γ < r`, then `dimH (f '' s) ≤ dimH s / r`.
-/

public section

open Filter Set Topology
open scoped NNReal ENNReal

namespace TauCeti

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]

/-- If `f : X → Y` is locally Hölder on `s` of every exponent `γ` with `0 < γ < r`, with
coefficients that may depend on `γ` and on the point, then the Hausdorff dimension of `f '' s` is
at most the Hausdorff dimension of `s` divided by `r`. -/
theorem dimH_image_le_of_locally_holder_on_of_lt [SecondCountableTopology X] {r : ℝ≥0}
    {f : X → Y} (hr : 0 < r) {s : Set X}
    (hf : ∀ γ : ℝ≥0, 0 < γ → γ < r → ∀ x ∈ s, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[s] x, HolderOnWith C γ f t) :
    dimH (f '' s) ≤ dimH s / r := by
  have hr' : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  rw [ENNReal.le_div_iff_mul_le (.inl hr') (.inl ENNReal.coe_ne_top)]
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
  refine le_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_coe.2 (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio r))))
    (.inl hr')) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with γ ⟨hγ, hγr⟩
  exact (ENNReal.le_div_iff_mul_le (.inl (ENNReal.coe_ne_zero.2 hγ.ne'))
    (.inl ENNReal.coe_ne_top)).1 (dimH_image_le_of_locally_holder_on hγ (hf γ hγ hγr))

end TauCeti

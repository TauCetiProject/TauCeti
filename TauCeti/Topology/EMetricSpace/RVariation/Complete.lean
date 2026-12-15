/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of the paths of finite `p`-variation

Let `E` be a complete normed group, `s` a subset of a linear order containing a base point `a`,
and `r ≠ 0`. The paths `X : α → E` are measured by `‖X a‖ + V_r(X; s)`, where
`V_r = TauCeti.rEVariationOn r`. On continuous paths of finite `p`-variation on `[a, b]`, for
`1 ≤ p < ∞`, this is the norm of Lyons–Caruana–Lévy, *Differential Equations Driven by Rough Paths*,
Lecture Notes in Mathematics 1908, Springer 2007, Proposition 1.7, p. 5, which states that these
paths form a Banach space. This file proves the completeness in the form of Cauchy sequences, for
every exponent `r ≠ 0`. For `p ≥ 1`, the homogeneity `TauCeti.rEVariationOn_const_smul` and the
subadditivity `TauCeti.rEVariationOn.sub_le` make `‖X a‖ + V_p(X; s)` a seminorm on the paths of
finite `p`-variation.

## Main results

* `TauCeti.exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub`: a sequence `Xₙ` that is
  Cauchy for this distance, `‖Xₘ a - Xₙ a‖ + V_r(Xₘ - Xₙ; s) → 0`, converges uniformly on `s` to
  a path `Y`, and `‖Xₙ a - Y a‖ + V_r(Xₙ - Y; s) → 0`. The limit is continuous on `s` when the
  `Xₙ` are, as a uniform limit (`TendstoUniformlyOn.continuousOn`).
* `TauCeti.rEVariationOn_ne_top_of_tendsto`: for `1 ≤ p < ∞`, the limit has finite `p`-variation
  when the `Xₙ` have.

The inclusions for increasing `p` are continuous by `TauCeti.rEVariationOn_anti`.

## Implementation notes

The uniform bound is `TauCeti.rEVariationOn.edist_le_edist_add`; the convergence in `r`-variation is
the lower semicontinuity `TauCeti.rEVariationOn_le_of_tendsto` applied to `Xₙ - Xₘ → Xₙ - Y`.
-/

public section

open Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] {p : ℝ≥0} {s : Set α} {a : α}

/-- **Completeness in `r`-variation.** Let `r ≠ 0`, `a ∈ s`, and let `Xₙ` be Cauchy for the
distance `‖Xₘ a - Xₙ a‖ + V_r(Xₘ - Xₙ; s)` with values in a complete normed group. Then `Xₙ`
converges uniformly on `s` to a path `Y` with `‖Xₙ a - Y a‖ + V_r(Xₙ - Y; s) → 0`. -/
theorem exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub [CompleteSpace E] {r : ℝ≥0∞}
    (hr : r ≠ 0) (ha : a ∈ s) {X : ℕ → α → E}
    (hX : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      edist (X m a) (X n a) + rEVariationOn r (fun x ↦ X m x - X n x) s < ε) :
    ∃ Y : α → E, TendstoUniformlyOn X Y atTop s ∧
      Tendsto (fun n ↦ edist (X n a) (Y a) + rEVariationOn r (fun x ↦ X n x - Y x) s) atTop
        (𝓝 0) := by
  have hcauchy : UniformCauchySeqOn X atTop s := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hX (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun m hm n hn x hx ↦ edist_lt_ofReal.1
      ((rEVariationOn.edist_le_edist_add hr (X m) (X n) ha hx).trans_lt (hN m hm n hn))⟩
  have hlim (x : α) (hx : x ∈ s) :
      Tendsto (fun n ↦ X n x) atTop (𝓝 (limUnder atTop fun n ↦ X n x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hx))
  refine ⟨fun x ↦ limUnder atTop fun n ↦ X n x, hcauchy.tendstoUniformlyOn_of_tendsto hlim, ?_⟩
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hX (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← ENNReal.add_halves ε]
  refine add_le_add ?_ ?_
  · refine le_of_tendsto ((continuous_const.edist continuous_id).tendsto _ |>.comp (hlim a ha))
      (eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩)
    exact (le_self_add.trans_lt (hN n hn m hm)).le
  · exact rEVariationOn_le_of_tendsto hr
      (fun x hx ↦ tendsto_const_nhds.sub (hlim x hx))
      (eventually_atTop.2 ⟨N, fun m hm ↦ (le_add_self.trans_lt (hN n hn m hm)).le⟩)

/-- A limit in `p`-variation of paths of finite `p`-variation has finite `p`-variation: if
`V_p(Xₙ - Y; s) → 0` and every `Xₙ` has finite `p`-variation on `s`, so has `Y`. -/
theorem rEVariationOn_ne_top_of_tendsto (hp : 1 ≤ p) {X : ℕ → α → E} {Y : α → E}
    (hX : ∀ n, rEVariationOn p (X n) s ≠ ⊤)
    (hY : Tendsto (fun n ↦ rEVariationOn p (fun x ↦ X n x - Y x) s) atTop (𝓝 0)) :
    rEVariationOn p Y s ≠ ⊤ := by
  obtain ⟨n, hn⟩ := (hY.eventually (gt_mem_nhds zero_lt_one)).exists
  have h := rEVariationOn.sub_le hp (X n) (fun x ↦ X n x - Y x) s
  simp only [sub_sub_cancel] at h
  exact (h.trans_lt (ENNReal.add_lt_top.2 ⟨(hX n).lt_top, hn.trans ENNReal.one_lt_top⟩)).ne

end TauCeti

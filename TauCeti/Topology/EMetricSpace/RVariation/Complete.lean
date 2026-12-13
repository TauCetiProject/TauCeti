/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completeness of the paths of finite `p`-variation

Let `E` be a complete normed group, `s` a subset of a linear order containing a base point `a`,
and `1 ≤ p < ∞`. The paths `X : α → E` are measured by `‖X a‖ + V_p(X; s)`, where
`V_p = TauCeti.rEVariationOn p`. On continuous paths of finite `p`-variation on `[a, b]` this is
the norm of Lyons–Caruana–Lévy, *Differential Equations Driven by Rough Paths*, Lecture Notes in
Mathematics 1908, Springer 2007, Proposition 1.7, p. 5, which states that these paths form a
Banach space. This file proves the completeness in the form of Cauchy sequences.

## Main results

* `TauCeti.rEVariationOn_const_smul`: the `p`-variation is absolutely homogeneous,
  `V_p(c X; s) = ‖c‖ V_p(X; s)`; with the subadditivity `TauCeti.rEVariationOn.sub_le` for
  `p ≥ 1`, `‖X a‖ + V_p(X; s)` is a norm on the paths of finite `p`-variation.
* `TauCeti.exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub`: a sequence `Xₙ` that is
  Cauchy for this distance, `‖Xₘ a - Xₙ a‖ + V_p(Xₘ - Xₙ; s) → 0`, converges uniformly on `s` to
  a path `Y`, and `‖Xₙ a - Y a‖ + V_p(Xₙ - Y; s) → 0`. The limit is continuous on `s` when the
  `Xₙ` are, as a uniform limit (`TendstoUniformlyOn.continuousOn`).
* `TauCeti.rEVariationOn_ne_top_of_tendsto`: the limit has finite `p`-variation when the `Xₙ`
  have.

The inclusions for increasing `p` are continuous by `TauCeti.rEVariationOn_anti`.

## Implementation notes

The uniform bound is the two-point estimate `‖Z x - Z a‖ ≤ V_p(Z; s)` for `Z = Xₘ - Xₙ`; the
convergence in `p`-variation is the lower semicontinuity `TauCeti.rEVariationOn_le_of_tendsto`
applied to `Xₙ - Xₘ → Xₙ - Y`.
-/

public section

open Filter Topology Set
open scoped ENNReal NNReal

namespace TauCeti

variable {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] {p : ℝ≥0} {s : Set α} {a : α}

/-- For `0 < r < ∞` the `r`-variation is absolutely homogeneous:
`V_r(c f; s) = ‖c‖ V_r(f; s)`. -/
theorem rEVariationOn_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (c : 𝕜) (f : α → E) (s : Set α) :
    rEVariationOn r (fun x ↦ c • f x) s = ‖c‖₊ * rEVariationOn r f s := by
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  simp only [rEVariationOn_of_ne_zero_of_ne_top hr hr', edist_smul₀, ENNReal.smul_def,
    smul_eq_mul, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ENNReal.rpow_rpow_inv hr0.ne']

/- The two-point estimate: for `0 < r < ∞` and `x, y ∈ s`, the distance between `f x` and `f y`
is at most the `r`-variation of `f` on `s`. -/
private theorem edist_le_rEVariationOn {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : edist (f x) (f y) ≤ rEVariationOn r f s := by
  wlog hxy : y ≤ x generalizing x y
  · rw [edist_comm]
    exact this hy hx (le_of_not_ge hxy)
  have hr0 : r.toReal ≠ 0 := (ENNReal.toReal_pos hr hr').ne'
  have h := rEVariationOn.sum_le hr hr' f 1 (u := fun i ↦ if i = 0 then y else x)
    (fun i j hij ↦ by dsimp only; split_ifs <;> first | exact le_rfl | exact hxy | omega)
    (fun i ↦ by split_ifs <;> assumption)
  simpa [ENNReal.rpow_rpow_inv hr0] using h

/-- **Completeness in `p`-variation.** Let `1 ≤ p < ∞`, `a ∈ s`, and let `Xₙ` be Cauchy for the
distance `‖Xₘ a - Xₙ a‖ + V_p(Xₘ - Xₙ; s)` with values in a complete normed group. Then `Xₙ`
converges uniformly on `s` to a path `Y` with `‖Xₙ a - Y a‖ + V_p(Xₙ - Y; s) → 0`. -/
theorem exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub [CompleteSpace E] (hp : 1 ≤ p)
    (ha : a ∈ s) {X : ℕ → α → E}
    (hX : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      edist (X m a) (X n a) + rEVariationOn p (fun x ↦ X m x - X n x) s < ε) :
    ∃ Y : α → E, TendstoUniformlyOn X Y atTop s ∧
      Tendsto (fun n ↦ edist (X n a) (Y a) + rEVariationOn p (fun x ↦ X n x - Y x) s) atTop
        (𝓝 0) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by simpa using (zero_lt_one.trans_le hp).ne'
  -- Uniform Cauchy bound: `edist (Xₘ x) (Xₙ x) ≤ edist (Xₘ a) (Xₙ a) + V_p(Xₘ - Xₙ)`.
  have hpt (m n : ℕ) {x : α} (hx : x ∈ s) : edist (X m x) (X n x) ≤
      edist (X m a) (X n a) + rEVariationOn p (fun x ↦ X m x - X n x) s := by
    calc edist (X m x) (X n x) = edist (X m x - X n x) 0 := by
          rw [← edist_sub_right (X m x) (X n x) (X n x), sub_self]
      _ ≤ edist (X m x - X n x) (X m a - X n a) + edist (X m a - X n a) 0 := edist_triangle ..
      _ ≤ _ := by
        rw [add_comm, ← edist_sub_right (X m a) (X n a) (X n a), sub_self]
        exact add_le_add le_rfl
          (edist_le_rEVariationOn hp0 ENNReal.coe_ne_top (fun x ↦ X m x - X n x) hx ha)
  have hcauchy : UniformCauchySeqOn X atTop s := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hX (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun m hm n hn x hx ↦ edist_lt_ofReal.1 ((hpt m n hx).trans_lt (hN m hm n hn))⟩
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
  · exact rEVariationOn_le_of_tendsto hp0 ENNReal.coe_ne_top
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

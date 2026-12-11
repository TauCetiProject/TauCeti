/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Log-Lipschitz maps

A map `f` between metric spaces is *log-Lipschitz* with constant `C` if

`dist (f x) (f y) ≤ C ℓ(dist x y)` whenever `dist x y ≤ 1`, with `ℓ(r) = r (1 - log r)`.

This is weaker than being `C`-Lipschitz, since `r ≤ ℓ(r)` on `[0, 1]`, and implies Hölder
continuity at small scales with every exponent below `1`. It is the regularity of the velocity
field of a planar incompressible flow with bounded integrable vorticity. Because
`∫₀¹ dr / ℓ(r) = ∞`, the differential equation of a log-Lipschitz field still has unique
solutions.

The condition restricts `f` at distances at most `1` only. On a normed space it bounds the
growth of `f` at all distances (`TauCeti.LogLipschitzWith.dist_le_mul_add_one`), because a segment
can be cut into pieces of length at most `1`.

## Main declarations

* `TauCeti.LogLipschitzWith`: log-Lipschitz maps.
* `LipschitzWith.logLipschitzWith`: a `C`-Lipschitz map is log-Lipschitz with constant `C`.
* `TauCeti.LogLipschitzWith.dist_le_mul_one_add_posLog_inv`: the defining bound with the modulus
  written as `r (1 + log⁺ r⁻¹)`.
* `TauCeti.LogLipschitzWith.uniformEquicontinuous`: the log-Lipschitz maps with a given constant
  are uniformly equicontinuous; in particular each of them is uniformly continuous.
* `TauCeti.LogLipschitzWith.dist_le_mul_add_one`: on a normed space,
  `dist (f x) (f y) ≤ C (dist x y + 1)` for all `x` and `y`.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3, §3.1.
-/

public section

open Filter Set
open scoped NNReal Real Topology

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {C : ℝ≥0} {f : X → Y}

/-- `f` is *log-Lipschitz* with constant `C` if `dist (f x) (f y) ≤ C r (1 - log r)` for all `x`
and `y` at distance `r = dist x y ≤ 1`. -/
def LogLipschitzWith (C : ℝ≥0) (f : X → Y) : Prop :=
  ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ C * (dist x y * (1 - Real.log (dist x y)))

/-- The definition of `LogLipschitzWith`, as a rewriting rule. -/
theorem logLipschitzWith_iff :
    LogLipschitzWith C f ↔
      ∀ x y, dist x y ≤ 1 → dist (f x) (f y) ≤ C * (dist x y * (1 - Real.log (dist x y))) :=
  (Iff.rfl)

/-- A `C`-Lipschitz map is log-Lipschitz with constant `C`. -/
theorem _root_.LipschitzWith.logLipschitzWith (hf : LipschitzWith C f) : LogLipschitzWith C f := by
  refine fun x y hxy ↦ (hf.dist_le_mul x y).trans ?_
  gcongr
  exact le_mul_of_one_le_right dist_nonneg (by linarith [Real.log_nonpos dist_nonneg hxy])

namespace LogLipschitzWith

/-- The defining bound of a log-Lipschitz map. -/
theorem dist_le (hf : LogLipschitzWith C f) {x y : X} (hxy : dist x y ≤ 1) :
    dist (f x) (f y) ≤ C * (dist x y * (1 - Real.log (dist x y))) :=
  hf x y hxy

/-- The defining bound of a log-Lipschitz map, with the modulus written as `r (1 + log⁺ r⁻¹)`:
a `C`-log-Lipschitz map moves points at distance `r ≤ 1` by at most `C r (1 + log⁺ r⁻¹)`. -/
theorem dist_le_mul_one_add_posLog_inv (hf : LogLipschitzWith C f) {x y : X}
    (hxy : dist x y ≤ 1) :
    dist (f x) (f y) ≤ C * (dist x y * (1 + log⁺ (dist x y)⁻¹)) := by
  rw [Real.mul_one_add_posLog_inv_of_le_one dist_nonneg hxy]
  exact hf.dist_le hxy

/-- A log-Lipschitz map is log-Lipschitz with every larger constant. -/
theorem weaken (hf : LogLipschitzWith C f) {C' : ℝ≥0} (h : C ≤ C') : LogLipschitzWith C' f := by
  refine fun x y hxy ↦ (hf.dist_le hxy).trans (mul_le_mul_of_nonneg_right h ?_)
  exact mul_nonneg dist_nonneg (by linarith [Real.log_nonpos dist_nonneg hxy])

/-- Over distances at most `r ≤ 1`, a log-Lipschitz map varies by at most `C r (1 - log r)`. -/
theorem dist_le_of_dist_le (hf : LogLipschitzWith C f) {x y : X} {r : ℝ} (hxy : dist x y ≤ r)
    (hr : r ≤ 1) : dist (f x) (f y) ≤ C * (r * (1 - Real.log r)) :=
  (hf.dist_le (hxy.trans hr)).trans <| mul_le_mul_of_nonneg_left
    (Real.monotoneOn_mul_one_sub_log ⟨dist_nonneg, hxy.trans hr⟩ ⟨dist_nonneg.trans hxy, hr⟩ hxy)
    C.coe_nonneg

/-- The log-Lipschitz maps with a given constant are uniformly equicontinuous. -/
theorem uniformEquicontinuous {ι : Type*} {F : ι → X → Y} (hF : ∀ i, LogLipschitzWith C (F i)) :
    UniformEquicontinuous F := by
  have hcont : Continuous fun r : ℝ ↦ C * (r * (1 - Real.log r)) := by
    simp only [mul_sub, mul_one]
    exact (continuous_const.mul continuous_id).sub
      (continuous_const.mul Real.continuous_mul_log)
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  have h0 := hcont.tendsto 0
  rw [zero_mul, mul_zero] at h0
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h0.eventually (gt_mem_nhds hε))
  refine ⟨min δ 1, by positivity, fun x y hxy i ↦
    ((hF i).dist_le (hxy.le.trans (min_le_right _ _))).trans_lt (h ?_)⟩
  simpa using hxy.trans_le (min_le_left _ _)

/-- A log-Lipschitz map is uniformly continuous. -/
theorem uniformContinuous (hf : LogLipschitzWith C f) : UniformContinuous f :=
  (uniformEquicontinuous fun _ : Unit ↦ hf).uniformContinuous ()

/-- A log-Lipschitz map is continuous. -/
protected theorem continuous (hf : LogLipschitzWith C f) : Continuous f :=
  hf.uniformContinuous.continuous

/-- If the maps `F t`, for `t ∈ S`, are log-Lipschitz with the same constant and `F t x` is
continuous in `t ∈ S` for every `x`, then `F` is jointly continuous on `S ×ˢ univ`. -/
theorem continuousOn_uncurry {T : Type*} [TopologicalSpace T] {S : Set T} {F : T → X → Y}
    (hF : ∀ t ∈ S, LogLipschitzWith C (F t)) (hc : ∀ x, ContinuousOn (F · x) S) :
    ContinuousOn (Function.uncurry F) (S ×ˢ univ) :=
  (uniformEquicontinuous fun t : S ↦ hF t t.property).equicontinuous.continuousOn_uncurry hc

/-- On a normed space a log-Lipschitz map grows at most linearly:
`dist (f x) (f y) ≤ C (dist x y + 1)` for all `x` and `y`. -/
theorem dist_le_mul_add_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Y}
    (hf : LogLipschitzWith C f) (x y : E) : dist (f x) (f y) ≤ C * (dist x y + 1) := by
  -- Cut the segment from `x` to `y` into `n` pieces of length at most `1`.
  set n := ⌈dist x y⌉₊
  rcases n.eq_zero_or_pos with hn | hn
  · have hxy : dist x y ≤ 0 := Nat.ceil_eq_zero.1 hn
    refine (hf.dist_le_of_dist_le (hxy.trans zero_le_one) le_rfl).trans ?_
    rw [Real.log_one, sub_zero, mul_one]
    gcongr
    exact le_add_of_nonneg_left dist_nonneg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set p : ℕ → E := fun k ↦ AffineMap.lineMap x y ((k : ℝ) / n)
  have hp (k : ℕ) : dist (p k) (p (k + 1)) ≤ 1 := by
    have hk : dist ((k : ℝ) / n) ((k + 1 : ℕ) / n) = 1 / n := by
      simp [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn']
    rw [dist_lineMap_lineMap, hk, one_div_mul_eq_div, div_le_one hn']
    exact Nat.le_ceil _
  have h := dist_le_range_sum_of_dist_le (f := fun k ↦ f (p k)) (d := fun _ ↦ (C : ℝ)) n
    fun {k} _ ↦ by simpa using hf.dist_le_of_dist_le (hp k) le_rfl
  simp only [p, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero, div_self hn'.ne',
    AffineMap.lineMap_apply_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  exact (Nat.ceil_lt_add_one dist_nonneg).le

end LogLipschitzWith

end TauCeti

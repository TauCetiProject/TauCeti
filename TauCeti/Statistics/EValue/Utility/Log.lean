/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Rémy Degenne, Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Statistics.EValue.Utility.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# The logarithm and its bounded versions, as utilities of an e-value

The logarithm is the utility of an e-value which defines growth-rate optimal e-variables. It is not
bounded above, so an optimal e-variable for it is constructed from bounded utilities: for `N > 0`,
the *harmonic truncation* of `x` at `N` is `(x⁻¹ + N⁻¹)⁻¹ = x N / (x + N)`, and the bounded
logarithm is the logarithm of this truncation. It is at most `log N`, and it is not
`min (log x) (log N)`, which is not differentiable at `N`.

## Main definitions

* `TauCeti.EVarUtility.log`: the logarithm.
* `TauCeti.EVarUtility.boundedLog`: the logarithm of the harmonic truncation at `N`.

## Main statements

* `TauCeti.EVarUtility.deriv_log`, `TauCeti.EVarUtility.deriv_boundedLog`: the derivatives are
  `x⁻¹` and `x⁻¹ - (x + N)⁻¹`, on `[0, ∞]`.
* `TauCeti.EVarUtility.strictAnti_deriv_log`, `TauCeti.EVarUtility.strictAnti_deriv_boundedLog`:
  they are strictly antitone.
* `TauCeti.EVarUtility.boundedLog_mono`, `TauCeti.EVarUtility.tendsto_boundedLog`: the bounded
  logarithms increase to the logarithm as `N → ∞`.
* `TauCeti.EVarUtility.deriv_boundedLog_mono`, `TauCeti.EVarUtility.tendsto_deriv_boundedLog`: their
  derivatives increase to the derivative of the logarithm.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2025 Rémy Degenne:
file `Statlib/EValues/Utility/Log.lean` by Rémy Degenne and Gaëtan Serré, declarations `logUtility`,
`deriv_logUtility`, `strictAntiOn_deriv_logUtility`, `boundedLogUtility`, `boundedLogUtility_le` and
`deriv_boundedLogUtility`. The proofs are new, and so are the limits as `N → ∞`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace TauCeti

namespace EVarUtility

/-! ### The logarithm -/

/-- The logarithm, as a utility of an e-value. It is `-∞` at `0` and `∞` at `∞`. -/
noncomputable def log : EVarUtility :=
  ofConcaveOn ENNReal.log Real.log ENNReal.continuous_log (fun _ ↦ ENNReal.log_ofReal_of_pos)
    Real.strictMonoOn_log.monotoneOn strictConcaveOn_log_Ioi.concaveOn
    (Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- The values of the utility `EVarUtility.log`. -/
@[simp]
theorem log_apply (x : ℝ≥0∞) : log x = ENNReal.log x := by
  rw [log, ofConcaveOn_apply]

/-- The derivative of the logarithm is `x⁻¹`, also at `0` and at `∞`. -/
@[simp]
theorem deriv_log (x : ℝ≥0∞) : log.deriv x = ((x⁻¹ : ℝ≥0∞) : EReal) := by
  refine congrFun (log.deriv_eq_of_hasDerivAt (g := Real.log) (g' := fun x ↦ x⁻¹)
    (continuous_coe_ennreal_ereal.comp continuous_inv)
    (fun x hx ↦ by rw [log_apply, ENNReal.log_ofReal_of_pos hx])
    (fun x hx ↦ Real.hasDerivAt_log hx.ne') fun x hx ↦ ?_) x
  rw [Function.comp_apply, ← ENNReal.ofReal_inv_of_pos hx, EReal.coe_ennreal_ofReal,
    max_eq_left (inv_pos.2 hx).le]

/-- The derivative of the logarithm is strictly antitone. -/
theorem strictAnti_deriv_log : StrictAnti log.deriv := fun x y hxy ↦ by
  simpa using hxy

/-! ### The bounded logarithm -/

section BoundedLog

variable {N : ℝ}

/-- The derivative of the logarithm of the harmonic truncation. -/
private theorem hasDerivAt_log_mul_div_add (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ Real.log (x * N / (x + N))) (x⁻¹ - (x + N)⁻¹) x := by
  have hxN : x + N ≠ 0 := by positivity
  convert (((hasDerivAt_id' x).mul_const N).fun_div ((hasDerivAt_id' x).add_const N) hxN).log
    (by positivity) using 1
  field_simp

/-- The harmonic truncation in `[0, ∞]` of a positive real number. -/
private theorem inv_ofReal_inv_add_inv (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    ((ENNReal.ofReal x)⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ = ENNReal.ofReal (x * N / (x + N)) := by
  rw [← ENNReal.ofReal_inv_of_pos hx, ← ENNReal.ofReal_inv_of_pos hN,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp
  ring

/-- The logarithm of the harmonic truncation is nondecreasing on `(0, ∞)`. -/
private theorem monotoneOn_log_mul_div_add (hN : 0 < N) :
    MonotoneOn (fun x ↦ Real.log (x * N / (x + N))) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  refine Real.log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
  nlinarith [mul_le_mul_of_nonneg_right hxy (sq_nonneg N)]

/-- The logarithm of the harmonic truncation is concave on `(0, ∞)`. -/
private theorem concaveOn_log_mul_div_add (hN : 0 < N) :
    ConcaveOn ℝ (Ioi 0) (fun x ↦ Real.log (x * N / (x + N))) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_log_mul_div_add hN hx).continuousAt.continuousWithinAt) ?_ ?_ <;>
  rw [interior_Ioi]
  · exact fun x hx ↦ (hasDerivAt_log_mul_div_add hN hx).differentiableAt.differentiableWithinAt
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [(hasDerivAt_log_mul_div_add hN hx).deriv, (hasDerivAt_log_mul_div_add hN hy).deriv,
    inv_sub_inv hx.ne' (by positivity), inv_sub_inv hy.ne' (by positivity),
    add_sub_cancel_left, add_sub_cancel_left]
  gcongr

/-- The logarithm of the harmonic truncation is continuously differentiable on `(0, ∞)`. -/
private theorem contDiffOn_log_mul_div_add (hN : 0 < N) :
    ContDiffOn ℝ 1 (fun x ↦ Real.log (x * N / (x + N))) (Ioi 0) := by
  intro x (hx : 0 < x)
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.log ?_ (by positivity))
  exact (contDiffAt_id.mul contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
    (by positivity)

/-- The bounded logarithm: the logarithm of the harmonic truncation `x N / (x + N)` of `x`
at `N`. -/
noncomputable def boundedLog (N : ℝ) (hN : 0 < N) : EVarUtility :=
  ofConcaveOn (fun x ↦ ENNReal.log (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹)
    (fun x ↦ Real.log (x * N / (x + N)))
    (ENNReal.continuous_log.comp (by fun_prop))
    (fun x hx ↦ by
      rw [inv_ofReal_inv_add_inv hN hx, ENNReal.log_ofReal_of_pos (by positivity)])
    (monotoneOn_log_mul_div_add hN) (concaveOn_log_mul_div_add hN) (contDiffOn_log_mul_div_add hN)

/-- The bounded logarithm is the logarithm of the harmonic truncation `(x⁻¹ + N⁻¹)⁻¹`. -/
theorem boundedLog_apply (hN : 0 < N) (x : ℝ≥0∞) :
    boundedLog N hN x = ENNReal.log (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ := by
  rw [boundedLog, ofConcaveOn_apply]

/-- The values of the bounded logarithm on `(0, ∞)`. -/
theorem boundedLog_ofReal (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    boundedLog N hN (ENNReal.ofReal x) = Real.log (x * N / (x + N)) := by
  rw [boundedLog_apply, inv_ofReal_inv_add_inv hN hx, ENNReal.log_ofReal_of_pos (by positivity)]

/-- The bounded logarithm is `-∞` at `0`. -/
@[simp]
theorem boundedLog_zero (hN : 0 < N) : boundedLog N hN 0 = ⊥ := by
  simp [boundedLog_apply]

/-- The bounded logarithm is `log N` at `∞`. -/
@[simp]
theorem boundedLog_top (hN : 0 < N) : boundedLog N hN ∞ = Real.log N := by
  simp [boundedLog_apply, ENNReal.log_ofReal_of_pos hN]

/-- The bounded logarithm is at most `log N`. -/
theorem boundedLog_le (hN : 0 < N) (x : ℝ≥0∞) : boundedLog N hN x ≤ Real.log N :=
  boundedLog_top hN ▸ (boundedLog N hN).monotone le_top

/-- The bounded logarithm is at most the logarithm. -/
theorem boundedLog_le_log (hN : 0 < N) (x : ℝ≥0∞) : boundedLog N hN x ≤ log x := by
  rw [boundedLog_apply, log_apply, ENNReal.log_le_log_iff, ENNReal.inv_le_iff_inv_le]
  exact le_self_add

/-- The derivative of the bounded logarithm is `x⁻¹ - (x + N)⁻¹`, also at `0`, where it is `∞`, and
at `∞`, where it is `0`. -/
theorem deriv_boundedLog (hN : 0 < N) (x : ℝ≥0∞) :
    (boundedLog N hN).deriv x = ((x⁻¹ - (x + ENNReal.ofReal N)⁻¹ : ℝ≥0∞) : EReal) := by
  have hcont : Continuous fun x : ℝ≥0∞ ↦ x⁻¹ - (x + ENNReal.ofReal N)⁻¹ :=
    continuous_iff_continuousAt.2 fun x ↦ ENNReal.Tendsto.sub (continuous_inv.tendsto x)
      ((by fun_prop : Continuous fun x : ℝ≥0∞ ↦ (x + ENNReal.ofReal N)⁻¹).tendsto x)
      (.inr (by simp [hN]))
  refine congrFun ((boundedLog N hN).deriv_eq_of_hasDerivAt
    (continuous_coe_ennreal_ereal.comp hcont) (fun x ↦ boundedLog_ofReal hN)
    (fun x ↦ hasDerivAt_log_mul_div_add hN) fun x hx ↦ ?_) x
  have hle : (x + N)⁻¹ ≤ x⁻¹ := by gcongr; linarith
  rw [Function.comp_apply, ← ENNReal.ofReal_add hx.le hN.le, ← ENNReal.ofReal_inv_of_pos hx,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_sub _ (by positivity),
    EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 hle)]

/-- The derivative of the bounded logarithm is strictly antitone. -/
theorem strictAnti_deriv_boundedLog (hN : 0 < N) : StrictAnti (boundedLog N hN).deriv := by
  refine (boundedLog N hN).strictAnti_deriv fun x hx y hy hxy ↦ ?_
  have hx0 := ENNReal.toReal_pos hx.1.ne' hx.2.ne
  have hy0 := ENNReal.toReal_pos hy.1.ne' hy.2.ne
  have hlt : x.toReal < y.toReal := (ENNReal.toReal_lt_toReal hx.2.ne hy.2.ne).2 hxy
  have hd {z : ℝ} (hz : 0 < z) :
      (boundedLog N hN).deriv (ENNReal.ofReal z) = ((N / (z * (z + N)) : ℝ) : EReal) := by
    have heq : (boundedLog N hN).real =ᶠ[𝓝 z] fun x ↦ Real.log (x * N / (x + N)) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      rw [real_def, boundedLog_ofReal hN hw, EReal.toReal_coe]
    rw [deriv_ofReal _ hz, heq.deriv_eq, (hasDerivAt_log_mul_div_add hN hz).deriv,
      inv_sub_inv hz.ne' (by positivity), add_sub_cancel_left]
  rw [← ENNReal.ofReal_toReal hx.2.ne, ← ENNReal.ofReal_toReal hy.2.ne, hd hx0, hd hy0,
    EReal.coe_lt_coe_iff]
  gcongr

/-- The bounded logarithms increase with `N`. -/
theorem boundedLog_mono {M : ℝ} (hM : 0 < M) (hMN : M ≤ N) (x : ℝ≥0∞) :
    boundedLog M hM x ≤ boundedLog N (hM.trans_le hMN) x := by
  rw [boundedLog_apply, boundedLog_apply]
  gcongr

/-- The bounded logarithms converge to the logarithm as `N → ∞`. -/
theorem tendsto_boundedLog {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : ∀ i, 0 < N i)
    (h : Tendsto N l atTop) (x : ℝ≥0∞) :
    Tendsto (fun i ↦ boundedLog (N i) (hN i) x) l (𝓝 (log x)) := by
  simp only [boundedLog_apply, log_apply]
  have hlim : Tendsto (fun i ↦ (ENNReal.ofReal (N i))⁻¹) l (𝓝 0) :=
    ENNReal.inv_top ▸ (continuous_inv.tendsto ∞).comp (ENNReal.tendsto_ofReal_atTop.comp h)
  have hlog : Continuous fun y : ℝ≥0∞ ↦ ENNReal.log (x⁻¹ + y)⁻¹ :=
    ENNReal.continuous_log.comp (by fun_prop)
  simpa [Function.comp_def] using (hlog.tendsto 0).comp hlim

/-- The derivatives of the bounded logarithms increase with `N`. -/
theorem deriv_boundedLog_mono {M : ℝ} (hM : 0 < M) (hMN : M ≤ N) (x : ℝ≥0∞) :
    (boundedLog M hM).deriv x ≤ (boundedLog N (hM.trans_le hMN)).deriv x := by
  rw [deriv_boundedLog, deriv_boundedLog, EReal.coe_ennreal_le_coe_ennreal_iff]
  gcongr

/-- The derivatives of the bounded logarithms converge to the derivative of the logarithm as
`N → ∞`. -/
theorem tendsto_deriv_boundedLog {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : ∀ i, 0 < N i)
    (h : Tendsto N l atTop) (x : ℝ≥0∞) :
    Tendsto (fun i ↦ (boundedLog (N i) (hN i)).deriv x) l (𝓝 (log.deriv x)) := by
  simp only [deriv_boundedLog, deriv_log]
  refine (continuous_coe_ennreal_ereal.tendsto _).comp ?_
  have hadd : Tendsto (fun i ↦ x + ENNReal.ofReal (N i)) l (𝓝 ∞) := by
    simpa using (tendsto_const_nhds (x := x)).add (ENNReal.tendsto_ofReal_atTop.comp h)
  have hlim : Tendsto (fun i ↦ (x + ENNReal.ofReal (N i))⁻¹) l (𝓝 0) :=
    ENNReal.inv_top ▸ (continuous_inv.tendsto ∞).comp hadd
  simpa using ENNReal.Tendsto.sub tendsto_const_nhds hlim (.inr ENNReal.zero_ne_top)

end BoundedLog

end EVarUtility

end TauCeti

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
import TauCeti.Data.ENNReal.ParallelSum
import TauCeti.Data.EReal.Inv
import TauCeti.Topology.Instances.ENNReal.ParallelSum

/-!
# The logarithm and its bounded versions, as utilities of an e-value

The logarithm is the utility of an e-value which defines growth-rate optimal e-variables. It is not
bounded above, so an optimal e-variable for it is constructed from bounded utilities: for `N > 0`,
the *harmonic truncation* of `x` in `[0, ∞]` at `N` is `(x⁻¹ + N⁻¹)⁻¹`. It is `x N / (x + N)` for
`x < ∞`, and `N` for `x = ∞`. The bounded logarithm is the logarithm of this truncation. It is at
most `log N`, and it is not `min (log x) (log N)`, which is not differentiable at `N`.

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
    (Real.differentiableOn_log.mono fun _ hx ↦ ne_of_gt hx)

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
  exact EReal.coe_ennreal_inv_ofReal hx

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

/-- The derivative of the logarithm of the harmonic truncation, as a single fraction. -/
private theorem deriv_log_mul_div_add (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    _root_.deriv (fun x ↦ Real.log (x * N / (x + N))) x = N / (x * (x + N)) := by
  rw [(hasDerivAt_log_mul_div_add hN hx).deriv, inv_sub_inv hx.ne' (by positivity),
    add_sub_cancel_left]

/-- The derivative of the logarithm of the harmonic truncation is strictly antitone on `(0, ∞)`. -/
private theorem strictAntiOn_deriv_log_mul_div_add (hN : 0 < N) :
    StrictAntiOn (_root_.deriv fun x ↦ Real.log (x * N / (x + N))) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  simp only [deriv_log_mul_div_add hN hx, deriv_log_mul_div_add hN hy]
  gcongr

/-- At a positive real number `x`, the logarithm in `EReal` of the harmonic truncation, which is
computed in `[0, ∞]`, is the real logarithm of `x N / (x + N)`. -/
private theorem log_inv_inv_ofReal_add_inv_ofReal (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    ENNReal.log ((ENNReal.ofReal x)⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ = Real.log (x * N / (x + N)) := by
  rw [ENNReal.inv_inv_ofReal_add_inv_ofReal hx.le hN.le, ENNReal.log_ofReal_of_pos (by positivity)]

/-- The logarithm of the harmonic truncation is nondecreasing on `(0, ∞)`. -/
private theorem monotoneOn_log_mul_div_add (hN : 0 < N) :
    MonotoneOn (fun x ↦ Real.log (x * N / (x + N))) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [← EReal.coe_le_coe_iff, ← log_inv_inv_ofReal_add_inv_ofReal hN hx,
    ← log_inv_inv_ofReal_add_inv_ofReal hN hy]
  simp only [add_comm _ (ENNReal.ofReal N)⁻¹]
  exact ENNReal.log_monotone (ENNReal.monotone_inv_inv_add_inv_ofReal _ hxy)

/-- The logarithm of the harmonic truncation is differentiable on `(0, ∞)`. -/
private theorem differentiableOn_log_mul_div_add (hN : 0 < N) :
    DifferentiableOn ℝ (fun x ↦ Real.log (x * N / (x + N))) (Ioi 0) := fun _ hx ↦
  (hasDerivAt_log_mul_div_add hN hx).differentiableAt.differentiableWithinAt

/-- The logarithm of the harmonic truncation is concave on `(0, ∞)`. -/
private theorem concaveOn_log_mul_div_add (hN : 0 < N) :
    ConcaveOn ℝ (Ioi 0) (fun x ↦ Real.log (x * N / (x + N))) := by
  have hd := differentiableOn_log_mul_div_add hN
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) hd.continuousOn ?_ ?_ <;> rw [interior_Ioi]
  · exact hd
  · exact (strictAntiOn_deriv_log_mul_div_add hN).antitoneOn

/-- The derivative of the bounded logarithm on `(0, ∞)`, computed in `[0, ∞]`. -/
private theorem coe_inv_ofReal_sub_inv (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    (((ENNReal.ofReal x)⁻¹ - (ENNReal.ofReal x + ENNReal.ofReal N)⁻¹ : ℝ≥0∞) : EReal) =
      ((x⁻¹ - (x + N)⁻¹ : ℝ) : EReal) := by
  have hxN : 0 < x + N := add_pos hx hN
  rw [ENNReal.toEReal_sub (by simp [hx]) (ENNReal.inv_le_inv.2 le_self_add),
    ← ENNReal.ofReal_add hx.le hN.le]
  simp only [EReal.coe_ennreal_inv_ofReal, hx, hxN, EReal.coe_sub]

/-- The bounded logarithm: the logarithm of the harmonic truncation `(x⁻¹ + N⁻¹)⁻¹` of `x` at `N`.
For `x < ∞` this truncation is `x N / (x + N)`, and for `x = ∞` it is `N`. -/
noncomputable def boundedLog (N : ℝ) (hN : 0 < N) : EVarUtility :=
  ofConcaveOn (fun x ↦ ENNReal.log (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹)
    (fun x ↦ Real.log (x * N / (x + N)))
    (ENNReal.continuous_log.comp (by fun_prop))
    (fun _ hx ↦ log_inv_inv_ofReal_add_inv_ofReal hN hx)
    (monotoneOn_log_mul_div_add hN) (concaveOn_log_mul_div_add hN)
    (differentiableOn_log_mul_div_add hN)

/-- The bounded logarithm is the logarithm of the harmonic truncation `(x⁻¹ + N⁻¹)⁻¹`. -/
theorem boundedLog_apply (hN : 0 < N) (x : ℝ≥0∞) :
    boundedLog N hN x = ENNReal.log (x⁻¹ + (ENNReal.ofReal N)⁻¹)⁻¹ := by
  rw [boundedLog, ofConcaveOn_apply]

/-- The values of the bounded logarithm on `(0, ∞)`. -/
theorem boundedLog_ofReal (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    boundedLog N hN (ENNReal.ofReal x) = Real.log (x * N / (x + N)) := by
  rw [boundedLog_apply, log_inv_inv_ofReal_add_inv_ofReal hN hx]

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
  boundedLog_top hN ▸ OrderHomClass.mono (boundedLog N hN) le_top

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
    (fun x ↦ hasDerivAt_log_mul_div_add hN) fun x ↦ coe_inv_ofReal_sub_inv hN) x

/-- The derivative of the bounded logarithm on `(0, ∞)`, as a real number. -/
theorem deriv_boundedLog_ofReal (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    (boundedLog N hN).deriv (ENNReal.ofReal x) = ((x⁻¹ - (x + N)⁻¹ : ℝ) : EReal) := by
  rw [deriv_boundedLog, coe_inv_ofReal_sub_inv hN hx]

/-- The derivative of the bounded logarithm is `∞` at `0`. -/
@[simp]
theorem deriv_boundedLog_zero (hN : 0 < N) : (boundedLog N hN).deriv 0 = ⊤ := by
  simp [deriv_boundedLog, hN]

/-- The derivative of the bounded logarithm is `0` at `∞`. -/
@[simp]
theorem deriv_boundedLog_top (hN : 0 < N) : (boundedLog N hN).deriv ∞ = 0 := by
  simp [deriv_boundedLog]

/-- The derivative of the bounded logarithm is strictly antitone. -/
theorem strictAnti_deriv_boundedLog (hN : 0 < N) : StrictAnti (boundedLog N hN).deriv := by
  refine (boundedLog N hN).strictAnti_deriv_of_strictAntiOn fun x hx y hy hxy ↦ ?_
  have hx0 := ENNReal.toReal_pos hx.1.ne' hx.2.ne
  have hy0 := ENNReal.toReal_pos hy.1.ne' hy.2.ne
  have hd {z : ℝ} (hz : 0 < z) : (boundedLog N hN).deriv (ENNReal.ofReal z) =
      (_root_.deriv (fun x ↦ Real.log (x * N / (x + N))) z : ℝ) := by
    rw [deriv_boundedLog_ofReal hN hz, (hasDerivAt_log_mul_div_add hN hz).deriv]
  rw [← ENNReal.ofReal_toReal hx.2.ne, ← ENNReal.ofReal_toReal hy.2.ne, hd hx0, hd hy0,
    EReal.coe_lt_coe_iff]
  exact strictAntiOn_deriv_log_mul_div_add hN hx0 hy0
    ((ENNReal.toReal_lt_toReal hx.2.ne hy.2.ne).2 hxy)

/-- The bounded logarithms increase with `N`. -/
theorem boundedLog_mono {M : ℝ} (hM : 0 < M) (hMN : M ≤ N) (x : ℝ≥0∞) :
    boundedLog M hM x ≤ boundedLog N (hM.trans_le hMN) x := by
  rw [boundedLog_apply, boundedLog_apply, ENNReal.log_le_log_iff]
  exact ENNReal.monotone_inv_inv_add_inv_ofReal x hMN

/-- The bounded logarithms converge to the logarithm as `N → ∞`. -/
theorem tendsto_boundedLog {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : ∀ i, 0 < N i)
    (h : Tendsto N l atTop) (x : ℝ≥0∞) :
    Tendsto (fun i ↦ boundedLog (N i) (hN i) x) l (𝓝 (log x)) := by
  simp only [boundedLog_apply, log_apply]
  exact (ENNReal.continuous_log.tendsto x).comp
    ((ENNReal.tendsto_inv_inv_add_inv_ofReal_atTop x).comp h)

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

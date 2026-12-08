/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DifferentialSystem.Basic
public import TauCeti.RingTheory.PowerSeries.HasFPowerSeriesOnBall
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Radius

/-!
# Analytic solutions of linear differential systems

Let `𝕜` be a complete nontrivially normed field, such as `ℝ`, `ℂ` or `ℚ_[p]`, and let a vector
`F` of formal power series over `𝕜` solve the system `T F' = M F` (`TauCeti.SolvesSystem T M F`)
with polynomial `T` and polynomial matrix `M`. Inside a disc on which every `Fⱼ` converges, the
functions `fⱼ(z) = Fⱼ(z)` satisfy the evaluated system `T(z) fᵢ'(z) = ∑ⱼ Mᵢⱼ(z) fⱼ(z)`, and
wherever moreover `T(z) ≠ 0` they solve the analytic differential system `f' = (M / T) f`. This is
how the formal system satisfied by Siegel's E- and G-functions is read as a differential equation
for their sums.

## Main results

* `TauCeti.SolvesSystem.eval_mul_evalAt_derivative`: inside the common disc of convergence,
  `T(z) Fᵢ'(z) = ∑ⱼ Mᵢⱼ(z) Fⱼ(z)`.
* `TauCeti.SolvesSystem.hasDerivAt_evalAt`: where moreover `T(z) ≠ 0`, the function
  `w ↦ Fᵢ(w)` has derivative `T(z)⁻¹ ∑ⱼ Mᵢⱼ(z) Fⱼ(z)` at `z`.

## References

* F. Beukers, *E-functions and G-functions*, lecture notes, Southwestern Center for Arithmetic
  Geometry, 2008, §2.2.
-/

public section

open Polynomial
open scoped ENNReal PowerSeries

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {ι : Type*} [Fintype ι]
  {T : 𝕜[X]} {M : Matrix ι ι 𝕜[X]} {F : ι → 𝕜⟦X⟧} {r : ℝ≥0∞} {z : 𝕜}

/-- **The evaluated system.** If `F` solves `T F' = M F` and every `Fⱼ` has radius at least `r`,
then at every `z` with `‖z‖ < r` the values satisfy `T(z) Fᵢ'(z) = ∑ⱼ Mᵢⱼ(z) Fⱼ(z)`, where
`Fᵢ'(z)` is the value of the formal derivative, which is the derivative of `w ↦ Fᵢ(w)` at `z`
(`PowerSeries.hasDerivAt_evalAt`). -/
theorem SolvesSystem.eval_mul_evalAt_derivative (hF : SolvesSystem T M F)
    (hr : ∀ j, r ≤ (F j).radius) (hz : ‖z‖ₑ < r) (i : ι) :
    T.eval z * (d⁄dX (F i)).evalAt z = ∑ j, (M i j).eval z * (F j).evalAt z := by
  obtain ⟨R₀, -, hzR, hR₀r⟩ := ENNReal.lt_iff_exists_real_btwn.1 hz
  have hzR' : ‖z‖ < R₀ := by
    rw [← ofReal_norm] at hzR
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).1 hzR
  have hFR : ∀ j, (F j).OnOpenDisc R₀ :=
    fun j ↦ PowerSeries.onOpenDisc_iff_ofReal_le_radius.2 (hR₀r.le.trans (hr j))
  have h : ((T : 𝕜⟦X⟧) * d⁄dX (F i)).evalAt z = (∑ j, (M i j : 𝕜⟦X⟧) * F j).evalAt z := by
    rw [solvesSystem_def.1 hF i]
  rw [(PowerSeries.onOpenDisc_coe T).evalAt_mul (hFR i).derivative hzR',
    PowerSeries.OnOpenDisc.evalAt_sum _ (fun j _ ↦ (PowerSeries.onOpenDisc_coe _).mul (hFR j))
      hzR'] at h
  simpa [(PowerSeries.onOpenDisc_coe _).evalAt_mul (hFR _) hzR', PowerSeries.evalAt_coe] using h

/-- **Solutions of the analytic system.** If `F` solves `T F' = M F` and every `Fⱼ` has radius at
least `r`, then at every `z` with `‖z‖ < r` and `T(z) ≠ 0` the function `w ↦ Fᵢ(w)` has derivative
`T(z)⁻¹ ∑ⱼ Mᵢⱼ(z) Fⱼ(z)`: the sums of the `Fⱼ` solve `f' = (M / T) f` there. -/
theorem SolvesSystem.hasDerivAt_evalAt (hF : SolvesSystem T M F) (hr : ∀ j, r ≤ (F j).radius)
    (hz : ‖z‖ₑ < r) (hT : T.eval z ≠ 0) (i : ι) :
    HasDerivAt (fun w ↦ (F i).evalAt w)
      ((T.eval z)⁻¹ * ∑ j, (M i j).eval z * (F j).evalAt z) z := by
  rw [← hF.eval_mul_evalAt_derivative hr hz i, inv_mul_cancel_left₀ hT]
  exact PowerSeries.hasDerivAt_evalAt (hz.trans_le (hr i))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Power series evaluation and `HasFPowerSeriesOnBall`

Over a complete nontrivially normed field `K`, a formal power series `g : K⟦X⟧` of positive radius
is the power series at `a` of the function `z ↦ g(z - a)` on the open ball of radius `radius g`
about `a`, in the sense of Mathlib's `HasFPowerSeriesOnBall`, with the scalar formal multilinear
series `FormalMultilinearSeries.ofScalars K (coeff · g)`. Conversely, if `F : K → K` has a power
series `P` on the ball of radius `r` about `a`, then the formal power series with the coefficients
of `P` has radius at least `r` and takes the value `F z` at `z - a` on that ball. Two series of
radius at least `r > 0` that agree as functions of `z - a` on the open ball of radius `r` about
`a` are equal. Inside the radius, the function `z ↦ g(z)` is differentiable, with derivative
the value of the formal derivative `d⁄dX g`.

A series `F` of positive radius with coefficients in a complete normed `𝕜`-algebra `A`, evaluated at
scalars `z : 𝕜` by `PowerSeries.evalScalar`, is likewise the power series at `0` of `z ↦ F(z)`, so
that `F` is the Taylor series of this function. Conversely, the Taylor series of a function with a
power series on a ball has at least the radius of the ball.

## Main results

* `PowerSeries.hasFPowerSeriesOnBall_evalAt_sub` and
  `PowerSeries.hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub`: a series of radius at least `r > 0`
  gives `HasFPowerSeriesOnBall` on the ball of radius `r`.
* `HasFPowerSeriesOnBall.le_radius_mk_coeff` and `HasFPowerSeriesOnBall.evalAt_mk_coeff_sub`: the
  converse comparison.
* `PowerSeries.eq_of_forall_evalAt_sub_eq`: uniqueness of the series representing a function on a
  ball of positive radius.
* `PowerSeries.hasDerivAt_evalAt`: termwise differentiation, `(z ↦ g(z))' = (d⁄dX g)(z)` inside the
  radius.
* `PowerSeries.hasFPowerSeriesOnBall_evalScalar` and `PowerSeries.taylorSeries_evalScalar`: a series
  of positive radius with coefficients in a normed algebra is the power series, and the Taylor
  series, of its values at scalars.
* `HasFPowerSeriesOnBall.le_radius_taylorSeries`: the radius of the Taylor series.
-/

public section

open Metric
open scoped ENNReal

namespace PowerSeries

variable {K : Type*} [NontriviallyNormedField K]

/-- **Comparison with `HasFPowerSeriesOnBall`.** A series `g` of positive radius is the power
series at `a` of the function `z ↦ g(z - a)` on the open ball of radius `radius g` about `a`. -/
theorem hasFPowerSeriesOnBall_evalAt_sub [CompleteSpace K] (g : K⟦X⟧) (hg : 0 < g.radius) (a : K) :
    HasFPowerSeriesOnBall (fun z ↦ g.evalAt (z - a))
      (FormalMultilinearSeries.ofScalars K fun n ↦ coeff n g) a g.radius := by
  have hrad := radius_eq_radius_ofScalars K g
  have h := ((FormalMultilinearSeries.ofScalars K fun n ↦ coeff n g).hasFPowerSeriesOnBall
    (hrad ▸ hg)).comp_sub a
  rw [zero_add, ← hrad] at h
  convert h using 2 with z
  exact evalAt_eq_ofScalarsSum g (z - a)

/-- If `F` agrees on the open ball of radius `r > 0` about `a` with `z ↦ g(z - a)` for a series `g`
of radius at least `r`, then `F` has the scalar power series of `g` on that ball. Values of `F` off
the ball are irrelevant. -/
theorem hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub [CompleteSpace K] {a : K} {r : ℝ≥0∞}
    (hr : 0 < r) {F : K → K} {g : K⟦X⟧} (hg : r ≤ g.radius)
    (hF : ∀ z : eball a r, F z = g.evalAt ((z : K) - a)) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars K fun n ↦ coeff n g) a r :=
  ((hasFPowerSeriesOnBall_evalAt_sub g (hr.trans_le hg) a).mono hr hg).congr
    fun z hz ↦ (hF ⟨z, hz⟩).symm

/-- Two power series of radius at least `r > 0` that agree, as functions of `z - a`, on the open
ball of radius `r` about `a` are equal. -/
theorem eq_of_forall_evalAt_sub_eq [CompleteSpace K] {a : K} {r : ℝ≥0∞} (hr : 0 < r)
    {g₁ g₂ : K⟦X⟧} (hg₁ : r ≤ g₁.radius) (hg₂ : r ≤ g₂.radius)
    (h : ∀ z : eball a r, g₁.evalAt ((z : K) - a) = g₂.evalAt ((z : K) - a)) : g₁ = g₂ := by
  have h₁ := hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr hg₁ (F := fun z ↦ g₁.evalAt (z - a))
    fun _ ↦ rfl
  have h₂ := hasFPowerSeriesOnBall_of_forall_eq_evalAt_sub hr hg₂ (F := fun z ↦ g₁.evalAt (z - a))
    fun z ↦ h z
  ext n
  exact congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff _ _ _).mp
    (h₁.hasFPowerSeriesAt.eq_formalMultilinearSeries h₂.hasFPowerSeriesAt)) n

/-- If `F` has the power series `P` on the open ball of radius `r` about `a`, then the series with
the coefficients of `P` has radius at least `r`. -/
theorem _root_.HasFPowerSeriesOnBall.le_radius_mk_coeff {F : K → K}
    {P : FormalMultilinearSeries K K K} {a : K} {r : ℝ≥0∞} (hF : HasFPowerSeriesOnBall F P a r) :
    r ≤ (mk P.coeff).radius := by
  rw [radius_eq_radius_of_norm_eq P fun n ↦ by simp]
  exact hF.r_le

/-- **Comparison with `HasFPowerSeriesOnBall`, converse.** If `F` has the power series `P` on the
open ball of radius `r` about `a`, then the series with the coefficients of `P` takes the value
`F z` at `z - a` for every `z` in that ball. -/
theorem _root_.HasFPowerSeriesOnBall.evalAt_mk_coeff_sub {F : K → K}
    {P : FormalMultilinearSeries K K K} {a : K} {r : ℝ≥0∞} (hF : HasFPowerSeriesOnBall F P a r)
    {z : K} (hz : z ∈ eball a r) : (mk P.coeff).evalAt (z - a) = F z := by
  have h := hF.hasSum (y := z - a) (by simpa using TauCeti.mem_eball_iff_eNorm.mp hz)
  rw [add_sub_cancel] at h
  rw [evalAt_def, ← h.tsum_eq]
  simp [mul_comm]

/-- **Termwise differentiation inside the radius.** Over a complete nontrivially normed field, at
every point `z` with `‖z‖` below the radius of `g`, the function `w ↦ g(w)` has derivative
`(d⁄dX g)(z)`. -/
theorem hasDerivAt_evalAt [CompleteSpace K] {g : K⟦X⟧} {z : K} (hz : ‖z‖ₑ < g.radius) :
    HasDerivAt (fun w ↦ g.evalAt w) ((d⁄dX g).evalAt z) z := by
  have h := hasFPowerSeriesOnBall_evalAt_sub g (pos_of_gt hz) 0
  simp only [sub_zero] at h
  have hz' : z ∈ eball (0 : K) g.radius := by simpa using hz
  have hderiv := h.deriv_ofScalars.evalAt_mk_coeff_sub hz'
  rw [sub_zero] at hderiv
  convert (h.differentiableOn.differentiableAt (isOpen_eball.mem_nhds hz')).hasDerivAt using 1
  rw [← hderiv]
  congr 1
  ext n
  simp [coeff_derivative, mul_comm]

section Scalar

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Evaluation at scalars.** A series `F` of positive radius with coefficients in a complete
normed `𝕜`-algebra is the power series at `0` of the function `z ↦ F(z)` on the open ball of radius
`radius F` in `𝕜`. -/
theorem hasFPowerSeriesOnBall_evalScalar [CompleteSpace A] {F : A⟦X⟧} (hF : 0 < F.radius) :
    HasFPowerSeriesOnBall (fun z : 𝕜 ↦ F.evalScalar z)
      (TauCeti.mkPiRingSeries 𝕜 fun n ↦ coeff n F) 0 F.radius := by
  have hrad := radius_eq_radius_of_norm_eq (f := F)
    (TauCeti.mkPiRingSeries 𝕜 fun n ↦ coeff n F) fun n ↦ by simp
  convert (TauCeti.mkPiRingSeries 𝕜 fun n ↦ coeff n F).hasFPowerSeriesOnBall (hrad ▸ hF) using 2
    with z
  simp [evalScalar_def, FormalMultilinearSeries.sum]

/-- The Taylor series at `0` of the function `z ↦ F(z)` defined by a series `F` of positive radius
is `F`. -/
theorem taylorSeries_evalScalar [CompleteSpace A] {F : A⟦X⟧} (hF : 0 < F.radius) :
    TauCeti.taylorSeries (fun z : 𝕜 ↦ F.evalScalar z) 0 = F := by
  ext n
  rw [(hasFPowerSeriesOnBall_evalScalar hF).hasFPowerSeriesAt.coeff_taylorSeries,
    TauCeti.coeff_mkPiRingSeries]

/-- The Taylor series at `a` of a function with a power series on the open ball of radius `r` about
`a` has radius at least `r`. -/
theorem _root_.HasFPowerSeriesOnBall.le_radius_taylorSeries {f : 𝕜 → A}
    {p : FormalMultilinearSeries 𝕜 𝕜 A} {a : 𝕜} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p a r) :
    r ≤ (TauCeti.taylorSeries f a).radius := by
  rw [radius_eq_radius_of_norm_eq p fun n ↦ by
    rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, p.norm_apply_eq_norm_coef]]
  exact hf.r_le

end Scalar

end PowerSeries

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Casimir
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.RepresentationTheory.SU2.WignerSmallD.Basic

/-!
# The Casimir in Euler angles

Rotate the top row back by its initial phases before taking arguments. This gives differentiable
lifts even when the original entries meet the branch cut. The two transverse velocities are a
rotation of the middle coordinate vector and the horizontal lift of the first coordinate.
Differentiating the rotation contributes the first-order cotangent term.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, §6.10.3, pp. 370–372.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, (8.4.12), p. 297.
-/

open Complex Set Filter
open scoped Real Topology

namespace TauCeti.SU2

noncomputable section

/-- **The Laplacian of SU(2) in Euler angles**, on functions of `p = (α, β, γ)`:
`∂²_β + cot β ∂_β + sin⁻² β (∂²_α - 2 cos β ∂_α ∂_γ + ∂²_γ)`. The theorems use it on the chart
`0 < β < π`. -/
public def eulerLaplacian (F : ℝ × ℝ × ℝ → ℂ) (p : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun b ↦ deriv (fun b' ↦ F (p.1, b', p.2.2)) b) p.2.1 +
    (Real.cot p.2.1 : ℂ) * deriv (fun b ↦ F (p.1, b, p.2.2)) p.2.1 +
    (deriv (fun a ↦ deriv (fun a' ↦ F (a', p.2.1, p.2.2)) a) p.1 -
        2 * (Real.cos p.2.1 : ℂ) * deriv (fun c ↦ deriv (fun a ↦ F (a, p.2.1, c)) p.1) p.2.2 +
        deriv (fun c ↦ deriv (fun c' ↦ F (p.1, p.2.1, c')) c) p.2.2) /
      (Real.sin p.2.1 : ℂ) ^ 2

private abbrev Angles := ℝ × ℝ × ℝ

private def chart (p : Angles) := euler p.1 p.2.1 p.2.2

private def liftRow (p : Angles) (z w : ℂ) : Angles :=
  (p.1 + (z.arg + w.arg), 2 * Real.arccos ‖z‖, p.2.2 + (z.arg - w.arg))

private theorem liftRow_eq (p : Angles) (z w : ℂ) (g : SU2)
    (ha : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = z * exp (I * ((p.1 + p.2.2) / 2)))
    (hb : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = w * exp (I * ((p.1 - p.2.2) / 2))) :
    chart (liftRow p z w) = g := by
  have h := norm_apply_zero_zero_sq_add_norm_apply_zero_one_sq g
  rw [ha, hb, norm_mul, norm_mul] at h
  have hn (a b : ℝ) : ‖exp (I * ((a + b) / 2))‖ = 1 := by
    simp [norm_exp]
  rw [hn, sub_eq_add_neg, ← ofReal_neg, hn, mul_one, mul_one] at h
  have h1 : (Real.cos (Real.arccos ‖z‖) : ℂ) *
      exp (I * (((p.1 : ℂ) + (z.arg + w.arg) + (p.2.2 + (z.arg - w.arg))) / 2)) =
      z * exp (I * ((p.1 + p.2.2) / 2)) := by
    rw [Real.cos_arccos (x := ‖z‖) (by linarith [norm_nonneg z]) (by nlinarith [sq_nonneg ‖w‖]),
      show I * (((p.1 : ℂ) + (z.arg + (w.arg : ℂ)) + (p.2.2 + (z.arg - (w.arg : ℂ)))) / 2) =
        z.arg * I + I * ((p.1 + (p.2.2 : ℂ)) / 2) by ring,
      exp_add, ← mul_assoc, norm_mul_exp_arg_mul_I]
  have h2 : (Real.sin (Real.arccos ‖z‖) : ℂ) *
      exp (I * (((p.1 : ℂ) + (z.arg + w.arg) - (p.2.2 + (z.arg - w.arg))) / 2)) =
      w * exp (I * ((p.1 - p.2.2) / 2)) := by
    rw [Real.sin_arccos, (by linarith : 1 - ‖z‖ ^ 2 = ‖w‖ ^ 2), Real.sqrt_sq (norm_nonneg w),
      show I * (((p.1 : ℂ) + (z.arg + (w.arg : ℂ)) - (p.2.2 + (z.arg - (w.arg : ℂ)))) / 2) =
        w.arg * I + I * ((p.1 - (p.2.2 : ℂ)) / 2) by ring,
      exp_add, ← mul_assoc, norm_mul_exp_arg_mul_I]
  apply eq_of_topRow_eq <;>
    simp [chart, liftRow, coe_euler, ha, hb, -ofReal_cos, -ofReal_sin, h1, h2]

private theorem polar_deriv {z : ℝ → ℂ} {v : ℂ} {r : ℝ}
    (hz : HasDerivAt z v 0) (h : z 0 = r) (hr : 0 < r) :
    HasDerivAt (fun t ↦ (z t).arg) (v.im / r) 0 ∧
    HasDerivAt (fun t ↦ ‖z t‖) v.re 0 := by
  have hl := hz.clog_real (by rw [h]; exact ofReal_mem_slitPlane.mpr hr)
  constructor
  · simpa [Function.comp_def, h, log_im] using imCLM.hasFDerivAt.comp_hasDerivAt 0 hl
  · have hd := (reCLM.hasFDerivAt.comp_hasDerivAt 0 hl).exp
    have he : (fun t ↦ ‖z t‖) =ᶠ[𝓝 0] fun t ↦ Real.exp (log (z t)).re := by
      filter_upwards [hz.continuousAt.eventually_ne (show z 0 ≠ 0 by simp [h, hr.ne'])] with t ht
      rw [log_re, Real.exp_log (norm_pos_iff.mpr ht)]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [Function.comp_def, h, log_re, abs_of_pos hr, Real.exp_log hr,
      mul_div_cancel₀ _ hr.ne'] using hd

private def wave (u v : ℂ) (t : ℝ) : ℂ :=
  u * Real.cos (t / 2) + v * Real.sin (t / 2)

private theorem wave_deriv (u v : ℂ) : HasDerivAt (wave u v) (v / 2) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).div_const 2
  simpa [wave, div_eq_mul_inv, -ofReal_cos, -ofReal_sin] using!
    (h.cos.ofReal_comp.const_mul u).add (h.sin.ofReal_comp.const_mul v)

private def transverse (p : Angles) (θ t : ℝ) : Angles :=
  let c := Real.cos (p.2.1 / 2)
  let s := Real.sin (p.2.1 / 2)
  liftRow p (wave c (-(s : ℂ) * exp ((-θ : ℝ) * I)) t)
    (wave s (c * exp (θ * I)) t)

private theorem chart_transverse (p : Angles) (t : ℝ) :
    chart (transverse p p.2.2 t) = chart p * eulerMiddle t := by
  have h (a b : ℂ) : exp (b * I) * exp (I * ((a - b) / 2)) = exp (I * ((a + b) / 2)) := by
    rw [← exp_add]; congr 1; ring
  have h' (a b : ℂ) : exp (-(b * I)) * exp (I * ((a + b) / 2)) = exp (I * ((a - b) / 2)) := by
    rw [← exp_add]; congr 1; ring
  apply liftRow_eq <;>
    simp [chart, coe_euler, coe_eulerMiddle, Matrix.mul_apply, Fin.sum_univ_two, wave]
  · linear_combination sin (↑p.2.1 / 2) * sin (↑t / 2) * h' p.1 p.2.2
  · linear_combination -cos (↑p.2.1 / 2) * sin (↑t / 2) * h p.1 p.2.2

private theorem chart_transverse_quarter (p : Angles) (t : ℝ) :
    chart (transverse p (p.2.2 + π / 2) t) = chart p * eulerMiddleX t := by
  let q : Angles := (p.1, p.2.1, p.2.2 + π / 2)
  have h := congrArg (· * torusExp (-(π / 2) / 2)) (chart_transverse q t)
  rw [show chart q = chart p * torusExp (π / 2 / 2) by
    simp [chart, q, euler_mul_torusExp, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))],
    mul_assoc (chart p), mul_assoc (chart p), ← euler_def, ← eulerMiddleX_eq_euler] at h
  rw [← h]
  simp only [chart, transverse, liftRow, q, euler_mul_torusExp]
  congr 1
  ring

private def axisA : Angles := (1, 0, 0)
private def axisB : Angles := (0, 1, 0)
private def axisC : Angles := (0, 0, 1)

private def horizontal (p : Angles) : Angles :=
  (Real.sin p.2.1)⁻¹ • (axisA - Real.cos p.2.1 • axisC)

private theorem half_pos {b : ℝ} (hb : b ∈ Ioo 0 π) :
    0 < Real.cos (b / 2) ∧ 0 < Real.sin (b / 2) :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩,
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, Real.pi_pos])⟩

private theorem transverse_zero {p : Angles} (hp : p.2.1 ∈ Ioo 0 π) (θ : ℝ) :
    transverse p θ 0 = p := by
  obtain ⟨hc, hs⟩ := half_pos hp
  simp [transverse, liftRow, wave, -ofReal_cos, -ofReal_sin, arg_ofReal_of_nonneg hc.le,
    arg_ofReal_of_nonneg hs.le, abs_of_pos hc, Real.arccos_cos (by linarith [hp.1] :
      0 ≤ p.2.1 / 2) (by linarith [hp.2, Real.pi_pos]), mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]

private theorem middle_deriv {b : ℝ} (hb : b ∈ Ioo 0 π) (θ : ℝ)
    {z : ℝ → ℂ} (hz : z 0 = ↑(Real.cos (b / 2)))
    (hd : HasDerivAt (fun t ↦ ‖z t‖) (-Real.sin (b / 2) * Real.cos θ / 2) 0) :
    HasDerivAt (fun t ↦ 2 * Real.arccos ‖z t‖) (Real.cos θ) 0 := by
  obtain ⟨hc, hs⟩ := half_pos hb
  have he : ‖z 0‖ = Real.cos (b / 2) := by rw [hz, norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hsq : 1 - ‖z 0‖ ^ 2 = Real.sin (b / 2) ^ 2 := by
    rw [he, Real.sin_sq]
  have h := Real.hasDerivAt_arccos (x := ‖z 0‖) (by linarith [norm_nonneg (z 0)])
    (by nlinarith [sq_pos_of_pos hs])
  convert ((h.comp 0 hd).const_mul 2) using 1 <;> try rfl
  rw [hsq, Real.sqrt_sq hs.le]
  field_simp

private theorem transverse_deriv {p : Angles} (hp : p.2.1 ∈ Ioo 0 π) (θ : ℝ) :
    HasDerivAt (transverse p θ)
      (Real.cos θ • axisB + Real.sin θ • horizontal p) 0 := by
  obtain ⟨hc, hs⟩ := half_pos hp
  let c := Real.cos (p.2.1 / 2)
  let s := Real.sin (p.2.1 / 2)
  change 0 < s at hs
  change 0 < c at hc
  obtain ⟨ha, hr⟩ := polar_deriv
    (wave_deriv c (-(s : ℂ) * exp ((-θ : ℝ) * I))) (by simp [wave]) hc
  have hb := (polar_deriv (wave_deriv s (c * exp (θ * I))) (by simp [wave]) hs).1
  simp only [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, div_ofReal_im, div_ofReal_re, neg_mul,
    mul_im, mul_re, ofReal_im, ofReal_re, zero_mul, add_zero, sub_zero, neg_im, neg_re,
    exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, Real.sin_neg, Real.cos_neg] at ha hb hr
  have hm := middle_deriv hp θ (by simp [wave, c]) (by
    simpa only [neg_mul] using hr : HasDerivAt (fun t ↦
      ‖wave c (-(s : ℂ) * exp ((-θ : ℝ) * I)) t‖) _ 0)
  convert ((ha.add hb).const_add p.1).prodMk
    (hm.prodMk ((ha.sub hb).const_add p.2.2)) using 1
  · ext <;> simp [transverse, liftRow, c, s]
  have he : Real.sin p.2.1 = 2 * s * c := by
    simpa [s, c, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (p.2.1 / 2)
  have hf : Real.cos p.2.1 = c ^ 2 - s ^ 2 := by
    simpa [s, c, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul' (p.2.1 / 2)
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  ext <;> simp [axisB, horizontal, axisA, axisC, he, hf] <;> field_simp
  grind

private def vx (p : Angles) : Angles :=
  -Real.sin p.2.2 • axisB + Real.cos p.2.2 • horizontal p

private def vy (p : Angles) : Angles :=
  Real.cos p.2.2 • axisB + Real.sin p.2.2 • horizontal p

private theorem horizontal_diff {p : Angles} (hp : p.2.1 ∈ Ioo 0 π) :
    DifferentiableAt ℝ horizontal p := by
  have h := (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  unfold horizontal
  fun_prop (disch := assumption)

private theorem horizontal_self {p : Angles} (hp : p.2.1 ∈ Ioo 0 π) :
    fderiv ℝ horizontal p (horizontal p) = 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (horizontal p)).const_add p
  rw [one_smul] at hd
  have h := ((show DifferentiableAt ℝ horizontal (p + (0 : ℝ) • horizontal p) by
    simpa using horizontal_diff hp).hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have he : horizontal ∘ (fun t : ℝ ↦ p + t • horizontal p) = fun _ ↦ horizontal p := by
    ext <;> simp [Function.comp, horizontal, axisA, axisC]
  simpa [he] using h.symm

private theorem acceleration_algebra (s c k : ℝ) (h : s ^ 2 + c ^ 2 = 1)
    (u v : Angles) :
    (c * (c * k)) • axisB + (-(c • s • u) + (s * (c * k)) • v) +
      ((s * (s * k)) • axisB + (s • c • u + -((c * (s * k)) • v))) = k • axisB := by
  ext <;> simp [axisB] <;> grind

private theorem field_diff {p : Angles} (hp : p.2.1 ∈ Ioo 0 π) :
    DifferentiableAt ℝ vx p ∧ DifferentiableAt ℝ vy p ∧
    fderiv ℝ vx p (vx p) + fderiv ℝ vy p (vy p) = Real.cot p.2.1 • axisB := by
  have hh := (horizontal_diff hp).hasFDerivAt
  have hg := (ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)
  have hb := hasFDerivAt_const (𝕜 := ℝ) axisB p
  have hx := (hg.sin.neg.smul hb).add (hg.cos.smul hh)
  have hy := (hg.cos.smul hb).add (hg.sin.smul hh)
  refine ⟨hx.differentiableAt, hy.differentiableAt, ?_⟩
  rw [show fderiv ℝ vx p = _ from hx.fderiv, show fderiv ℝ vy p = _ from hy.fderiv]
  have hz : (horizontal p).2.2 = -Real.cot p.2.1 := by
    simp [horizontal, axisA, axisC, Real.cot_eq_cos_div_sin]; ring
  refine Eq.trans ?_ (acceleration_algebra (Real.sin p.2.2) (Real.cos p.2.2) (Real.cot p.2.1)
    (Real.sin_sq_add_cos_sq _) (fderiv ℝ horizontal p axisB) (horizontal p))
  simp [vx, vy, horizontal_self hp, hz, show axisB.2.2 = 0 from rfl]

private abbrev Hess (F : Angles → ℂ) (p : Angles) := fderiv ℝ (fderiv ℝ F) p

private theorem coordinate_second {F : Angles → ℂ} {p : Angles} (hf : ContDiffAt ℝ 2 F p)
    {u : ℝ → Angles} {v : ℝ → ℝ → Angles} {x : ℝ} {y : ℝ → ℝ} {a b : Angles}
    (hu : HasDerivAt u a x) (hx : u x = p) (hv : ∀ t, HasDerivAt (v t) b (y t))
    (hy : ∀ t, v t (y t) = u t) :
    deriv (fun t ↦ deriv (fun s ↦ F (v t s)) (y t)) x = Hess F p a b := by
  subst p
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := (hd.hasFDerivAt.comp_hasDerivAt x hu).clm_apply (hasDerivAt_const x b)
  rw [map_zero, add_zero] at h
  apply HasDerivAt.deriv
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt.eventually (hf.eventually (by norm_num))] with t ht
  have he : DifferentiableAt ℝ F (v t (y t)) := by
    rw [hy]; exact ht.differentiableAt (by norm_num)
  simpa only [hy, Function.comp_def] using (he.hasFDerivAt.comp_hasDerivAt (y t) (hv t)).deriv

private theorem laplacian_hess {F : Angles → ℂ} {p : Angles} (hf : ContDiffAt ℝ 2 F p) :
    eulerLaplacian F p = Hess F p axisB axisB +
      (Real.cot p.2.1 : ℂ) * fderiv ℝ F p axisB +
      (Hess F p axisA axisA - 2 * (Real.cos p.2.1 : ℂ) * Hess F p axisC axisA +
        Hess F p axisC axisC) / (Real.sin p.2.1 : ℂ) ^ 2 := by
  have ha (c x : ℝ) : HasDerivAt (fun a ↦ (a, p.2.1, c)) axisA x :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hb (x : ℝ) : HasDerivAt (fun b ↦ (p.1, b, p.2.2)) axisB x :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hc (x : ℝ) : HasDerivAt (fun c ↦ (p.1, p.2.1, c)) axisC x :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt
  unfold eulerLaplacian
  rw [coordinate_second hf (hb p.2.1) rfl (y := fun t ↦ t) hb (fun _ ↦ rfl),
    coordinate_second hf (ha p.2.2 p.1) rfl (y := fun t ↦ t) (ha p.2.2) (fun _ ↦ rfl),
    coordinate_second hf (hc p.2.2) rfl (y := fun _ ↦ p.1) (fun c ↦ ha c p.1) (fun _ ↦ rfl),
    coordinate_second hf (hc p.2.2) rfl (y := fun t ↦ t) hc (fun _ ↦ rfl)]
  have h : deriv (fun b ↦ F (p.1, b, p.2.2)) p.2.1 = fderiv ℝ F p axisB :=
    (hd.comp_hasDerivAt _ (hb p.2.1)).deriv
  rw [h]

private theorem rotated_hess (H : Angles →L[ℝ] Angles →L[ℝ] ℂ) (p : Angles) :
    H (vx p) (vx p) + H (vy p) (vy p) =
      H axisB axisB + H (horizontal p) (horizontal p) := by
  have h : (Real.sin p.2.2 : ℂ) ^ 2 + (Real.cos p.2.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq p.2.2
  simp [vx, vy, Complex.real_smul, -ofReal_cos, -ofReal_sin]
  linear_combination (H axisB axisB + H (horizontal p) (horizontal p)) * h

private theorem horizontal_hess {F : Angles → ℂ} {p : Angles} (hf : ContDiffAt ℝ 2 F p)
    (hp : p.2.1 ∈ Ioo 0 π) :
    Hess F p (horizontal p) (horizontal p) + Hess F p axisC axisC =
      (Hess F p axisA axisA - 2 * (Real.cos p.2.1 : ℂ) * Hess F p axisC axisA +
        Hess F p axisC axisC) / (Real.sin p.2.1 : ℂ) ^ 2 := by
  have hs : (Real.sin p.2.1 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'
  have h : (Real.sin p.2.1 : ℂ) ^ 2 + (Real.cos p.2.1 : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq p.2.1
  have he : Hess F p axisA axisC = Hess F p axisC axisA :=
    hf.isSymmSndFDerivAt (by simp) _ _
  simp [horizontal, Complex.real_smul, -ofReal_cos, -ofReal_sin, he]
  field_simp
  linear_combination Hess F p axisC axisC * h

/-- A lifted right translation with velocity field `V`. -/
private def Lifts (Y : ℝ → SU2) (V : Angles → Angles) : Prop :=
  ∀ p : Angles, p.2.1 ∈ Ioo 0 π → ∃ u : ℝ → Angles,
    u 0 = p ∧ HasDerivAt u (V p) 0 ∧ ∀ t, chart (u t) = chart p * Y t

private theorem lifts_x : Lifts eulerMiddleX vx := by
  intro p hp
  refine ⟨_, transverse_zero hp _, ?_, chart_transverse_quarter p⟩
  simpa only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, vx] using
    transverse_deriv hp (p.2.2 + π / 2)

private theorem lifts_y : Lifts eulerMiddle vy := fun p hp ↦
  ⟨_, transverse_zero hp _, transverse_deriv hp _, chart_transverse p⟩

private theorem lifts_z : Lifts (fun t ↦ torusExp (t / 2)) (fun _ ↦ axisC) := by
  intro p _
  refine ⟨fun t ↦ (p.1, p.2.1, p.2.2 + t), by simp, ?_, fun t ↦ ?_⟩
  · exact (hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).const_add _))
  · simp [chart, euler_mul_torusExp, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]

private theorem Lifts.field {Y : ℝ → SU2} {V : Angles → Angles} (h : Lifts Y V)
    {f : SU2 → ℂ} {p : Angles} (hp : p.2.1 ∈ Ioo 0 π)
    (hf : DifferentiableAt ℝ (f ∘ chart) p) :
    rightField Y f (chart p) = fderiv ℝ (f ∘ chart) p (V p) := by
  obtain ⟨u, h0, hu, he⟩ := h p hp
  have hd := hf.hasFDerivAt
  rw [← h0] at hd
  simpa only [Function.comp_def, he, h0, rightField_apply] using
    (hd.comp_hasDerivAt 0 hu).deriv

private theorem Lifts.square {Y : ℝ → SU2} {V : Angles → Angles} (h : Lifts Y V)
    {f : SU2 → ℂ} {p : Angles} (hp : p.2.1 ∈ Ioo 0 π)
    (hf : ContDiffAt ℝ 2 (f ∘ chart) p) (hv : DifferentiableAt ℝ V p) :
    rightField Y (rightField Y f) (chart p) =
      fderiv ℝ (f ∘ chart) p (fderiv ℝ V p (V p)) + Hess (f ∘ chart) p (V p) (V p) := by
  have he : rightField Y f ∘ chart =ᶠ[𝓝 p] fun q ↦ fderiv ℝ (f ∘ chart) q (V q) := by
    have hc : Continuous (fun q : Angles ↦ q.2.1) := by fun_prop
    filter_upwards [hc.continuousAt (isOpen_Ioo.mem_nhds hp),
      hf.eventually (by norm_num)] with q hq hdiff
    exact h.field hq (hdiff.differentiableAt (by norm_num))
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [h.field hp ((hd.clm_apply hv).congr_of_eventuallyEq he), he.fderiv_eq,
    fderiv_clm_apply hd hv]
  rfl

private theorem right_at (f : SU2 → ℂ) {p : Angles}
    (hf : ContDiffAt ℝ 2 (f ∘ chart) p) (hp : p.2.1 ∈ Ioo 0 π) :
    rightCasimir f (chart p) = eulerLaplacian (f ∘ chart) p := by
  obtain ⟨hx, hy, ha⟩ := field_diff hp
  rw [rightCasimir_apply, lifts_x.square hp hf hx, lifts_y.square hp hf hy,
    lifts_z.square hp hf (differentiableAt_const _), fderiv_const_apply,
    show (0 : Angles →L[ℝ] Angles) axisC = 0 from rfl, map_zero, zero_add,
    add_add_add_comm, ← map_add, ha, map_smul, Complex.real_smul,
    rotated_hess, add_assoc, add_assoc, horizontal_hess hf hp, laplacian_hess hf]
  ring

/-- **The right Casimir in Euler angles.** At a point `p = (α, β, γ)` with `0 < β < π`,
for `f` whose pullback by `euler` is `C²` at `p`, `rightCasimir f` is `eulerLaplacian`
of the pullback. -/
public theorem rightCasimir_euler (f : SU2 → ℂ) {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f (euler q.1 q.2.1 q.2.2)) p)
    (hp : p.2.1 ∈ Ioo 0 π) :
    rightCasimir f (euler p.1 p.2.1 p.2.2) =
      eulerLaplacian (fun q ↦ f (euler q.1 q.2.1 q.2.2)) p :=
  right_at f hf hp

private theorem left_square (Y : ℝ → SU2) (hy : ∀ t, Y (-t) = (Y t)⁻¹)
    (f : SU2 → ℂ) (g : SU2) :
    leftField Y (leftField Y f) g =
      rightField Y (rightField Y (fun h ↦ f h⁻¹)) g⁻¹ := by
  have he (g : SU2) : rightField Y (fun h ↦ f h⁻¹) g = -leftField Y f g⁻¹ := by
    simpa only [rightField_apply, leftField_apply, mul_inv_rev, hy, neg_zero] using
      deriv_comp_neg (fun t ↦ f (Y t * g⁻¹)) 0
  rw [rightField_apply]
  simp_rw [he, mul_inv_rev, inv_inv, ← hy]
  change _ = deriv (-(fun t ↦ leftField Y f (Y (-t) * g))) 0
  rw [deriv.neg, deriv_comp_neg (fun t ↦ leftField Y f (Y t * g)), neg_zero, neg_neg]
  exact leftField_apply Y (leftField Y f) g

private def reverseAngles (p : Angles) : Angles := (π - p.2.2, p.2.1, -π - p.1)

private def reverseAnglesInv (p : Angles) : Angles := (-π - p.2.2, p.2.1, π - p.1)

private theorem reverseAngles_inv_apply (p : Angles) :
    reverseAngles (reverseAnglesInv p) = p := by
  ext <;> simp [reverseAngles, reverseAnglesInv]

private theorem reverseAnglesInv_apply (p : Angles) :
    reverseAnglesInv (reverseAngles p) = p := by
  ext <;> simp [reverseAngles, reverseAnglesInv]

private theorem chart_reverse (p : Angles) : chart (reverseAngles p) = (chart p)⁻¹ := by
  simp only [chart, reverseAngles, euler_inv]
  rw [euler_def (-_), eulerMiddle_neg_eq_euler, euler_def π, euler_def, sub_eq_add_neg,
    sub_eq_add_neg, add_comm π, add_div, add_div, torusExp_add, torusExp_add]
  simp [mul_assoc]

private theorem chart_reverseInv (p : Angles) : (chart p)⁻¹ = chart (reverseAnglesInv p) := by
  have h := congrArg Inv.inv (chart_reverse (reverseAnglesInv p))
  simpa [reverseAngles_inv_apply] using h

private theorem laplacian_reverse {F : Angles → ℂ} {p : Angles}
    (hf : ContDiffAt ℝ 2 F (reverseAngles p)) :
    eulerLaplacian (F ∘ reverseAngles) p = eulerLaplacian F (reverseAngles p) := by
  have ha (c x : ℝ) : HasDerivAt (fun a ↦ (π - c, p.2.1, -π - a)) (-axisC) x := by
    simpa [axisC] using (hasDerivAt_const x (π - c)).prodMk
      ((hasDerivAt_const x p.2.1).prodMk ((hasDerivAt_id' x).const_sub (-π)))
  have hc (x : ℝ) : HasDerivAt (fun c ↦ (π - c, p.2.1, -π - p.1)) (-axisA) x := by
    simpa [axisA] using ((hasDerivAt_id' x).const_sub π).prodMk
      ((hasDerivAt_const x p.2.1).prodMk (hasDerivAt_const x (-π - p.1)))
  have he : Hess F (reverseAngles p) axisA axisC = Hess F (reverseAngles p) axisC axisA :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have h := laplacian_hess hf
  have hb (x : ℝ) : HasDerivAt (fun b ↦ (π - p.2.2, b, -π - p.1)) axisB x :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hd : deriv (fun b ↦ F (π - p.2.2, b, -π - p.1)) p.2.1 =
      fderiv ℝ F (reverseAngles p) axisB :=
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt _ (hb p.2.1)).deriv
  rw [h]
  simp only [eulerLaplacian, Function.comp_apply, reverseAngles]
  rw [coordinate_second hf (hb p.2.1) rfl (y := fun t ↦ t) hb (fun _ ↦ rfl), hd,
    coordinate_second hf (ha p.2.2 p.1) rfl (y := fun t ↦ t) (ha p.2.2) (fun _ ↦ rfl),
    coordinate_second hf (hc p.2.2) rfl (y := fun _ ↦ p.1) (fun c ↦ ha c p.1) (fun _ ↦ rfl),
    coordinate_second hf (hc p.2.2) rfl (y := fun t ↦ t) hc (fun _ ↦ rfl)]
  have hneg (L : Angles →L[ℝ] ℂ) (v : Angles) : (-L) v = -(L v) := rfl
  simp only [map_neg, hneg, neg_neg, reverseAngles]
  simp only [reverseAngles] at he
  rw [he]
  ring

private theorem leftCasimir_eq_rightCasimir_inv (f : SU2 → ℂ) (g : SU2) :
    leftCasimir f g = rightCasimir (fun h ↦ f h⁻¹) g⁻¹ := by
  have hz (t : ℝ) : torusExp (-t / 2) = (torusExp (t / 2))⁻¹ := by
    rw [neg_div, torusExp_neg]
  rw [leftCasimir_apply, rightCasimir_apply,
    left_square eulerMiddleX eulerMiddleX_neg, left_square eulerMiddle eulerMiddle_neg,
    left_square (fun t ↦ torusExp (t / 2)) hz]

/-- **The left Casimir in Euler angles.** At a point `p = (α, β, γ)` with `0 < β < π`,
for `f` whose pullback by `euler` is `C²` at `p`, `leftCasimir f` is `eulerLaplacian`
of the pullback. -/
public theorem leftCasimir_euler (f : SU2 → ℂ) {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ f (euler q.1 q.2.1 q.2.2)) p)
    (hp : p.2.1 ∈ Ioo 0 π) :
    leftCasimir f (euler p.1 p.2.1 p.2.2) =
      eulerLaplacian (fun q ↦ f (euler q.1 q.2.1 q.2.2)) p := by
  have hf' : ContDiffAt ℝ 2 (f ∘ chart) p := hf
  have hcomp : ((fun h ↦ f h⁻¹) ∘ chart) = (f ∘ chart) ∘ reverseAnglesInv := by
    ext q
    simp only [Function.comp_apply, chart_reverseInv]
  have hcd : ContDiffAt ℝ 2 ((fun h ↦ f h⁻¹) ∘ chart) (reverseAngles p) := by
    rw [hcomp]
    refine ContDiffAt.comp (reverseAngles p) (by simpa only [reverseAnglesInv_apply] using hf') ?_
    unfold reverseAnglesInv
    fun_prop
  have hrev : ((fun h ↦ f h⁻¹) ∘ chart) ∘ reverseAngles = f ∘ chart := by
    ext q
    simp only [Function.comp_apply, chart_reverse, inv_inv]
  change leftCasimir f (chart p) = eulerLaplacian (f ∘ chart) p
  rw [leftCasimir_eq_rightCasimir_inv, ← chart_reverse, right_at _ hcd hp,
    ← laplacian_reverse hcd, hrev]

/-- **Matrix elements are eigenfunctions of `eulerLaplacian`** on the chart `0 < β < π`,
with eigenvalue `-j (j + 1)` for `j = d / 2`. -/
public theorem eulerLaplacian_matrixElement (d : ℕ) (i k : Fin (d + 1)) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Ioo 0 π) :
    eulerLaplacian (fun q ↦ matrixElement d i k (euler q.1 q.2.1 q.2.2)) p =
      -((d / 2 : ℂ) * (d / 2 + 1)) * matrixElement d i k (euler p.1 p.2.1 p.2.2) := by
  have hcd :
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ matrixElement d i k (euler q.1 q.2.1 q.2.2)) p := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ matrixElement d i k (euler q.1 q.2.1 q.2.2)) =
        fun q ↦ exp (I * (magneticWeight d i * Complex.ofRealCLM q.1)) *
          Complex.ofRealCLM (wignerSmallD d i k q.2.1) *
          exp (I * (magneticWeight d k * Complex.ofRealCLM q.2.2)) := by
      ext q
      exact matrixElement_euler d i k q.1 q.2.1 q.2.2
    rw [heq]
    have hw : ContDiff ℝ 2 (wignerSmallD d i k) := by
      have hfun : wignerSmallD d i k = fun β ↦
          if (i : ℕ) ≤ d ∧ (k : ℕ) ≤ d then
            Real.sqrt (((i : ℕ).factorial * (d - i).factorial : ℕ) /
                ((k : ℕ).factorial * (d - k).factorial : ℕ)) *
              ∑ s ∈ Finset.range (d - i + 1),
                (((k : ℕ).choose (d - i - s) * (d - k).choose s : ℕ) : ℝ) * (-1) ^ (d - i - s) *
                  Real.cos (β / 2) ^ (2 * s + i + k - d) *
                  Real.sin (β / 2) ^ (2 * d - i - k - 2 * s)
          else 0 := funext fun β ↦ wignerSmallD_def d i k β
      rw [hfun]
      split_ifs <;> fun_prop
    have hw' : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ Complex.ofRealCLM (wignerSmallD d i k q.2.1)) :=
      (Complex.ofRealCLM.contDiff.comp hw).comp (contDiff_fst.comp contDiff_snd)
    have ha : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
        exp (I * (magneticWeight d i * Complex.ofRealCLM q.1))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst)))
    have hc : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
        exp (I * (magneticWeight d k * Complex.ofRealCLM q.2.2))) :=
      Complex.contDiff_exp.comp (contDiff_const.mul (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))))
    exact ((ha.mul hw').mul hc).contDiffAt
  rw [← rightCasimir_euler (matrixElement d i k) hcd hp, rightCasimir_matrixElement]

end

end TauCeti.SU2

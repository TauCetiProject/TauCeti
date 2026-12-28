/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RingTheory.Robba.Evaluation
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Differentiating Laurent series at points of an annulus

On an open set of radii, evaluation of a convergent Laurent series commutes with the formal
derivation. The nonnegative powers are a power series in the coordinate and the nonpositive
powers are a power series in its inverse. Each can be differentiated inside its own radius of
convergence.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

namespace LaurentOn

variable {K L : Type*} [NormedField K] [NontriviallyNormedField L] [NormedAlgebra K L]
  {I : Set ℝ}

private theorem hasSum_zpow_of_derivative {a : ℤ → L} {x v : L} (hx : x ≠ 0)
    (h : HasSum (fun n : ℤ ↦ laurentDerivative L a n * x ^ n) v) :
    HasSum (fun n : ℤ ↦ (n : L) * a n * x ^ n) (v * x) := by
  have hs := ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 h).mul_right x
  refine hs.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.subRight_apply, laurentDerivative_apply, sub_add_cancel,
    zsmul_eq_mul, mul_assoc]
  rw [← zpow_add_one₀ hx, sub_add_cancel]

variable [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L]
  [Fact (I ∩ Set.Ioi 0).Nonempty]

/-- At every nonzero point whose norm is interior to the set of convergence radii, the derivative
of the value of a Laurent series is the value of its formal derivative. -/
theorem hasDerivAt_eval (f : LaurentOn K I) {x : L} (hx : x ≠ 0)
    (hI : ‖x‖ ∈ interior I) :
    HasDerivAt (laurentSeriesEval f.val)
      (eval K I x (interior_subset hI) hx (derivative K I f)) x := by
  let a : ℤ → L := fun n ↦ algebraMap K L (f.val n)
  have hxpos := norm_pos_iff.2 hx
  have hnhds : I ∈ 𝓝 ‖x‖ := mem_interior_iff_mem_nhds.1 hI
  -- Use a larger radius for the positive powers and a smaller one for the negative powers.
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem hnhds (Ioi_mem_nhds hxpos))
  obtain ⟨r, hxr, hru⟩ := exists_between hu
  obtain ⟨s, hls, hsx⟩ := exists_between hl
  have hr := hsub (show r ∈ Set.Ioo l u from ⟨hl.trans hxr, hru⟩)
  have hs := hsub (show s ∈ Set.Ioo l u from ⟨hls, hsx.trans hu⟩)
  let r' : ℝ≥0 := ⟨r, hr.2.le⟩
  let s' : ℝ≥0 := ⟨s, hs.2.le⟩
  have hxr' : ‖x‖ₑ < (r' : ℝ≥0∞) := by
    exact ENNReal.coe_lt_coe.2 hxr
  have hsx' : (s' : ℝ≥0∞) < ‖x‖ₑ := by
    exact ENNReal.coe_lt_coe.2 hsx
  have hsinv : ‖x⁻¹‖ₑ < ((s'⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [eNorm_inv hx, ENNReal.coe_inv (by exact ne_of_gt hs.2)]
    exact ENNReal.inv_lt_inv.mpr hsx'
  have hp := hasDerivAt_tsum_mul_pow_of_ne_zero (fun n ↦ a n) hx
    (hxr'.trans_le (radius_posPart (L := L) f hr.1 hr.2))
  have hn := hasDerivAt_tsum_mul_pow_of_ne_zero (fun n ↦ a (-n)) (inv_ne_zero hx)
    (hsinv.trans_le (radius_negPart (L := L) f hs.1 hs.2))
  have h := (hp.add (hn.comp x (hasDerivAt_inv hx))).sub_const (a 0)
  have hd := (hasSum_eval (interior_subset hI) hx (derivative K I f)).congr_fun
    (g := fun n : ℤ ↦ laurentDerivative L a n * x ^ n) fun n ↦ by
      simp only [Algebra.smul_def (R := K), IsConvolutionRing.coe_derivative,
        laurentDerivative_apply, map_zsmul, a]
  have hw := hasSum_zpow_of_derivative hx hd
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · obtain ⟨hp', hn'⟩ := summable_int_iff_summable_nat_and_neg.mp hw.summable
    have hsplit := Summable.tsum_of_nat_of_neg (f := fun n : ℤ ↦ (n : L) * a n * x ^ n) hp' hn'
    simp only [Int.cast_natCast, Int.cast_neg, neg_mul, zpow_neg, zpow_natCast, ← inv_pow, tsum_neg,
      Int.cast_zero, zero_mul, sub_zero] at hsplit
    rw [← mul_inv_cancel_right₀ hx (eval K I x (interior_subset hI) hx (derivative K I f)),
      ← hw.tsum_eq, hsplit]
    simp only [inv_inv]
    field_simp
  · have hnear : ∀ᶠ y : L in 𝓝 x, ‖y‖ ∈ I ∧ y ≠ 0 :=
      (continuous_norm.continuousAt.eventually hnhds).and (eventually_ne_nhds hx)
    filter_upwards [hnear] with y hy
    have hf : Summable (fun n : ℤ ↦ a n * y ^ n) := by
      simpa only [a, Algebra.smul_def] using (hasSum_eval hy.1 hy.2 f).summable
    obtain ⟨hp', hn'⟩ := summable_int_iff_summable_nat_and_neg.mp hf
    simpa only [Pi.add_apply, Function.comp_apply, laurentSeriesEval_def, Algebra.smul_def,
      zpow_neg, zpow_natCast, inv_pow, zpow_zero, mul_one, a]
      using Summable.tsum_of_nat_of_neg (f := fun n : ℤ ↦ a n * y ^ n) hp' hn'

end LaurentOn

end TauCeti

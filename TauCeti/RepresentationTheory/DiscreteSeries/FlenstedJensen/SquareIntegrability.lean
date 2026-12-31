/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.DoubledParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Decay

/-!
# Square integrability and formal degree of Flensted-Jensen's function

Let `ε : ι → ℤˣ` be signs, `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group of `diag(ε)`,
and `l = 2λ` a doubled Harish-Chandra parameter of gap `h` (`TauCeti.DiscreteSeries.HasGap h ε l`).
Let `c_λ` be Flensted-Jensen's function. It satisfies the weighted decay `|c_λ(g)| · ‖g‖^c ≤ 2^c`
for natural `c ≤ h` in the `L²` operator norm
(`TauCeti.DiscreteSeries.norm_flenstedJensen_mul_norm_pow_le`).

Let `μ` be a left-invariant measure on `U(ε)` finite on compact sets. By the integrability criterion
for polynomial decay (`Matrix.unitaryGroupOf.integrable_of_norm_mul_rpow_le`), `c_λ` is square
integrable for `μ` as soon as `2 |ι|² < h`, and `g ↦ c_λ(g) ‖g‖^C` is integrable for `μ` as soon as
`4 |ι|² + C < h`.

For `n` indices `Fin n`, let `deg_λ` be the formal degree, taken for the compact-dual measure
`Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix ε)`, and `e_λ = deg_λ · conj c_λ` the
discrete-series kernel. Then `e_λ ∈ L²(U(ε), μ)` for every `μ` as above (unconditionally, since
`deg_λ = 0` when `c_λ` is not square integrable), `deg_λ > 0` as soon as `2 n² < h`, and
`g ↦ ‖e_λ(g)‖ ‖g‖^C` is integrable as soon as `4 n² + C < h`. In particular, for a
parameter of large
gap `500 n³ + A` (`TauCeti.DiscreteSeries.HasLargeGap A ε l`), this and the kernel decay
`TauCeti.DiscreteSeries.norm_flenstedJensenKernel_mul_norm_pow_le` supply the moment and decay
conditions of `TauCeti.CMType.isCuspKernel_prod_unitaryAt` for `e_λ`.

## Main results

* `MeasureTheory.Measure.integrable_flenstedJensen_mul_norm_pow`: `g ↦ c_λ(g) * ‖g‖ ^ C` is
  integrable for `4 |ι|² + C < h`.
* `MeasureTheory.Measure.memLp_flenstedJensen`: `c_λ ∈ L²(U(ε), μ)` for `2 |ι|² < h`.
* `TauCeti.DiscreteSeries.formalDegree_pos`, `TauCeti.DiscreteSeries.HasLargeGap.formalDegree_pos`:
  `0 < formalDegree ε l`.
* `MeasureTheory.Measure.memLp_flenstedJensenKernel`: `e_λ ∈ L²(U(ε), μ)`.
* `MeasureTheory.Measure.integrable_norm_flenstedJensenKernel_mul_norm_pow`,
  `TauCeti.DiscreteSeries.HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow`:
  `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable, for `4 n² + C < h` and for `C ≤ A + 1` respectively.

## Provenance

Adapted from `New.HCParam.HasLargeGap.integrable_mul_norm_pow`,
`New.HCParam.HasLargeGap.memLp`, `New.formalDegree_pos` and
`New.HCParam.HasLargeGap.integrable_dsKernel_mul_norm_pow` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
descended from <https://github.com/lsernau/grh-lean>, Copyright 2026 Anthropic, PBC). The
integrability statements are given at the sharper `HasGap` threshold (`2 |ι|² < h` for `L²` and
`4 |ι|² + C < h` for the `C`-th moment) and for any left-invariant measure finite on compact sets.
-/

public section

noncomputable section

open Matrix MeasureTheory TauCeti.Fock
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-! ### Integrability and square integrability -/

section Integrability

variable [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]
  (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- **Weighted integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, a parameter `l = 2λ` of gap `h`, and `C : ℕ` with `4 |ι|² + C < h`,
the function `g ↦ c_λ(g) * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem _root_.MeasureTheory.Measure.integrable_flenstedJensen_mul_norm_pow
    {h C : ℕ} (hg : HasGap h ε l) (hC : 4 * Fintype.card ι ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      flenstedJensen ε l g.val.val * (‖g.val.val‖ : ℂ) ^ C) μ := by
  refine unitaryGroupOf.integrable_of_norm_mul_rpow_le μ signMatrix_mem_unitary
    (A := (h - C : ℕ)) (K := 2 ^ h)
    ((continuous_flenstedJensen ε l).mul ((Complex.continuous_ofReal.comp
      unitaryGroupOf.continuous_val.norm).pow C)).aestronglyMeasurable
    (two_mul_finrank_real_matrix_complex_lt (by omega)) (.of_forall fun g ↦ ?_)
  rw [Real.rpow_natCast, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (by omega)]
  exact norm_flenstedJensen_mul_norm_pow_le hg le_rfl g

/-- **Square integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, and a parameter `l = 2λ` of gap `h > 2 |ι|²`,
`c_λ ∈ L²(U(ε), μ)`. -/
theorem _root_.MeasureTheory.Measure.memLp_flenstedJensen
    {h : ℕ} (hg : HasGap h ε l) (hh : 2 * Fintype.card ι ^ 2 < h) :
    MemLp (fun g : unitaryGroup ε ↦ flenstedJensen ε l g.val.val) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_flenstedJensen ε l).aestronglyMeasurable]
  refine unitaryGroupOf.integrable_of_norm_mul_rpow_le μ signMatrix_mem_unitary
    (A := (h * 2 : ℕ)) (K := (2 ^ h) ^ 2)
    ((continuous_flenstedJensen ε l).norm.pow 2).aestronglyMeasurable
    (two_mul_finrank_real_matrix_complex_lt (by omega)) (.of_forall fun g ↦ ?_)
  rw [Real.rpow_natCast, norm_pow, norm_norm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_flenstedJensen_mul_norm_pow_le hg le_rfl g) 2

end Integrability

/-! ### Positivity of the formal degree and moments of the kernel -/

section Kernel

variable {n : ℕ} {ε : Fin n → ℤˣ} {l : Fin n → ℤ} [MeasurableSpace (unitaryGroup ε)]

/-- **Positivity of the formal degree.** For a parameter `l = 2λ` of gap `h > 2 n²`,
the formal degree `formalDegree ε l = (∫ |c_λ|² dμ^{cd})⁻¹` is strictly positive. -/
theorem formalDegree_pos [BorelSpace (unitaryGroup ε)] {h : ℕ}
    (hg : HasGap h ε l) (hh : 2 * n ^ 2 < h) : 0 < formalDegree ε l := by
  rw [formalDegree_def, inv_pos]
  have hmem := (unitaryGroupOf.compactDualMeasure (signMatrix ε)).memLp_flenstedJensen hg
    (by simpa using hh)
  have hint := (memLp_two_iff_integrable_sq_norm
    (continuous_flenstedJensen ε l).aestronglyMeasurable).1 hmem
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    ((continuous_flenstedJensen ε l).norm.pow 2) hint (fun _ ↦ sq_nonneg _) (by simp)

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, the formal degree is strictly positive. -/
theorem HasLargeGap.formalDegree_pos [BorelSpace (unitaryGroup ε)] {A : ℕ}
    (hg : HasLargeGap A ε l) : 0 < formalDegree ε l := by
  obtain ⟨h, hgap, hlt⟩ := hg.exists_hasGap_lt
  rw [Fintype.card_fin] at hlt
  exact DiscreteSeries.formalDegree_pos hgap (by omega)

/-- **Square integrability of the Flensted-Jensen kernel.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, `e_λ ∈ L²(U(ε), μ)` (when `c_λ` is not square integrable for the
compact-dual measure, `formalDegree ε l = 0` and `e_λ = 0`). -/
theorem _root_.MeasureTheory.Measure.memLp_flenstedJensenKernel
    [BorelSpace (unitaryGroup ε)] (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] :
    MemLp (fun g : unitaryGroup ε ↦ flenstedJensenKernel ε l g.val.val) 2 μ := by
  by_cases h : Integrable (fun g : unitaryGroup ε ↦ ‖flenstedJensen ε l g.val.val‖ ^ 2)
      (unitaryGroupOf.compactDualMeasure (signMatrix ε))
  · have hmem : MemLp (fun g : unitaryGroup ε ↦ flenstedJensen ε l g.val.val) 2
        (unitaryGroupOf.compactDualMeasure (signMatrix ε)) :=
      (memLp_two_iff_integrable_sq_norm (continuous_flenstedJensen ε l).aestronglyMeasurable).2 h
    rw [Measure.isMulLeftInvariant_eq_smul μ (unitaryGroupOf.compactDualMeasure (signMatrix ε))]
    have hmem' := ((hmem.smul_measure (c := (Measure.haarScalarFactor μ
      (unitaryGroupOf.compactDualMeasure (signMatrix ε)) : ENNReal))
      ENNReal.coe_ne_top).star).const_mul (formalDegree ε l : ℂ)
    simpa only [flenstedJensenKernel_apply, Pi.star_apply, RCLike.star_def,
      ENNReal.smul_def] using hmem'
  · have hdeg : formalDegree ε l = 0 := by
      rw [formalDegree_def, integral_undef h, _root_.inv_zero]
    have hzero : (fun g : unitaryGroup ε ↦ flenstedJensenKernel ε l g.val.val) = 0 := by
      ext g
      simp [flenstedJensenKernel_apply, hdeg]
    rw [hzero]
    exact MemLp.zero

/-- **Moment integrability of the Flensted-Jensen kernel.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, a parameter `l = 2λ` of gap `h`, and `C : ℕ` with `4 n² + C < h`,
the function `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem _root_.MeasureTheory.Measure.integrable_norm_flenstedJensenKernel_mul_norm_pow
    [BorelSpace (unitaryGroup ε)] (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {h C : ℕ} (hg : HasGap h ε l) (hC : 4 * n ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ C) μ := by
  have hint := (μ.integrable_flenstedJensen_mul_norm_pow hg (by simpa using hC)).norm.const_mul
    ‖(formalDegree ε l : ℂ)‖
  simpa only [flenstedJensenKernel_apply, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
    norm_norm, mul_assoc] using hint

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, `C ≤ A + 1`, and a left-invariant measure
`μ` on `U(ε)` finite on compact sets, `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow
    [BorelSpace (unitaryGroup ε)] {A C : ℕ} (hg : HasLargeGap A ε l) (hC : C ≤ A + 1)
    (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ C) μ := by
  obtain ⟨h, hgap, hlt⟩ := hg.exists_hasGap_lt
  rw [Fintype.card_fin] at hlt
  exact μ.integrable_norm_flenstedJensenKernel_mul_norm_pow hgap (by omega)

end Kernel

end TauCeti.DiscreteSeries

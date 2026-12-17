/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.InnerProductSpace.WeightedMean
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.LatticeFolding

/-!
# The best predictor from a lattice

A stationary random field on `ℝ^d` with spectral density `f` is observed at the points of the
lattice `δℤ^d`. A predictand with spectral transfer function `H` (for instance `H ω = e^{i⟨ω, x⟩}`
for the value of the field at `x`) has as best linear predictor the transfer function obtained by
averaging `H` over the aliases `ω + (2π/δ) j`, `j ∈ ℤ^d`, of each frequency, with weights `f`:
the prediction error has transfer function

`latticeError f δ H ω = H ω - ∑ⱼ f(ωⱼ) H(ωⱼ) / ∑ⱼ f(ωⱼ)`, with `ωⱼ = ω + (2π/δ) j`.

The functions of the observations are, in the spectral domain, the `2π/δ`-periodic functions, and
the predictor `H - latticeError f δ H` is the periodic function closest to `H` in `L²(f)`
(`TauCeti.latticeError_isMinimal`). The proof folds `ℝ^d` onto a cell of the lattice
`(2π/δ)ℤ^d`: an integral over `ℝ^d` is the integral over the cell of the sum over the aliases
(`TauCeti.exists_lintegral_eq_setLIntegral_tsum_latticePoint`), and pointwise in the cell the
problem is a weighted least-squares problem over the constants, solved by the weighted mean
(`TauCeti.tsum_ofReal_norm_sub_mean_le`).

## Main definitions

* `TauCeti.latticeError f δ H`: the transfer function of the error of the lattice predictor.

## Main results

* `TauCeti.latticeError_eq_zero_of_periodic`: a periodic predictand, such as the value of the
  field at an observed site, is predicted without error wherever the alias sum of `f` is nonzero.
* `TauCeti.aestronglyMeasurable_sub_latticeError`: the predictor `H - latticeError f δ H` is almost
  everywhere strongly measurable if `f` and `H` are.
* `TauCeti.latticeError_isMinimal`: for measurable `f ≥ 0`, `δ ≠ 0` and measurable `H` with
  `∫ ‖H‖² f < ∞`, the predictor `H - latticeError f δ H` is `2π/δ`-periodic in every coordinate,
  `∫ ‖latticeError f δ H‖² f < ∞`, and it minimizes `∫ ‖H - G‖² f` over the measurable
  `2π/δ`-periodic `G` with `∫ ‖G‖² f < ∞`.

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer, 1999, §3.8,
  (47)–(48), pp. 98–99, and the proof of Theorem 10, p. 102.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TauCeti

variable {d : ℕ}

/-- The **lattice prediction error** in the spectral domain: for a predictand with spectral
transfer function `H`, observed on the lattice `δℤ^d` under the spectral density `f`, the error of
the best linear predictor has transfer function
`H(ω) − ∑ⱼ f(ω + 2πj/δ) H(ω + 2πj/δ) / ∑ⱼ f(ω + 2πj/δ)`. Where the sums do not converge they
take Lean's junk value `0`, and so does the quotient where the denominator vanishes. -/
noncomputable def latticeError (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) : ℂ :=
  H ω - (∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
      H (ω + (2 * Real.pi / δ) • latticePoint j)) /
    ∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ)

/-- Unfolds `TauCeti.latticeError`. -/
theorem latticeError_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    latticeError f δ H ω = H ω -
      (∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
        H (ω + (2 * Real.pi / δ) • latticePoint j)) /
          ∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) :=
  (rfl)

/-- The lattice predictor `H - latticeError f δ H` is the `f`-weighted mean of `H` over the
aliases `ω + 2πj/δ`. -/
theorem sub_latticeError_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) :
    H ω - latticeError f δ H ω =
      (∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
        H (ω + (2 * Real.pi / δ) • latticePoint j)) /
          ∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) := by
  rw [latticeError_def, sub_sub_cancel]

/-- The lattice predictor `H - latticeError f δ H` is `2π/δ`-periodic in every coordinate. -/
theorem sub_latticeError_add_smul_latticePoint (f : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℂ) (ω : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    (H - latticeError f δ H) (ω + (2 * Real.pi / δ) • latticePoint k) =
      (H - latticeError f δ H) ω := by
  simp only [Pi.sub_apply, sub_latticeError_apply, add_assoc, ← smul_add, ← latticePoint_add]
  congr 1
  · exact (Equiv.addLeft k).tsum_eq fun j ↦ (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
      H (ω + (2 * Real.pi / δ) • latticePoint j)
  · exact (Equiv.addLeft k).tsum_eq fun j ↦ (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ)

variable {f : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {H : EuclideanSpace ℝ (Fin d) → ℂ}

/-- A `2π/δ`-periodic predictand, such as `ω ↦ e^{i⟨ω, x⟩}` for an observed site `x ∈ δℤ^d`, is
predicted without error wherever the alias sum of `f` is nonzero. -/
theorem latticeError_eq_zero_of_periodic {ω : EuclideanSpace ℝ (Fin d)}
    (hH : ∀ k, H (ω + (2 * Real.pi / δ) • latticePoint k) = H ω)
    (hW : ∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) ≠ 0) :
    latticeError f δ H ω = 0 := by
  rw [latticeError_def]
  simp_rw [hH]
  rw [tsum_mul_right, mul_div_cancel_left₀ _ hW, sub_self]

/-- The lattice predictor `H - latticeError f δ H` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_sub_latticeError (hfm : AEStronglyMeasurable f)
    (hHm : AEStronglyMeasurable H) : AEStronglyMeasurable (H - latticeError f δ H) := by
  have hshift {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : AEStronglyMeasurable φ) (j : Fin d → ℤ) :
      AEStronglyMeasurable fun ω ↦ φ (ω + (2 * Real.pi / δ) • latticePoint j) :=
    hφ.comp_measurePreserving (measurePreserving_add_right volume _)
  have hf (j : Fin d → ℤ) := hshift (Complex.continuous_ofReal.comp_aestronglyMeasurable hfm) j
  have hP : H - latticeError f δ H = fun ω ↦
      (∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
        H (ω + (2 * Real.pi / δ) • latticePoint j)) /
          ∑' j : Fin d → ℤ, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) :=
    funext fun ω ↦ sub_latticeError_apply f δ H ω
  rw [hP]
  exact (AEStronglyMeasurable.tsum fun j ↦ (hf j).mul (hshift hHm j)).div₀
    (AEStronglyMeasurable.tsum hf)

/-- The lattice predictor does at least as well as every measurable periodic `G`, in the
`ℝ≥0∞`-valued integral. -/
private theorem lintegral_ofReal_latticeError_le (hf : ∀ ω, 0 ≤ f ω)
    (hfm : AEStronglyMeasurable f) (hδ : δ ≠ 0) (hHm : AEStronglyMeasurable H)
    (hH : Integrable fun ω ↦ ‖H ω‖ ^ 2 * f ω) {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ∀ ω k, G (ω + (2 * Real.pi / δ) • latticePoint k) = G ω)
    (hGm : AEStronglyMeasurable G) : ∫⁻ ω, ENNReal.ofReal (‖latticeError f δ H ω‖ ^ 2 * f ω) ≤
      ∫⁻ ω, ENNReal.ofReal (‖H ω - G ω‖ ^ 2 * f ω) := by
  have hc : 2 * Real.pi / δ ≠ 0 := div_ne_zero (by positivity) hδ
  obtain ⟨s, -, hfold⟩ := exists_lintegral_eq_setLIntegral_tsum_latticePoint (ι := Fin d) hc
  have hsH := ae_summable_latticePoint hc hH
  have hPm := aestronglyMeasurable_sub_latticeError (δ := δ) hfm hHm
  have hper := sub_latticeError_add_smul_latticePoint f δ H
  set P := H - latticeError f δ H
  have hP (ω : EuclideanSpace ℝ (Fin d)) : latticeError f δ H ω = H ω - P ω := by
    simp [P]
  -- Folding a periodic `Q` onto the cell.
  have hfoldQ {Q : EuclideanSpace ℝ (Fin d) → ℂ} (hQ : ∀ ω k,
      Q (ω + (2 * Real.pi / δ) • latticePoint k) = Q ω) (hQm : AEStronglyMeasurable Q) :
      ∫⁻ ω, ENNReal.ofReal (‖H ω - Q ω‖ ^ 2 * f ω) = ∫⁻ ω in s, ∑' j, ENNReal.ofReal
        (‖H (ω + (2 * Real.pi / δ) • latticePoint j) - Q ω‖ ^ 2 *
          f (ω + (2 * Real.pi / δ) • latticePoint j)) := by
    rw [hfold (fun ω ↦ ENNReal.ofReal (‖H ω - Q ω‖ ^ 2 * f ω))
      (((hHm.sub hQm).norm.pow 2).mul hfm).aemeasurable.ennreal_ofReal]
    simp only [hQ]
  -- Pointwise on the cell, the weighted mean is the best constant.
  simp_rw [hP]
  rw [hfoldQ hper hPm, hfoldQ hG hGm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hsH] with ω hω
  have hmean : P ω = (∑' j, f (ω + (2 * Real.pi / δ) • latticePoint j))⁻¹ •
      ∑' j, f (ω + (2 * Real.pi / δ) • latticePoint j) •
        H (ω + (2 * Real.pi / δ) • latticePoint j) := by
    simp only [P, Pi.sub_apply, sub_latticeError_apply, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_tsum, div_eq_inv_mul]
  rw [hmean]
  exact tsum_ofReal_norm_sub_mean_le (fun j ↦ hf _) hω (G ω)

/-- **The best predictor from a lattice.** Let `f ≥ 0` be measurable, `δ ≠ 0`, and `H` measurable
with `∫ ‖H‖² f < ∞`. Then the predictor `H - latticeError f δ H` is `2π/δ`-periodic in every
coordinate, `∫ ‖latticeError f δ H‖² f < ∞`, and among all measurable `2π/δ`-periodic `G` with
`∫ ‖G‖² f < ∞` the predictor minimizes `∫ ‖H - G‖² f`. -/
theorem latticeError_isMinimal (hf : ∀ ω, 0 ≤ f ω) (hfm : AEStronglyMeasurable f) (hδ : δ ≠ 0)
    (hHm : AEStronglyMeasurable H) (hH : Integrable fun ω ↦ ‖H ω‖ ^ 2 * f ω) :
    (∀ ω k, (H - latticeError f δ H) (ω + (2 * Real.pi / δ) • latticePoint k) =
        (H - latticeError f δ H) ω) ∧
      Integrable (fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω) ∧
      ∀ G : EuclideanSpace ℝ (Fin d) → ℂ,
        (∀ ω k, G (ω + (2 * Real.pi / δ) • latticePoint k) = G ω) →
        AEStronglyMeasurable G → Integrable (fun ω ↦ ‖G ω‖ ^ 2 * f ω) →
        ∫ ω, ‖latticeError f δ H ω‖ ^ 2 * f ω ≤ ∫ ω, ‖H ω - G ω‖ ^ 2 * f ω := by
  have hnonneg (Q : EuclideanSpace ℝ (Fin d) → ℂ) : 0 ≤ᵐ[volume] fun ω ↦ ‖Q ω‖ ^ 2 * f ω :=
    Eventually.of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (hf ω)
  have hEm : AEStronglyMeasurable fun ω ↦ ‖latticeError f δ H ω‖ ^ 2 * f ω := by
    refine (((hHm.sub (aestronglyMeasurable_sub_latticeError (δ := δ) hfm hHm)).norm.pow 2).mul
      hfm).congr (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hmin {G : EuclideanSpace ℝ (Fin d) → ℂ} :=
    lintegral_ofReal_latticeError_le hf hfm hδ hHm hH (G := G)
  refine ⟨sub_latticeError_add_smul_latticePoint f δ H,
    ⟨hEm, (hasFiniteIntegral_iff_ofReal (hnonneg _)).2 ?_⟩, fun G hG hGm hGi ↦ ?_⟩
  · refine (hmin (G := 0) (fun _ _ ↦ rfl) aestronglyMeasurable_const).trans_lt ?_
    simpa only [Pi.zero_apply, sub_zero] using hH.lintegral_lt_top
  · have hHG := hH.norm_sub_sq_mul hGi hHm hGm
    rw [integral_eq_lintegral_of_nonneg_ae (hnonneg _) hEm,
      integral_eq_lintegral_of_nonneg_ae (hnonneg fun ω ↦ H ω - G ω) hHG.aestronglyMeasurable]
    exact ENNReal.toReal_mono hHG.lintegral_lt_top.ne (hmin hG hGm)

end TauCeti

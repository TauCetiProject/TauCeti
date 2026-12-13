/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteLimit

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
problem is a weighted least-squares problem over the constants, solved by the weighted mean.

## Main definitions

* `TauCeti.latticePoint j`: the point `j ∈ ℤ^d` of `ℝ^d`.
* `TauCeti.latticeError f δ H`: the transfer function of the error of the lattice predictor.

## Main results

* `TauCeti.exists_lintegral_eq_setLIntegral_tsum_latticePoint`: folding onto a cell of the lattice
  `cℤ^d`, for `c ≠ 0`.
* `TauCeti.latticeError_eq_zero_of_periodic`: a periodic predictand, such as the value of the
  field at an observed site, is predicted without error.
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

/-! ### Lattice points -/

/-- The point `j` of the integer lattice `ℤ^d` in `ℝ^d`. -/
noncomputable def latticePoint (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (j i : ℝ)

/-- The coordinates of `latticePoint j` are those of `j`. -/
@[simp]
theorem latticePoint_apply (j : Fin d → ℤ) (i : Fin d) : latticePoint j i = j i :=
  (rfl)

/-- The origin of `ℤ^d` is the origin of `ℝ^d`. -/
@[simp]
theorem latticePoint_zero : latticePoint (0 : Fin d → ℤ) = 0 := by
  ext i
  simp

/-- `latticePoint` is additive. -/
@[simp]
theorem latticePoint_add (j k : Fin d → ℤ) :
    latticePoint (j + k) = latticePoint j + latticePoint k := by
  ext i
  simp

/-- `latticePoint` commutes with negation. -/
@[simp]
theorem latticePoint_neg (j : Fin d → ℤ) : latticePoint (-j) = -latticePoint j := by
  ext i
  simp

/-! ### Folding onto a cell of the lattice -/

section Folding

variable {c : ℝ}

/-- The basis `c • eᵢ` of `ℝ^d`, whose `ℤ`-span is the lattice `cℤ^d`. -/
private noncomputable def latticeBasis (hc : c ≠ 0) :
    Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.isUnitSMul fun _ ↦ hc.isUnit

/-- The lattice vector of `latticeBasis hc` with integer coordinates `j` is `c • latticePoint j`. -/
private theorem coe_latticeBasis_equivFun_symm (hc : c ≠ 0) (j : Fin d → ℤ) :
    ((((latticeBasis hc).restrictScalars ℤ).equivFun.symm j :
      Submodule.span ℤ (range (latticeBasis hc))) : EuclideanSpace ℝ (Fin d)) =
        c • latticePoint j := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul, Module.Basis.restrictScalars_apply, latticeBasis,
    Module.Basis.isUnitSMul_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

/-- **Folding onto a cell of the lattice `cℤ^d`.** For `c ≠ 0` there is a measurable cell `s` of
the lattice `cℤ^d` such that the integral over `ℝ^d` of every almost everywhere measurable
`φ ≥ 0` is the integral over `s` of the sum of `φ` over the translates `ω + c • j`, `j ∈ ℤ^d`. -/
theorem exists_lintegral_eq_setLIntegral_tsum_latticePoint (hc : c ≠ 0) :
    ∃ s : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet s ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, AEMeasurable φ →
        ∫⁻ ω, φ ω = ∫⁻ ω in s, ∑' j, φ (ω + c • latticePoint j) := by
  have : VAddInvariantMeasure (Submodule.span ℤ (range (latticeBasis (d := d) hc)))
      (EuclideanSpace ℝ (Fin d)) volume := inferInstanceAs
    (VAddInvariantMeasure (Submodule.span ℤ (range (latticeBasis hc))).toAddSubgroup _ volume)
  refine ⟨ZSpan.fundamentalDomain (latticeBasis hc),
    ZSpan.fundamentalDomain_measurableSet (latticeBasis hc), fun φ hφ ↦ ?_⟩
  rw [(ZSpan.isAddFundamentalDomain (latticeBasis hc) volume).lintegral_eq_tsum'',
    ← (((latticeBasis hc).restrictScalars ℤ).equivFun.symm.toEquiv.tsum_eq), lintegral_tsum]
  · refine tsum_congr fun j ↦ lintegral_congr fun ω ↦ ?_
    simp only [LinearEquiv.coe_toEquiv, Submodule.vadd_def, vadd_eq_add,
      coe_latticeBasis_equivFun_symm, add_comm]
  · intro j
    refine (hφ.comp_quasiMeasurePreserving ?_).restrict
    exact (measurePreserving_add_right volume _).quasiMeasurePreserving

end Folding

/-- An integrable function is summable over the translates `ω + c • j`, `j ∈ ℤ^d`, of almost every
point. -/
private theorem ae_summable_latticePoint {c : ℝ} (hc : c ≠ 0) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψi : Integrable ψ) :
    ∀ᵐ ω, Summable fun j ↦ ψ (ω + c • latticePoint j) := by
  obtain ⟨s, -, hfold⟩ := exists_lintegral_eq_setLIntegral_tsum_latticePoint (d := d) hc
  set Φ := fun ω ↦ ∑' j, ENNReal.ofReal ‖ψ (ω + c • latticePoint j)‖
  have hΦm : AEMeasurable Φ := AEMeasurable.tsum fun j ↦
    (hψi.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_right volume _)).norm.aemeasurable.ennreal_ofReal
  have hper (ω : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) : Φ (ω + c • latticePoint k) = Φ ω := by
    simp only [Φ, add_assoc, ← smul_add, ← latticePoint_add]
    exact (Equiv.addLeft k).tsum_eq fun j ↦ ENNReal.ofReal ‖ψ (ω + c • latticePoint j)‖
  -- `Φ` has finite integral over the cell, and the set where it is infinite is periodic.
  have hs : ∀ᵐ ω ∂volume.restrict s, Φ ω < ∞ := ae_lt_top' hΦm.restrict <| by
    rw [← hfold _ hψi.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal]
    exact hψi.norm.lintegral_lt_top.ne
  have hnull : volume {ω | Φ ω = ∞} = 0 := by
    have hm : NullMeasurableSet {ω | Φ ω = ∞} := hΦm.nullMeasurable (measurableSet_singleton ∞)
    rw [← lintegral_indicator_one₀ hm,
      hfold ({ω | Φ ω = ∞}.indicator 1) (aemeasurable_one.indicator₀ hm)]
    refine (lintegral_congr_ae (hs.mono fun ω hω ↦ ?_)).trans lintegral_zero
    refine tsum_eq_zero_iff.2 fun j ↦ indicator_of_notMem ?_ _
    simpa only [mem_ofPred_eq, hper] using hω.ne
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  refine Summable.of_norm ?_
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal (f := fun j ↦
    ENNReal.ofReal ‖ψ (ω + c • latticePoint j)‖) hω

/-- With summable real weights `w` and `∑ w ‖h‖²` summable, the family `w h` is summable. -/
private theorem summable_ofReal_mul {ι : Type*} {w : ι → ℝ} (hws : Summable w) {h : ι → ℂ}
    (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) : Summable fun j ↦ (w j : ℂ) * h j := by
  refine Summable.of_norm_bounded (hwh.abs.add hws.abs) fun j ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  have h1 : ‖h j‖ ≤ ‖h j‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖h j‖ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (w j))]

/-- Weighted least squares over the constants, for summable weights: see
`tsum_ofReal_norm_sub_mean_le`. -/
private theorem tsum_ofReal_norm_sub_mean_le_of_summable {ι : Type*} {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hws : Summable w) {h : ι → ℂ} (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) (g : ℂ) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, (w j : ℂ) * h j) / ∑' j, (w j : ℂ)‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  set m := (∑' j, (w j : ℂ) * h j) / ∑' j, (w j : ℂ)
  have hsum (z : ℂ) : Summable fun j ↦ ‖h j - z‖ ^ 2 * w j := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) (fun j ↦ ?_)
      ((hwh.mul_left 2).add (hws.mul_left (2 * ‖z‖ ^ 2)))
    have h1 : ‖h j - z‖ ^ 2 ≤ 2 * ‖h j‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      nlinarith [norm_sub_le (h j) z, norm_nonneg (h j - z), sq_nonneg (‖h j‖ - ‖z‖)]
    nlinarith [mul_le_mul_of_nonneg_right h1 (hw j)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) (hsum m),
    ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (sq_nonneg _) (hw j)) (hsum g)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hW : ∑' j, w j = 0
  · have hw0 (j : ι) : w j = 0 := le_antisymm
      (hW ▸ hws.le_tsum j fun k _ ↦ hw k) (hw j)
    simp [hw0]
  -- The cross terms sum to `0`, since `∑ w (h - m) = 0`.
  have hwh₁ := summable_ofReal_mul hws hwh
  have hw₁ : Summable fun j ↦ (w j : ℂ) := Complex.ofRealCLM.summable hws
  have hwh' : Summable fun j ↦ (w j : ℂ) * (h j - m) := by
    simpa only [mul_sub] using hwh₁.sub (hw₁.mul_right m)
  have hcross : ∑' j, (w j : ℂ) * (h j - m) = 0 := by
    have hc : ∑' j, (w j : ℂ) ≠ 0 := by
      rwa [← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
    simp_rw [mul_sub]
    rw [hwh₁.tsum_sub (hw₁.mul_right m), tsum_mul_right, mul_div_cancel₀ _ hc, sub_self]
  have hid (j : ι) : ‖h j - g‖ ^ 2 * w j = ‖h j - m‖ ^ 2 * w j + ‖m - g‖ ^ 2 * w j +
      2 * ((w j : ℂ) * (h j - m) * (starRingEnd ℂ) (m - g)).re := by
    rw [show h j - g = (h j - m) + (m - g) by ring, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_add, mul_assoc (w j : ℂ), Complex.re_ofReal_mul]
    ring
  have ha : Summable fun j ↦ (w j : ℂ) * (h j - m) * (starRingEnd ℂ) (m - g) := hwh'.mul_right _
  have hre : Summable fun j ↦ 2 * ((w j : ℂ) * (h j - m) * (starRingEnd ℂ) (m - g)).re := by
    simpa using (Complex.reCLM.summable ha).mul_left 2
  rw [tsum_congr hid, ((hsum m).add (hws.mul_left _)).tsum_add hre, (hsum m).tsum_add
    (hws.mul_left _), tsum_mul_left (a := (2 : ℝ)), ← Complex.re_tsum ha, tsum_mul_right, hcross,
    zero_mul, Complex.zero_re, mul_zero, add_zero]
  exact le_add_of_nonneg_right (tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (hw j))

/-- **Weighted least squares over the constants.** For weights `w ≥ 0` and values `h` with
`∑ w ‖h‖² < ∞`, the weighted mean `∑ w h / ∑ w` minimizes `∑ⱼ ‖hⱼ - g‖² wⱼ` over `g ∈ ℂ`. If the
weights are not summable, the mean takes the junk value `0`, and every `g ≠ 0` gives an infinite
sum. -/
private theorem tsum_ofReal_norm_sub_mean_le {ι : Type*} {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    {h : ι → ℂ} (hwh : Summable fun j ↦ ‖h j‖ ^ 2 * w j) (g : ℂ) :
    ∑' j, ENNReal.ofReal (‖h j - (∑' j, (w j : ℂ) * h j) / ∑' j, (w j : ℂ)‖ ^ 2 * w j) ≤
      ∑' j, ENNReal.ofReal (‖h j - g‖ ^ 2 * w j) := by
  by_cases hws : Summable w
  · exact tsum_ofReal_norm_sub_mean_le_of_summable hw hws hwh g
  rw [tsum_eq_zero_of_not_summable (Complex.summable_ofReal.not.2 hws), div_zero]
  rcases eq_or_ne g 0 with rfl | hg
  · exact le_rfl
  refine le_top.trans_eq (Eq.symm ?_)
  by_contra hfin
  have hs := ENNReal.summable_toReal hfin
  simp only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (hw _))] at hs
  have hg2 : 0 < ‖g‖ ^ 2 := by positivity
  refine hws (Summable.of_nonneg_of_le hw (fun j ↦ ?_)
    (((hs.mul_left 2).add (hwh.mul_left 2)).div_const (‖g‖ ^ 2)))
  rw [le_div_iff₀ hg2]
  have h1 := norm_sub_le (h j) (h j - g)
  rw [sub_sub_cancel] at h1
  have h2 : ‖g‖ ^ 2 ≤ 2 * ‖h j - g‖ ^ 2 + 2 * ‖h j‖ ^ 2 := by
    nlinarith [norm_nonneg g, norm_nonneg (h j), norm_nonneg (h j - g),
      sq_nonneg (‖h j‖ - ‖h j - g‖)]
  nlinarith [mul_le_mul_of_nonneg_right h2 (hw j)]

/-! ### The lattice prediction error -/

section Error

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

/-- If `‖H‖² f` and `‖G‖² f` are integrable, then so is `‖H - G‖² f`. -/
private theorem integrable_norm_sub_sq_mul {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hHm : AEStronglyMeasurable H)
    (hGm : AEStronglyMeasurable G) (hH : Integrable fun ω ↦ ‖H ω‖ ^ 2 * f ω)
    (hG : Integrable fun ω ↦ ‖G ω‖ ^ 2 * f ω) : Integrable fun ω ↦ ‖H ω - G ω‖ ^ 2 * f ω := by
  -- `f` need not be measurable: it is recovered from `‖H‖² f` and `‖G‖² f` where it matters.
  have hm : AEStronglyMeasurable fun ω ↦ ‖H ω - G ω‖ ^ 2 * f ω := by
    refine ((((hHm.sub hGm).norm.pow 2).div₀ ((hHm.norm.pow 2).add (hGm.norm.pow 2))).mul
      (hH.1.add hG.1)).congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, ← add_mul]
    by_cases h0 : ‖H ω‖ ^ 2 + ‖G ω‖ ^ 2 = 0
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
      simp only [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1 h2
      simp [h1, h2]
    · field_simp
  refine ((hH.norm.add hG.norm).const_mul 2).mono' hm (Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖H ω - G ω‖ ^ 2 ≤ 2 * ‖H ω‖ ^ 2 + 2 * ‖G ω‖ ^ 2 := by
    nlinarith [norm_sub_le (H ω) (G ω), norm_nonneg (H ω - G ω), sq_nonneg (‖H ω‖ - ‖G ω‖)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
  nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (f ω))]

/-- The lattice predictor `H - latticeError f δ H` is almost everywhere strongly measurable. Where
the alias sum of `f` is infinite, the predictor takes the junk value `0`. -/
private theorem aestronglyMeasurable_sub_latticeError (hf : ∀ ω, 0 ≤ f ω)
    (hfm : AEStronglyMeasurable f) (hδ : δ ≠ 0) (hHm : AEStronglyMeasurable H)
    (hH : Integrable fun ω ↦ ‖H ω‖ ^ 2 * f ω) : AEStronglyMeasurable (H - latticeError f δ H) := by
  have hc : 2 * Real.pi / δ ≠ 0 := div_ne_zero (by positivity) hδ
  have hshift {β : Type} [TopologicalSpace β] {φ : EuclideanSpace ℝ (Fin d) → β}
      (hφ : AEStronglyMeasurable φ) (j : Fin d → ℤ) :
      AEStronglyMeasurable fun ω ↦ φ (ω + (2 * Real.pi / δ) • latticePoint j) :=
    hφ.comp_measurePreserving (measurePreserving_add_right volume _)
  set W := fun ω ↦ ∑' j, ENNReal.ofReal (f (ω + (2 * Real.pi / δ) • latticePoint j))
  have hWm : AEMeasurable W := AEMeasurable.tsum fun j ↦ (hshift hfm j).aemeasurable.ennreal_ofReal
  have hS : NullMeasurableSet {ω | W ω < ∞} := hWm.nullMeasurable measurableSet_Iio
  have hden (ω : EuclideanSpace ℝ (Fin d)) :
      ∑' j, (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) = ((W ω).toReal : ℂ) := by
    rw [← Complex.ofReal_tsum, ENNReal.tsum_toReal_eq fun j ↦ ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal (hf _)]
  -- Cut the numerator down to the set where the alias sum of `f` is finite.
  have hnum : AEStronglyMeasurable fun ω ↦ ∑' j, {ω | W ω < ∞}.indicator
      (fun ω ↦ (f (ω + (2 * Real.pi / δ) • latticePoint j) : ℂ) *
        H (ω + (2 * Real.pi / δ) • latticePoint j)) ω := by
    refine aestronglyMeasurable_tsum (fun j ↦ (((hshift
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hfm) j).mul (hshift hHm j)).indicator₀
        hS)) ?_
    filter_upwards [ae_summable_latticePoint hc hH]
      with ω hω
    by_cases hW : W ω < ∞
    · simp only [indicator_of_mem (show ω ∈ {ω | W ω < ∞} from hW)]
      refine summable_ofReal_mul ?_ hω
      simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal hW.ne
    · simp only [indicator_of_notMem (show ω ∉ {ω | W ω < ∞} from hW)]
      exact summable_zero
  refine (hnum.div₀ (Complex.continuous_ofReal.comp_aestronglyMeasurable
    hWm.ennreal_toReal.aestronglyMeasurable)).congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, sub_latticeError_apply, hden]
  by_cases hW : W ω < ∞
  · simp [indicator_apply, hW]
  · simp [not_lt_top_iff.1 hW]

/-- The lattice predictor does at least as well as every measurable periodic `G`, in the
`ℝ≥0∞`-valued integral. -/
private theorem lintegral_ofReal_latticeError_le (hf : ∀ ω, 0 ≤ f ω)
    (hfm : AEStronglyMeasurable f) (hδ : δ ≠ 0) (hHm : AEStronglyMeasurable H)
    (hH : Integrable fun ω ↦ ‖H ω‖ ^ 2 * f ω) {G : EuclideanSpace ℝ (Fin d) → ℂ}
    (hG : ∀ ω k, G (ω + (2 * Real.pi / δ) • latticePoint k) = G ω)
    (hGm : AEStronglyMeasurable G) : ∫⁻ ω, ENNReal.ofReal (‖latticeError f δ H ω‖ ^ 2 * f ω) ≤
      ∫⁻ ω, ENNReal.ofReal (‖H ω - G ω‖ ^ 2 * f ω) := by
  have hc : 2 * Real.pi / δ ≠ 0 := div_ne_zero (by positivity) hδ
  obtain ⟨s, -, hfold⟩ := exists_lintegral_eq_setLIntegral_tsum_latticePoint (d := d) hc
  have hsH := ae_summable_latticePoint hc hH
  have hPm := aestronglyMeasurable_sub_latticeError hf hfm hδ hHm hH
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
  simpa only [P, Pi.sub_apply, sub_latticeError_apply] using
    tsum_ofReal_norm_sub_mean_le (fun j ↦ hf _) hω (G ω)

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
    refine (((hHm.sub (aestronglyMeasurable_sub_latticeError hf hfm hδ hHm hH)).norm.pow 2).mul
      hfm).congr (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hmin {G : EuclideanSpace ℝ (Fin d) → ℂ} :=
    lintegral_ofReal_latticeError_le hf hfm hδ hHm hH (G := G)
  refine ⟨sub_latticeError_add_smul_latticePoint f δ H,
    ⟨hEm, (hasFiniteIntegral_iff_ofReal (hnonneg _)).2 ?_⟩, fun G hG hGm hGi ↦ ?_⟩
  · refine (hmin (G := 0) (fun _ _ ↦ rfl) aestronglyMeasurable_const).trans_lt ?_
    simpa only [Pi.zero_apply, sub_zero] using hH.lintegral_lt_top
  · have hHG := integrable_norm_sub_sq_mul hHm hGm hH hGi
    rw [integral_eq_lintegral_of_nonneg_ae (hnonneg _) hEm,
      integral_eq_lintegral_of_nonneg_ae (hnonneg fun ω ↦ H ω - G ω) hHG.aestronglyMeasurable]
    exact ENNReal.toReal_mono hHG.lintegral_lt_top.ne (hmin hG hGm)

end Error

end TauCeti

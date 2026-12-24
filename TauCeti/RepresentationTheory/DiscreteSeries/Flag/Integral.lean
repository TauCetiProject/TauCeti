/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Chart
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Density
public import TauCeti.RepresentationTheory.DiscreteSeries.Flag.Jacobian
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.GroupOf
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Integrals of densities on flags

Let `o : n → ℤ` be an injective order, `B` the group of invertible matrices upper triangular for
`o`, and `F` a density on the flags of `o` (`TauCeti.DiscreteSeries.IsFlagDensity o F`):
`F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `b ∈ B`. For a sign vector `ε`, integrate over the
indefinite unitary group `U(ε) = U(diag ε)` against the Cayley measure
`unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ` built from an additive Haar measure `μ` on the
skew-Hermitian matrices. Integrals of densities can be moved between these groups: for invertible
`x`, the unitary factor `x g = k b` matches the `g ∈ U(ε')` with `x g ∈ U(ε) B` to the
`k ∈ U(ε)` with `x⁻¹ k ∈ U(ε') B`, and its Jacobian `|∏ i, b i i ^ (2ρ) i| ^ 2` is absorbed by `F`.
Since `U(n) B` is all of `GL n ℂ` (Gram–Schmidt), every integral over `U(ε)` becomes an integral
over a subset of the compact unitary group `U(n) = U(diag 1)`.

All Cayley measures are built from the same `μ`, so no normalisation is fixed. The last two results
are for the normalized Haar measure of `U(n)`, of which the Cayley measure is a multiple.

## Main results

* `TauCeti.DiscreteSeries.IsFlagDensity.setLIntegral_ofReal_mul_left_eq`: for a real density,
  `∫_{x g ∈ U(ε) B} F⁺(x g) dg = ∫_{x⁻¹ k ∈ U(ε') B} F⁺(k) dk` over `U(ε')` and `U(ε)`.
* `TauCeti.DiscreteSeries.IsFlagDensity.integrable_mul_left`: for a density continuous on
  `GL n ℂ`, `g ↦ F (x g)` is integrable on `U(ε)`.
* `TauCeti.DiscreteSeries.IsFlagDensity.integral_mul_left_eq_setIntegral`: for a density with
  values in a real normed space, continuous on `GL n ℂ`,
  `∫_{U(ε)} F(x g) dg = ∫_{k ∈ U(n), x⁻¹ k ∈ U(ε) B} F(k) dk`.
* `TauCeti.DiscreteSeries.IsFlagDensity.integral_unitaryGroup_one_mul_left_eq_self`:
  `∫_{U(n)} F(x k) dk = ∫_{U(n)} F(k) dk`.
* `TauCeti.DiscreteSeries.IsFlagDensity.integral_haarProb_mul_left_eq_self`: the same for the
  normalized Haar measure of `Matrix.unitaryGroup n ℂ`.
* `TauCeti.DiscreteSeries.IsFlagDensity.integral_eq_smul_integral_haarProb_sub`: up to the total
  mass of the Cayley measure of `U(n)`, `∫_{U(ε)} F(g) dg` is the integral of `F` over `U(n)` minus
  its integral over the `u ∈ U(n)` outside `U(ε) B`.

## Implementation notes

The equality for nonnegative parts is proved as two inequalities: the change-of-variables
inequality on a Cayley chart of `U(ε')` gives one, and the same argument for `F (x ·)`, `x⁻¹` and
the two sign vectors exchanged gives the other. Real densities follow from their positive and
negative parts, and densities with values in a normed space by testing against continuous linear
functionals (when the space is not complete, both Bochner integrals are `0`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`:
`New.integral_mul_left_eq_setIntegral_openOrbit`, `New.integral_haar_eq_setIntegral_openOrbit` and
`New.integral_unitary_mul_left_of_density`. Here the statements are for any sign vectors and any
additive Haar measure on the Lie algebra, and the proof uses the Cayley-chart change of variables
and the flag Jacobian of this repository.

The formula with the complement of the open orbit is adapted from
`New.orbital_eq_char_sub_offOrbitIntegral` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which treats the density of the discrete series.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ComplexOrder

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {o : n → ℤ}

section ChangeOfVariables

variable {ε ε' : n → ℤˣ}

/-- For a factorisation `y = Φ y * B y` on `U(ε) B` and a point `x c S` of `U(ε) B`, with `c` the
Cayley chart of `U(ε')`, `x⁻¹ Φ (x c S) = c S (B (x c S))⁻¹`. -/
private theorem inv_mul_unitaryFactor_cayleyChart {Φ B : Matrix n n ℂ → GL n ℂ}
    (hfac : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y) (x : GL n ℂ)
    {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hS : S ∈ unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε'))
    (hx : (x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S ∈
      openFlagOrbit ε o) :
    x⁻¹ * Φ ((x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) =
      ((unitaryGroupOf.cayleyChartUnitary (Fock.signMatrix ε') S : unitaryGroupOf _) : GL n ℂ) *
        (B ((x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S))⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact Units.ext (by rw [hfac _ hx, Units.val_mul,
    unitaryGroupOf.coe_cayleyChartUnitary Fock.conjTranspose_signMatrix hS])

/-- For a factorisation `y = Φ y * B y` on `U(ε) B` with `B y` upper triangular for `o` with
positive diagonal, the map `S ↦ Φ (x c S)` is injective on the `S` of the source of the Cayley
chart `c` of `U(ε')` with `x c S ∈ U(ε) B`. -/
private theorem injOn_unitaryFactor_cayleyChart (ho : o.Injective) {Φ B : Matrix n n ℂ → GL n ℂ}
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (hpos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (hfac : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y) (x : GL n ℂ) :
    (unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε') ∩
      (fun S ↦ (x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) ⁻¹'
        openFlagOrbit ε o).InjOn
      fun S ↦ Φ ((x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) := by
  intro S hS S' hS' h
  set J' := Fock.signMatrix ε'
  set c := unitaryGroupOf.cayleyChart J'
  have hmem (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
      ((unitaryGroupOf.cayleyChartUnitary J' S : unitaryGroupOf J') : GL n ℂ) ∈
        unitaryGroupOf (diagonal fun i ↦ ((ε' i : ℤ) : ℂ)) := by
    have h : _ ∈ Fock.unitaryGroup ε' := (unitaryGroupOf.cayleyChartUnitary J' S).property
    rwa [Fock.unitaryGroup, Fock.signMatrix_eq_diagonal] at h
  have hinv (S) (hS : (x : Matrix n n ℂ) * c S ∈ openFlagOrbit ε o) (i : n) :
      0 < (↑(B ((x : Matrix n n ℂ) * c S))⁻¹ : Matrix n n ℂ) i i := by
    rw [val_inv_apply_self_of_mem_blockTriangularGroup ho (hB _ hS)]
    exact RCLike.inv_pos_of_pos (hpos _ hS i)
  refine unitaryGroupOf.injOn_cayleyChartUnitary Fock.conjTranspose_signMatrix
    Fock.isUnit_signMatrix hS.1 hS'.1 (Subtype.ext ?_)
  refine unitaryFactor_eq_of_mul_eq_mul_of_posDiag
    (fun i ↦ left_ne_zero_of_mul_eq_one (Fock.sign_mul_sign i)) ho (hmem S) (hmem S')
    (inv_mem (hB _ hS.2)) (inv_mem (hB _ hS'.2)) (hinv S hS.2) (hinv S' hS'.2) ?_
  rw [← inv_mul_unitaryFactor_cayleyChart hfac x hS.1 hS.2,
    ← inv_mul_unitaryFactor_cayleyChart hfac x hS'.1 hS'.2]
  exact congrArg (x⁻¹ * ·) h

open Classical Matrix.Norms.Frobenius in
/-- The logarithmic derivative `T ↦ (c S)ᴴ J' dc_S T` of the Cayley chart `c` of `U(J')`, for
`J' = diag ε'`, as an endomorphism of the skew-Hermitian matrices on the source of the chart, and
`0` off it. -/
private noncomputable def cayleyLogDeriv (ε' : n → ℤˣ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ) :=
  if hS : S ∈ unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε') then
    LinearMap.codRestrict (skewAdjoint.submodule ℝ (Matrix n n ℂ))
      (LinearMap.mulLeft ℝ
          (star (unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) * Fock.signMatrix ε') ∘ₗ
        (fderiv ℝ (unitaryGroupOf.cayleyChart (Fock.signMatrix ε')) S :
          skewAdjoint.submodule ℝ (Matrix n n ℂ) →ₗ[ℝ] Matrix n n ℂ))
      fun T ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe]
          using unitaryGroupOf.star_cayleyChart_mul_mul_fderiv_cayleyChart_mem
            Fock.conjTranspose_signMatrix Fock.isUnit_signMatrix
            (unitaryGroupOf.mem_cayleyChartSource.1 hS) T
  else 0

open scoped Matrix.Norms.Frobenius in
/-- On the source of the Cayley chart, `cayleyLogDeriv ε' S T = (c S)ᴴ J' dc_S T`. -/
private theorem cayleyLogDeriv_apply {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hS : S ∈ unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε'))
    (v : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyLogDeriv ε' S v =
      ⟨star (unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) * Fock.signMatrix ε' *
          fderiv ℝ (unitaryGroupOf.cayleyChart (Fock.signMatrix ε')) S v,
        unitaryGroupOf.star_cayleyChart_mul_mul_fderiv_cayleyChart_mem
          Fock.conjTranspose_signMatrix Fock.isUnit_signMatrix
          (unitaryGroupOf.mem_cayleyChartSource.1 hS) v⟩ := by
  simp only [cayleyLogDeriv, hS, ↓reduceDIte]
  exact Subtype.ext (by rw [LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe])

/-- On the source of the Cayley chart,
`|det (cayleyLogDeriv ε' S)| = |det (1 - J'⁻¹ S / 2)|^(-2 n)`, the Cayley density at `S`. -/
private theorem abs_det_cayleyLogDeriv {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hS : S ∈ unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε')) :
    |LinearMap.det (cayleyLogDeriv ε' S)| =
      (Complex.normSq (1 - (2 : ℂ)⁻¹ • ((Fock.signMatrix ε')⁻¹ * (S : Matrix n n ℂ))).det ^
        Fintype.card n)⁻¹ := by
  simp only [cayleyLogDeriv, hS, ↓reduceDIte]
  rw [unitaryGroupOf.det_codRestrict_mulLeft_comp_fderiv_cayleyChart
      Fock.conjTranspose_signMatrix Fock.isUnit_signMatrix
      (unitaryGroupOf.mem_cayleyChartSource.1 hS),
    abs_of_pos (inv_pos.2 (unitaryGroupOf.normSq_det_pow_pos_of_mem_cayleyChartSource hS))]

/-- **The Jacobian identity.** For a real density `F` and the factorisation `p = Φ p * B p` of
`p = x c S ∈ U(ε) B`, with `c` the Cayley chart of `U(ε')`, the Cayley density at `S` times
`F p` is the absolute determinant of `flagTangentMap ε ε' o (B p) ∘ cayleyLogDeriv ε' S` times
`F (Φ p)`. -/
private theorem cayleyDensity_mul_ofReal_eq {F : Matrix n n ℂ → ℝ} (hF : IsFlagDensity o F)
    {Φ B : Matrix n n ℂ → GL n ℂ}
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (hpos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (hfac : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y) (x : GL n ℂ)
    {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hS : S ∈ unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε'))
    (hx : (x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S ∈
      openFlagOrbit ε o) :
    unitaryGroupOf.cayleyDensity (Fock.signMatrix ε') S * ENNReal.ofReal
        (F ((x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S)) =
      ENNReal.ofReal |LinearMap.det (flagTangentMap ε ε' o
          (B ((x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S)) ∘ₗ
            cayleyLogDeriv ε' S)| *
        ENNReal.ofReal (F (Φ ((x : Matrix n n ℂ) *
          unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) : Matrix n n ℂ)) := by
  set p := (x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S
  have h := abs_det_comp_flagTangentMap_comp hF.order_injective ε ε' (hB p hx) (hpos p hx)
    (LinearEquiv.refl ℝ _) (cayleyLogDeriv ε' S)
  simp only [LinearEquiv.refl_toLinearMap, LinearMap.id_comp] at h
  have hFp : F p = ‖diagChar (twoRhoOn o fun _ _ ↦ True) (B p : Matrix n n ℂ)‖ ^ 2 *
      F (Φ p : Matrix n n ℂ) := by
    conv_lhs => rw [← hfac p hx]
    exact hF.apply_mul _ (hB p hx)
  rw [h, abs_det_cayleyLogDeriv hS, hFp, unitaryGroupOf.cayleyDensity_def,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  ring

section Measure

variable [MeasurableSpace (Fock.unitaryGroup ε)] [BorelSpace (Fock.unitaryGroup ε)]
  (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]

open scoped Matrix.Norms.Frobenius in
/-- The inequality of `IsFlagDensity.setLIntegral_ofReal_mul_left_eq` in Cayley coordinates `S`
on `U(ε')`, for a factorisation `y = Φ y * B y` on `U(ε) B`. The map `S ↦ Φ (x c S)` is
injective, and `flagTangentMap` relates its logarithmic derivative to that of the chart, so the
change-of-variables inequality `unitaryGroupOf.lintegral_abs_det_mul_le_lintegral_cayleyMeasure`
applies, with a Jacobian that `F` absorbs. -/
private theorem setLIntegral_cayleyChart_le {F : Matrix n n ℂ → ℝ} (hF : IsFlagDensity o F)
    {Φ : Matrix n n ℂ → Fock.unitaryGroup ε} {B : Matrix n n ℂ → GL n ℂ}
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (hpos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (hfac : ∀ y ∈ openFlagOrbit ε o, (((Φ y : GL n ℂ) * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : GL n ℂ) :
    ∫⁻ S in unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε') ∩
        (fun S ↦ (x : Matrix n n ℂ) * unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S) ⁻¹'
          openFlagOrbit ε o,
        unitaryGroupOf.cayleyDensity (Fock.signMatrix ε') S *
          ENNReal.ofReal (F ((x : Matrix n n ℂ) *
            unitaryGroupOf.cayleyChart (Fock.signMatrix ε') S)) ∂μ ≤
      ∫⁻ k in {k : Fock.unitaryGroup ε | ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o},
        ENNReal.ofReal (F ((k : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ := by
  have ho := hF.order_injective
  have hΦ : ∀ y ∈ openFlagOrbit ε o, (Φ y : GL n ℂ) ∈ Fock.unitaryGroup ε :=
    fun y _ ↦ (Φ y).property
  set c := unitaryGroupOf.cayleyChart (Fock.signMatrix ε')
  set P := unitaryGroupOf.cayleyChartSource (Fock.signMatrix ε') ∩
    (fun S ↦ (x : Matrix n n ℂ) * c S) ⁻¹' openFlagOrbit ε o
  have hP : MeasurableSet P :=
    ((continuousOn_const.mul unitaryGroupOf.continuousOn_cayleyChart).isOpen_inter_preimage
      unitaryGroupOf.isOpen_cayleyChartSource (isOpen_openFlagOrbit ε o)).measurableSet
  have hK : MeasurableSet {k : Fock.unitaryGroup ε |
      ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o} :=
    ((isOpen_openFlagOrbit ε' o).preimage
      (Units.continuous_val.comp (continuous_const.mul continuous_subtypeVal))).measurableSet
  rw [← lintegral_indicator hK]
  set Ψ : skewAdjoint.submodule ℝ (Matrix n n ℂ) → Fock.unitaryGroup ε :=
    fun S ↦ Φ ((x : Matrix n n ℂ) * c S)
  have hd (S) (hS : S ∈ P) : HasFDerivAt (fun q ↦ ((Ψ q : GL n ℂ) : Matrix n n ℂ))
      (fderiv ℝ (fun q ↦ ((Ψ q : GL n ℂ) : Matrix n n ℂ)) S) S :=
    (HasFDerivAt.comp (f := fun q ↦ (x : Matrix n n ℂ) * c q) S
      (hasFDerivAt_unitaryFactor ho hΦ hB hpos hfac hS.2)
      ((unitaryGroupOf.hasFDerivAt_cayleyChart
        (unitaryGroupOf.mem_cayleyChartSource.1 hS.1)).const_mul _)).differentiableAt.hasFDerivAt
  have hL (S) (hS : S ∈ P) (v) : ((flagTangentMap ε ε' o (B ((x : Matrix n n ℂ) * c S)) ∘ₗ
      cayleyLogDeriv ε' S) v : Matrix n n ℂ) = star ((Ψ S : GL n ℂ) : Matrix n n ℂ) *
        Fock.signMatrix ε * fderiv ℝ (fun q ↦ ((Ψ q : GL n ℂ) : Matrix n n ℂ)) S v := by
    have hS₁ := unitaryGroupOf.mem_cayleyChartSource.1 hS.1
    rw [LinearMap.comp_apply, cayleyLogDeriv_apply hS.1]
    exact coe_flagTangentMap_eq_star_mul_mul_fderiv_unitaryFactor_comp ho hΦ hB hpos hfac _
      (unitaryGroupOf.star_cayleyChart_mul_mul_cayleyChart Fock.conjTranspose_signMatrix hS₁)
      (unitaryGroupOf.hasFDerivAt_cayleyChart hS₁).differentiableAt.hasFDerivAt hS.2 _
  have hmem (S) (hS : S ∈ P) : Ψ S ∈ {k : Fock.unitaryGroup ε |
      ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o} := by
    rw [mem_ofPred_eq, inv_mul_unitaryFactor_cayleyChart (Φ := fun y ↦ (Φ y : GL n ℂ)) hfac x
      hS.1 hS.2]
    exact coe_mul_mem_openFlagOrbit
      (unitaryGroupOf.cayleyChartUnitary (Fock.signMatrix ε') S).property (inv_mem (hB _ hS.2))
  calc _ = ∫⁻ S in P, ENNReal.ofReal |LinearMap.det
          (flagTangentMap ε ε' o (B ((x : Matrix n n ℂ) * c S)) ∘ₗ cayleyLogDeriv ε' S)| *
          {k : Fock.unitaryGroup ε |
            ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o}.indicator
            (fun k ↦ ENNReal.ofReal (F ((k : GL n ℂ) : Matrix n n ℂ))) (Ψ S) ∂μ :=
        setLIntegral_congr_fun hP fun S hS ↦ by
          rw [indicator_of_mem (hmem S hS)]
          exact cayleyDensity_mul_ofReal_eq hF hB hpos hfac x hS.1 hS.2
    _ ≤ _ := unitaryGroupOf.lintegral_abs_det_mul_le_lintegral_cayleyMeasure μ
        Fock.conjTranspose_signMatrix Fock.isUnit_signMatrix hP
        (fun S hS S' hS' h ↦ injOn_unitaryFactor_cayleyChart ho hB hpos hfac x hS hS'
          (congrArg Subtype.val h)) hd hL _

variable [MeasurableSpace (Fock.unitaryGroup ε')] [BorelSpace (Fock.unitaryGroup ε')]

/-- One inequality of `IsFlagDensity.setLIntegral_ofReal_mul_left_eq`. -/
private theorem setLIntegral_ofReal_mul_left_le {F : Matrix n n ℂ → ℝ} (hF : IsFlagDensity o F)
    (x : GL n ℂ) :
    ∫⁻ g in {g : Fock.unitaryGroup ε' | ((x * g : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o},
        ENNReal.ofReal (F ((x * g : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε') μ ≤
      ∫⁻ k in {k : Fock.unitaryGroup ε | ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o},
        ENNReal.ofReal (F ((k : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ := by
  -- Choose the factorisation `y = Φ y * B y` of the points of `U(ε) B`.
  have h (y : Matrix n n ℂ) : ∃ (g : Fock.unitaryGroup ε) (b : GL n ℂ),
      y ∈ openFlagOrbit ε o → b ∈ blockTriangularGroup ℂ o ∧ (∀ i, 0 < (b : Matrix n n ℂ) i i) ∧
        (((g : GL n ℂ) * b : GL n ℂ) : Matrix n n ℂ) = y := by
    by_cases hy : y ∈ openFlagOrbit ε o
    · obtain ⟨g, hg, b, hb, hpos, rfl⟩ := exists_eq_mul_of_mem_openFlagOrbit hF.order_injective hy
      exact ⟨⟨g, hg⟩, b, fun _ ↦ ⟨hb, hpos, rfl⟩⟩
    · exact ⟨1, 1, fun h ↦ (hy h).elim⟩
  choose Φ B hΦB using h
  refine le_of_eq_of_le ?_ (setLIntegral_cayleyChart_le μ hF (fun y hy ↦ (hΦB y hy).1)
    (fun y hy ↦ (hΦB y hy).2.1) (fun y hy ↦ (hΦB y hy).2.2) x)
  exact unitaryGroupOf.setLIntegral_cayleyMeasure μ Fock.conjTranspose_signMatrix
    ((isOpen_openFlagOrbit ε o).preimage (continuous_const_mul (x : Matrix n n ℂ)))
    fun y ↦ ENNReal.ofReal (F ((x : Matrix n n ℂ) * y))

/-- **Change of variables between two unitary groups along the flags.** Let `F` be a real
density on the flags of `o` and `x` an invertible matrix. The `g ∈ U(diag ε')` with
`x g ∈ U(diag ε) B` and the `k ∈ U(diag ε)` with `x⁻¹ k ∈ U(diag ε') B` correspond through the
unitary factor `x g = k b`, and, for the Cayley measures built from one additive Haar measure `μ`,
`∫_{x g ∈ U(ε) B} F⁺(x g) dg = ∫_{x⁻¹ k ∈ U(ε') B} F⁺(k) dk`, where `F⁺ = max F 0`. -/
theorem IsFlagDensity.setLIntegral_ofReal_mul_left_eq {F : Matrix n n ℂ → ℝ}
    (hF : IsFlagDensity o F) (x : GL n ℂ) :
    ∫⁻ g in {g : Fock.unitaryGroup ε' | ((x * g : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o},
        ENNReal.ofReal (F ((x * g : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε') μ =
      ∫⁻ k in {k : Fock.unitaryGroup ε | ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε' o},
        ENNReal.ofReal (F ((k : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ := by
  refine le_antisymm (setLIntegral_ofReal_mul_left_le μ hF x) ?_
  -- The same inequality for `F (x ·)`, `x⁻¹` and `ε`, `ε'` exchanged; its sets and integrands
  -- become those of the goal by `x⁻¹⁻¹ = x`, `↑x * ↑g = ↑(x * g)` and `x * (x⁻¹ * k) = k`.
  simpa only [inv_inv, ← Units.val_mul, mul_inv_cancel_left] using
    setLIntegral_ofReal_mul_left_le (ε := ε') (ε' := ε) μ (hF.comp_mul_left x) x⁻¹


end Measure

end ChangeOfVariables

section CompactDual

variable {ε : n → ℤˣ}
  [MeasurableSpace (Fock.unitaryGroup ε)] [BorelSpace (Fock.unitaryGroup ε)]
  [MeasurableSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
  [BorelSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
  (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]

/-- **Integrals of densities on flags**, for nonnegative parts. For a real density `F` on the flags
of `o` and an invertible `x`, `∫_{U(ε)} F⁺(x g) dg = ∫_{x⁻¹ k ∈ U(ε) B} F⁺(k) dk`, the right side
over the compact unitary group `U(n)`, for the Cayley measures built from one additive Haar
measure. Every `x g` lies in `U(n) B`, by Gram–Schmidt. -/
theorem IsFlagDensity.lintegral_ofReal_mul_left_eq {F : Matrix n n ℂ → ℝ}
    (hF : IsFlagDensity o F) (x : GL n ℂ) :
    ∫⁻ g, ENNReal.ofReal (F ((x * g : GL n ℂ) : Matrix n n ℂ))
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      ∫⁻ k in {k : Fock.unitaryGroup (1 : n → ℤˣ) |
          ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o},
        ENNReal.ofReal (F ((k : GL n ℂ) : Matrix n n ℂ))
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ := by
  rw [← hF.setLIntegral_ofReal_mul_left_eq μ x]
  have h : {g : Fock.unitaryGroup ε | ((x * g : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit 1 o} =
      univ := eq_univ_of_forall fun g ↦ coe_mem_openFlagOrbit_one o _
  rw [h, Measure.restrict_univ]

/-- A continuous function on `GL n ℂ` is integrable on the compact unitary group `U(n)` for a
Cayley measure. -/
private theorem integrable_unitaryGroup_one {E : Type*} [NormedAddCommGroup E]
    {F : Matrix n n ℂ → E} (hFc : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable (fun k : Fock.unitaryGroup (1 : n → ℤˣ) ↦ F ((k : GL n ℂ) : Matrix n n ℂ))
      (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ) :=
  unitaryGroupOf.integrable_cayleyMeasure_of_continuous μ Fock.conjTranspose_signMatrix
    Fock.isUnit_signMatrix (hFc.comp continuous_subtypeVal)

/-- **Integrability of densities on flags.** For a density `F` on the flags of `o` that is
continuous on `GL n ℂ` and an invertible `x`, the function `g ↦ F (x g)` is integrable on
`U(diag ε)` for a Cayley measure. -/
theorem IsFlagDensity.integrable_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F) (hFc : Continuous fun y : GL n ℂ ↦ F y)
    (x : GL n ℂ) :
    Integrable (fun g : Fock.unitaryGroup ε ↦ F ((x * g : GL n ℂ) : Matrix n n ℂ))
      (unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ) := by
  refine ⟨(hFc.comp (continuous_const.mul continuous_subtypeVal)).aestronglyMeasurable, ?_⟩
  have hnorm : IsFlagDensity o fun y ↦ ‖F y‖ := isFlagDensity_def.2 ⟨hF.order_injective,
    fun y b hb ↦ by
      rw [hF.apply_mul y hb, norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]⟩
  have hfin := (integrable_unitaryGroup_one μ hFc).hasFiniteIntegral
  rw [hasFiniteIntegral_def] at hfin ⊢
  simp only [← ofReal_norm] at hfin ⊢
  rw [hnorm.lintegral_ofReal_mul_left_eq μ x]
  exact (setLIntegral_le_lintegral _ _).trans_lt hfin

/-- **Integrals of real densities on flags.** -/
private theorem IsFlagDensity.integral_mul_left_eq_setIntegral_real {F : Matrix n n ℂ → ℝ}
    (hF : IsFlagDensity o F) (hFc : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ g, F ((x * g : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      ∫ k in {k : Fock.unitaryGroup (1 : n → ℤˣ) |
          ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o},
        F ((k : GL n ℂ) : Matrix n n ℂ)
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ := by
  have hneg : IsFlagDensity o fun y ↦ -F y := isFlagDensity_def.2 ⟨hF.order_injective,
    fun y b hb ↦ by rw [hF.apply_mul y hb, smul_neg]⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hF.integrable_mul_left μ hFc x),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_unitaryGroup_one μ hFc).integrableOn,
    hF.lintegral_ofReal_mul_left_eq μ x, hneg.lintegral_ofReal_mul_left_eq μ x]

/-- **Integrals of densities on flags.** Let `F` be a density on the flags of the injective order
`o` with values in a real normed space, continuous on `GL n ℂ`, and `x` an invertible matrix. Then,
for the Cayley measures of `U(diag ε)` and of the compact group `U(n)` built from one additive Haar
measure on the skew-Hermitian matrices,
`∫_{U(ε)} F(x g) dg = ∫_{k ∈ U(n), x⁻¹ k ∈ U(ε) B} F(k) dk`, where `B` is the group of invertible
matrices upper triangular for `o`. -/
theorem IsFlagDensity.integral_mul_left_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (hFc : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ g, F ((x * g : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      ∫ k in {k : Fock.unitaryGroup (1 : n → ℤˣ) |
          ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o},
        F ((k : GL n ℂ) : Matrix n n ℂ)
          ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  rw [← ℓ.integral_comp_comm (hF.integrable_mul_left μ hFc x),
    ← ℓ.integral_comp_comm (integrable_unitaryGroup_one μ hFc).integrableOn]
  exact (hF.linearMap_comp ℓ.toLinearMap).integral_mul_left_eq_setIntegral_real μ
    (ℓ.continuous.comp hFc) x

/-- **Invariance of integrals of densities on flags over `U(n)`.** For a density `F` on the flags
of `o` with values in a real normed space, continuous on `GL n ℂ`, and an invertible `x`,
`∫_{U(n)} F(x k) dk = ∫_{U(n)} F(k) dk` for a Cayley measure of `U(n)`. -/
theorem IsFlagDensity.integral_unitaryGroup_one_mul_left_eq_self {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (hFc : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ k : Fock.unitaryGroup (1 : n → ℤˣ), F ((x * k : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ =
      ∫ k, F ((k : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ := by
  rw [hF.integral_mul_left_eq_setIntegral μ hFc x]
  have h : {k : Fock.unitaryGroup (1 : n → ℤˣ) |
      ((x⁻¹ * k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit 1 o} = univ :=
    eq_univ_of_forall fun k ↦ coe_mem_openFlagOrbit_one o _
  rw [h, Measure.restrict_univ]

end CompactDual

/-- **The Cayley measure of `U(n)` and the normalized Haar measure.** The identification of
`U(diag 1)` with `U(n)` carries a Cayley measure to its total mass times the normalized Haar
measure. -/
theorem map_unitaryEquivOfEq_cayleyMeasure_one [MeasurableSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    [BorelSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure] :
    (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ).map
        (unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))) =
      unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ univ •
        haarProb (Matrix.unitaryGroup n ℂ) := by
  let ν := unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ
  have : ν.IsHaarMeasure := unitaryGroupOf.isHaarMeasure_cayleyMeasure _
    (by simp [Fock.signMatrix_one]) (by simp [Fock.signMatrix_one])
  let g := unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))
  have hg : Continuous g := continuous_unitaryEquivOfEq _
  have : (ν.map g).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure ν g.toMonoidHom hg g.surjective
  -- Both sides are left-invariant with the same total mass.
  have : (ν univ • haarProb (Matrix.unitaryGroup n ℂ)).IsHaarMeasure :=
    .smul _ (NeZero.ne _) (measure_ne_top _ _)
  have : IsFiniteMeasure (ν univ • haarProb (Matrix.unitaryGroup n ℂ)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq (ν.map g) _ ?_
  simp [ν, Measure.map_apply hg.measurable .univ]

/-- **Invariance of integrals of densities on flags over `U(n)`**, for the normalized Haar measure
of `Matrix.unitaryGroup n ℂ`. For a density `F` on the flags of `o`, continuous on `GL n ℂ`, and an
invertible `x`, `∫_{U(n)} F (x u) du = ∫_{U(n)} F u du`. -/
theorem IsFlagDensity.integral_haarProb_mul_left_eq_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (hFc : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ u : Matrix.unitaryGroup n ℂ, F ((x : Matrix n n ℂ) * u) ∂haarProb (Matrix.unitaryGroup n ℂ) =
      ∫ u : Matrix.unitaryGroup n ℂ, F u ∂haarProb (Matrix.unitaryGroup n ℂ) := by
  borelize ↥(Fock.unitaryGroup (1 : n → ℤˣ))
  let ν := unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) Measure.addHaar
  have : ν.IsHaarMeasure := unitaryGroupOf.isHaarMeasure_cayleyMeasure _
    (by simp [Fock.signMatrix_one]) (by simp [Fock.signMatrix_one])
  let g := unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))
  have hg : Continuous g := continuous_unitaryEquivOfEq _
  have hge := (hg.isClosedEmbedding g.injective).measurableEmbedding
  have hν : (ν univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨NeZero.ne _, measure_ne_top _ _⟩
  -- `U(diag 1)` is `U(n)`, and the Cayley measure is a multiple of the normalized Haar measure.
  have h (f : Matrix.unitaryGroup n ℂ → E) :
      (ν univ).toReal • ∫ u, f u ∂haarProb (Matrix.unitaryGroup n ℂ) = ∫ k, f (g k) ∂ν := by
    rw [← integral_smul_measure, ← map_unitaryEquivOfEq_cayleyMeasure_one, hge.integral_map]
  refine smul_right_injective E hν ?_
  simp only [h, g, coe_unitaryEquivOfEq]
  exact hF.integral_unitaryGroup_one_mul_left_eq_self _ hFc x

/-- The matrices of `U(n)` in the open orbit `U(ε) B` form a measurable set. -/
theorem measurableSet_coe_mem_openFlagOrbit (ε : n → ℤˣ) (o : n → ℤ) :
    MeasurableSet {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε o} :=
  ((isOpen_openFlagOrbit ε o).preimage continuous_subtypeVal).measurableSet

/-- **Integrals of densities on flags and the complement of the open orbit.** Let `F` be a density
on the flags of `o` with values in a real normed space, continuous on `GL n ℂ`. Its integral over
`U(ε)` for a Cayley measure is its integral over `U(n)` minus the integral over the `u ∈ U(n)`
outside the open orbit `U(ε) B`, times the total mass of `U(n)` for the Cayley measure built from
the same additive Haar measure. The integrals over `U(n)` are for the normalized Haar measure. -/
theorem IsFlagDensity.integral_eq_smul_integral_haarProb_sub {ε : n → ℤˣ}
    [MeasurableSpace (Fock.unitaryGroup ε)] [BorelSpace (Fock.unitaryGroup ε)]
    [MeasurableSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    [BorelSpace (Fock.unitaryGroup (1 : n → ℤˣ))]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) [μ.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (hFc : Continuous fun y : GL n ℂ ↦ F y) :
    ∫ g : Fock.unitaryGroup ε, F ((g : GL n ℂ) : Matrix n n ℂ)
        ∂unitaryGroupOf.cayleyMeasure (Fock.signMatrix ε) μ =
      (unitaryGroupOf.cayleyMeasure (Fock.signMatrix (1 : n → ℤˣ)) μ).real univ •
        (∫ u : Matrix.unitaryGroup n ℂ, F u ∂haarProb (Matrix.unitaryGroup n ℂ) -
          ∫ u in {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε o}ᶜ,
            F u ∂haarProb (Matrix.unitaryGroup n ℂ)) := by
  let g := unitaryEquivOfEq (Fock.unitaryGroup_one (ι := n))
  have hg : Continuous g := continuous_unitaryEquivOfEq _
  have hge := (hg.isClosedEmbedding g.injective).measurableEmbedding
  have hFu : Continuous fun u : Matrix.unitaryGroup n ℂ ↦ F u :=
    hFc.comp Unitary.continuous_toUnits
  have hint : Integrable (fun u : Matrix.unitaryGroup n ℂ ↦ F u)
      (haarProb (Matrix.unitaryGroup n ℂ)) :=
    hFu.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- The part of `U(diag 1)` in the orbit corresponds to the part of `U(n)` in the orbit.
  have hset : g ⁻¹' {u : Matrix.unitaryGroup n ℂ | (u : Matrix n n ℂ) ∈ openFlagOrbit ε o} =
      {k : Fock.unitaryGroup (1 : n → ℤˣ) |
        ((k : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o} := by
    ext k
    simp [g]
  have h := hF.integral_mul_left_eq_setIntegral (ε := ε) μ hFc 1
  simp only [one_mul, inv_one] at h
  rw [h, ← eq_sub_of_add_eq (integral_add_compl (measurableSet_coe_mem_openFlagOrbit ε o) hint),
    measureReal_def, ← integral_smul_measure, ← Measure.restrict_smul,
    ← map_unitaryEquivOfEq_cayleyMeasure_one μ, hge.setIntegral_map, hset]
  simp only [g, coe_unitaryEquivOfEq]

end TauCeti.DiscreteSeries

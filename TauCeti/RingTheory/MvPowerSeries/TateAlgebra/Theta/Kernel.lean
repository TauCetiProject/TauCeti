/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.PDeriv.Kernel
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Theta

import Mathlib.LinearAlgebra.Projection

/-!
# The kernel of partial theta on a union of discs

The chart families have positive polyradii and coefficients in an ultrametric normed
commutative ring. Partial theta in coordinate `i` on such a family scales the
`l`-fold chart derivative by `u⁻¹ ^ l` for a unit `u` of the coefficient ring. On a
residue-disc cover, `AnalyticWeight.discTheta_toDiscs` takes `u` to be the image of the
chart radius in the selected coordinate. For classical degree `n`, the order is `l = n + 1`.

* `discTheta_eq_zero_iff_exists_sum` characterizes the kernel over rings without additive
  torsion: each component is polynomial of degree less than `l` in its chart variable `X i`.
  When the image of the chart radius in the selected coordinate is a unit, affine change of
  coordinates gives the same bound in the global variable. The characterization here is stated
  in the chart variable.
* Over rings without additive torsion, `discVarTrunc` projects onto the kernel. Its
  supremum-norm bound requires a finite family.
* `AnalyticWeight.discTheta_refineDiscs` commutes partial theta with refinement for
  compatible scales, and `AnalyticWeight.discTheta_refineDiscs_eq_zero` shows that refinement
  preserves the kernel for arbitrary unit scales.

The one-disc results are `iterate_restrictedPDeriv_eq_zero_iff_exists_sum` and
`restrictedVarTrunc_eq_self_iff`. The affine chain rule relates the chart derivatives.

## References

* K. Buzzard, *On p-adic families of automorphic forms*, §7.
-/

public section

open _root_.MvPowerSeries

namespace TauCeti.MvPowerSeries

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

section DiscFamily

variable {ι σ : Type*} {c : σ → ℝ} [∀ i, Fact (0 < c i)]

local notation "Tate" => IsRestricted.subring (R := R) c
local notation "Discs" => (ι → Tate)

/-- Partial theta of order `l` in coordinate `i` on a family of restricted series.
The charts have positive polyradii and ultrametric normed commutative coefficients.
The operator scales the iterated chart derivative by `u⁻¹ ^ l` for any unit `u`.
See `AnalyticWeight.discTheta_toDiscs` for the chart-radius choice of `u`. -/
noncomputable def discTheta (i : σ) (l : ℕ) (u : Rˣ) : Discs →L[R] Discs :=
  let D : Tate →L[R] Tate :=
    ⟨(restrictedPDeriv i).toLinearMap, continuous_restrictedPDeriv i⟩
  ContinuousLinearMap.piMap fun _ ↦ ((↑u⁻¹ : R) ^ l) • D ^ l

/-- Partial theta in one chart is the iterated chart derivative scaled by `u⁻¹ ^ l`. -/
@[simp]
theorem discTheta_apply (i : σ) (l : ℕ) (u : Rˣ) (f : Discs)
    (a : ι) :
    discTheta i l u f a = (↑u⁻¹ : R) ^ l • (restrictedPDeriv i)^[l] (f a) := by
  simp only [discTheta, ContinuousLinearMap.coe_piMap', Pi.map_apply, smul_apply,
    FunLike.coe_pow_eq_iterate, ContinuousLinearMap.coe_mk', Derivation.coeFn_coe]

/-- Partial theta vanishes exactly when the iterated chart derivative vanishes on every disc. -/
theorem discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero
    {i : σ} {l : ℕ} (u : Rˣ) {f : Discs} :
    discTheta i l u f = 0 ↔ ∀ a, (restrictedPDeriv i)^[l] (f a) = 0 := by
  have hscale : IsUnit ((↑u⁻¹ : R) ^ l) := (u⁻¹).isUnit.pow l
  simp only [funext_iff, Pi.zero_apply, discTheta_apply, hscale.smul_eq_zero]

/-- Over a ring without additive torsion, the kernel of partial theta consists of families
that are polynomial of degree less than `l` in the selected variable on each disc. The
coefficients of these polynomials are restricted series independent of that variable. -/
theorem discTheta_eq_zero_iff_exists_sum [IsAddTorsionFree R]
    {i : σ} {l : ℕ} (u : Rˣ) {f : Discs} :
    discTheta i l u f = 0 ↔ ∀ a, ∃ g : ℕ → Tate,
      (∀ m, restrictedPDeriv i (g m) = 0) ∧
        f a = ∑ m ∈ Finset.range l,
          g m * ⟨X i, isRestricted_X c i⟩ ^ m := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero]
  exact forall_congr' fun _ ↦ iterate_restrictedPDeriv_eq_zero_iff_exists_sum

/-- Truncate below degree `l` in the selected variable on each member of a family of charts
with positive polyradii and ultrametric normed commutative coefficients. -/
noncomputable def discVarTrunc (i : σ) (l : ℕ) : Discs →L[R] Discs :=
  ContinuousLinearMap.piMap fun _ ↦ restrictedVarTrunc i l

/-- The projection on one chart is the one-variable truncation of the chart series. -/
@[simp]
theorem discVarTrunc_apply (i : σ) (l : ℕ) (f : Discs)
    (a : ι) :
    discVarTrunc i l f a = restrictedVarTrunc i l (f a) := by
  simp only [discVarTrunc, ContinuousLinearMap.coe_piMap', Pi.map_apply]

/-- The projection does not increase the supremum of the chart Gauss norms
of a finite family. -/
theorem norm_discVarTrunc_le [Fintype ι]
    (i : σ) (l : ℕ) (f : Discs) :
    ‖discVarTrunc i l f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun a ↦ by
    rw [discVarTrunc_apply]
    exact (norm_restrictedVarTrunc_le i l (f a)).trans (norm_le_pi_norm f a)

/-- Truncating the family twice has the same effect as truncating it once. -/
@[simp]
theorem discVarTrunc_discVarTrunc (i : σ) (l : ℕ) (f : Discs) :
    discVarTrunc i l (discVarTrunc i l f) = discVarTrunc i l f := by
  funext a
  simp

/-- The truncated family is killed by partial theta, also over rings with additive torsion. -/
@[simp]
theorem discTheta_discVarTrunc (i : σ) (l : ℕ) (u : Rˣ) (f : Discs) :
    discTheta i l u (discVarTrunc i l f) = 0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero]
  intro a
  simp

/-- Over a ring without additive torsion, truncation fixes precisely the families in the
kernel of partial theta. -/
theorem discVarTrunc_eq_self_iff [IsAddTorsionFree R]
    {i : σ} {l : ℕ} (u : Rˣ) {f : Discs} :
    discVarTrunc i l f = f ↔ discTheta i l u f = 0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero, funext_iff]
  simp only [discVarTrunc_apply, restrictedVarTrunc_eq_self_iff]

/-- Over a ring without additive torsion, the range of componentwise truncation is the
kernel of partial theta. -/
theorem range_discVarTrunc [IsAddTorsionFree R] (i : σ) (l : ℕ) (u : Rˣ) :
    (discVarTrunc (R := R) (ι := ι) (c := c) i l).range =
      (discTheta (ι := ι) (c := c) i l u).ker := by
  have hp : IsIdempotentElem (discVarTrunc (R := R) (ι := ι) (c := c) i l).toLinearMap :=
    LinearMap.ext fun f ↦ by
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
        discVarTrunc_discVarTrunc i l f
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [LinearMap.IsIdempotentElem.mem_range_iff hp, ContinuousLinearMap.coe_coe]
  exact discVarTrunc_eq_self_iff u

end DiscFamily

/-! The restriction and refinement laws use a commutative base ring `O` and an analytic
weight `κ` over complete coefficients with `‖(1 : R)‖ = 1`. The radii satisfy
`0 < r i < 1`. The automorphy factor uses `hI : I ≤ Ring.jacobson O` and the bounds
`hσ` and `hσI` on `‖σ i x‖`, by one on `O` and by `r i` on `I`. -/

namespace AnalyticWeight

variable {O : Type*} [CommRing O] {π : O} {k : ℕ}

local notation "Tate₁" => IsRestricted.subring (R := R) (fun _ : Fin k ↦ (1 : ℝ))
local notation "Discs[" p "]" => (O ⧸ Ideal.span {p} → Tate₁)

variable [NormOneClass R] [CompleteSpace R] {I : Ideal O} {hI : I ≤ Ring.jacobson O}
  {σ : Fin k → O →+* R} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]
  (κ : AnalyticWeight R σ r)
  (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i)
  (hr : ∀ i, r i < 1)
  (s : O ⧸ Ideal.span {π} → O)

/-- If `hu` identifies the unit scale with the image of the chart radius, disc theta of a
restricted global series is the restriction of its `l`-fold global partial derivative,
using the chart centers `s`. The analytic-weight and chart assumptions are those stated
above for the restriction and refinement laws. -/
theorem discTheta_toDiscs (i : Fin k) (l : ℕ) (u : Rˣ) (hu : (u : R) = σ i π) (f : Tate₁) :
    discTheta i l u ((κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s f) =
      (κ.automorphyFactor (hI := hI) hσ hσI hr).toDiscs s ((restrictedPDeriv i)^[l] f) := by
  funext a
  rw [discTheta_apply, κ.iterate_restrictedPDeriv_automorphyFactor_toDiscs hσ hσI hr s,
    ← hu, smul_smul, ← mul_pow]
  simp

/-- Partial theta commutes with refinement when the fine scale `u'` is the coarse scale `u`
times the image of the refinement radius `π'` in the selected coordinate. The chart
representatives `s` and `s'` satisfy the quotient section laws `hs` and `hs'`. The
analytic-weight and chart assumptions are those stated above for the refinement laws. -/
theorem discTheta_refineDiscs (π' : O)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (s' : O ⧸ Ideal.span {π * π'} → O)
    (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)
    (i : Fin k) (l : ℕ) (u u' : Rˣ) (hu' : (u' : R) = (u : R) * σ i π') (f : Discs[π]) :
    discTheta i l u' ((κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs' f) =
      (κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs'
        (discTheta i l u f) := by
  have hscale : (↑u'⁻¹ : R) * σ i π' = ↑u⁻¹ := by
    symm
    rw [Units.eq_inv_mul_iff_mul_eq, hu', mul_comm (u : R) (σ i π'), mul_assoc]
    simp
  have htheta :
      discTheta i l u f = (↑u⁻¹ : R) ^ l • (fun a ↦ (restrictedPDeriv i)^[l] (f a)) :=
    funext fun a ↦ discTheta_apply i l u f a
  funext b
  rw [discTheta_apply, κ.iterate_restrictedPDeriv_automorphyFactor_refineDiscs hσ hσI hr s
    π' hs s' hs', smul_smul, ← mul_pow, hscale, htheta, map_smul, Pi.smul_apply]

/-- Refinement preserves vanishing of partial theta (`hf`) for arbitrary coarse and fine
unit scales. The chart representatives `s` and `s'` satisfy `hs` and `hs'`. The
analytic-weight and chart assumptions are those stated above for the refinement laws. -/
theorem discTheta_refineDiscs_eq_zero (π' : O)
    (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)
    (s' : O ⧸ Ideal.span {π * π'} → O)
    (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)
    {i : Fin k} {l : ℕ} {u : Rˣ} (u' : Rˣ) {f : Discs[π]}
    (hf : discTheta i l u f = 0) :
    discTheta i l u' ((κ.automorphyFactor (hI := hI) hσ hσI hr).refineDiscs π' s hs s' hs' f) =
      0 := by
  rw [discTheta_eq_zero_iff_iterate_restrictedPDeriv_eq_zero] at hf ⊢
  have hzero : (fun a ↦ (restrictedPDeriv i)^[l] (f a)) = 0 := funext hf
  intro b
  rw [κ.iterate_restrictedPDeriv_automorphyFactor_refineDiscs hσ hσI hr s π' hs s' hs',
    hzero, map_zero, Pi.zero_apply, smul_zero]

end AnalyticWeight

end TauCeti.MvPowerSeries

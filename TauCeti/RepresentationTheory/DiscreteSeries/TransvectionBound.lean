/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryTransvection
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.UpperHalfPlane.Schwarz
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.UpperHalfPlane

/-!
# Transvection-invariance decay bound for bounded holomorphic functions of a weight

Let `ε : n → ℤˣ` be a sign vector with indefinite unitary group
`U(ε) = TauCeti.Fock.unitaryGroup ε`, `o : n → ℤ` a positive-first ordering
(`TauCeti.DiscreteSeries.IsPosFirstOrder`), and `u : Φ → n → ℤ` a finite family of weights with
(`TauCeti.DiscreteSeries.HasHolGap ε (u τ) 1`) and entries bounded in modulus by `A`.
Let `F : (Φ → U(ε)) → ℂ` be holomorphic of weight `u` (`TauCeti.DiscreteSeries.IsHolOfWeight`),
bounded by `C`, and left invariant under a tuple `t` of unitary transvections along isotropic
vectors `y τ` with parameters `-a τ` (unitarity of `t τ` forces `a τ` to be purely imaginary
whenever `y τ ≠ 0`). Setting `η τ = (a τ).im * ∑ i, ‖y τ i‖ ^ 2`,
if `0 ≤ η τ ≤ 1 / 2` for every `τ` and `0 < η τ₀` for at least one `τ₀`, then

`‖F 1‖ ≤ C * Real.exp (2 * A * (∑ τ, η τ) - 2 * Real.pi)`.

The proof continues `F` along the complexified one-parameter transvection subgroup
`ζ ↦ 1 - a (ζ - i) y y* diag(ε)` on the upper half plane `ℍ` via the block-LDU transvection
factorization (see
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.UpperHalfPlane`),
producing a `1`-periodic holomorphic function on `ℍ` bounded by `C * exp (2 * A * ∑ τ, η τ)` that
vanishes at `i∞`, and applies the Schwarz lemma at the cusp
(`TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic`) at `τ = i`.

## Main results

* `TauCeti.DiscreteSeries.norm_one_le_of_transvection_invariant`: exponential decay bound at the
  identity for a bounded holomorphic function of weight `u` invariant under an isotropic unitary
  transvection.

## References

* C. Poor and D. Yuen, *Linear dependence among Siegel modular forms*, Math. Ann. 318 (2000),
  205–234, Theorem 1.3.
* M. Eichler, *Über die Anzahl der linear unabhängigen Siegelschen Modulformen von gegebenem
  Gewicht*, Math. Ann. 213 (1975), 281–291.

## Provenance

Adapted from `New.Rows.norm_le_of_transvection_invariant` in
`src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
`InfinitePlace E` to an arbitrary finite index type `Φ`, removing the hypotheses `0 < C`, `2 ≤ A`,
`A * ∑ η ≤ 1`, and `(a τ).re = 0` (the last derived from `t τ ∈ U(ε)` and isotropy of `y τ`) in
favor of the sharp exponent `2 * A * (∑ τ, η τ) - 2 * Real.pi`, and relaxing positivity of `η` to
`∀ τ, 0 ≤ η τ` together with `∃ τ, 0 < η τ`.
-/

public section

open Finset Matrix Real UpperHalfPlane

namespace TauCeti.DiscreteSeries

section TransvectionBound

variable {Φ : Type*} [Fintype Φ]

/-- For nonnegative `c τ` and `η τ` with at least one `η τ₀ > 0`, the product
`∏ τ, c τ / √(1 + z.im * η τ)` tends to `0` as `z.im → ∞`. -/
private theorem tendsto_prod_div_sqrt_atImInfty {η c : Φ → ℝ} (hc : ∀ τ, 0 ≤ c τ)
    (hη : ∀ τ, 0 ≤ η τ) (hη_pos : ∃ τ, 0 < η τ) :
    Filter.Tendsto (fun z : ℍ ↦ ∏ τ : Φ, c τ / √(1 + z.im * η τ)) atImInfty (nhds 0) := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := hη_pos
  have h_le (z : ℍ) : ∏ τ : Φ, c τ / √(1 + z.im * η τ) ≤
      (c τ₀ / √(1 + z.im * η τ₀)) * ∏ τ ∈ univ.erase τ₀, c τ := by
    rw [← mul_prod_erase univ _ (mem_univ τ₀)]
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun τ _ ↦ div_nonneg (hc τ) (sqrt_nonneg _)) fun τ _ ↦ ?_)
      (div_nonneg (hc τ₀) (sqrt_nonneg _))
    exact div_le_self (hc τ) (one_le_sqrt.mpr (by linarith [mul_nonneg z.im_pos.le (hη τ)]))
  have h_tendsto : Filter.Tendsto
      (fun z : ℍ ↦ (c τ₀ / √(1 + z.im * η τ₀)) * ∏ τ ∈ univ.erase τ₀, c τ) atImInfty (nhds 0) := by
    have h₀ : Filter.Tendsto (fun z : ℍ ↦ c τ₀ / √(1 + z.im * η τ₀)) atImInfty (nhds 0) :=
      (tendsto_sqrt_atTop.comp <| tendsto_const_nhds.add_atTop
        (Filter.tendsto_comap.atTop_mul_const hτ₀)).const_div_atTop _
    simpa using h₀.mul_const (∏ τ ∈ univ.erase τ₀, c τ)
  exact squeeze_zero (fun z ↦ prod_nonneg fun τ _ ↦ div_nonneg (hc τ) (sqrt_nonneg _)) h_le
    h_tendsto

/-- If `f : ℍ → ℂ` satisfies `‖f z‖ ≤ C * ∏ τ, exp (2 * A * η τ) / √(1 + z.im * η τ)` with
`0 ≤ C`, `0 ≤ η τ` for every `τ`, and `0 < η τ₀` for some `τ₀`, then
`‖f z‖ ≤ C * exp (2 * A * ∑ τ, η τ)` for all `z : ℍ` and `f` tends to `0` along `atImInfty`. -/
private theorem bounded_and_tendsto_zero_of_prod_div_sqrt_le {f : ℍ → ℂ} {A C : ℝ} {η : Φ → ℝ}
    (hC : 0 ≤ C) (hη : ∀ τ, 0 ≤ η τ) (hη_pos : ∃ τ, 0 < η τ)
    (hf_le : ∀ z : ℍ, ‖f z‖ ≤ C * ∏ τ : Φ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ)) :
    (∀ z : ℍ, ‖f z‖ ≤ C * Real.exp (2 * A * ∑ τ : Φ, η τ)) ∧
      Filter.Tendsto f atImInfty (nhds 0) := by
  refine ⟨fun z ↦ (hf_le z).trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hC
    calc ∏ τ : Φ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ)
        ≤ ∏ τ : Φ, Real.exp (2 * A * η τ) :=
          Finset.prod_le_prod₀ (fun τ _ ↦ div_nonneg (exp_pos _).le (sqrt_nonneg _)) fun τ _ ↦
            div_le_self (exp_pos _).le
              (one_le_sqrt.mpr (by linarith [mul_nonneg z.im_pos.le (hη τ)]))
      _ = Real.exp (2 * A * ∑ τ : Φ, η τ) := by rw [← exp_sum, ← mul_sum]
  · exact squeeze_zero_norm hf_le <| by
      simpa using (tendsto_prod_div_sqrt_atImInfty (fun τ ↦ (exp_pos (2 * A * η τ)).le)
        hη hη_pos).const_mul C

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `y` is isotropic for `Fock.signMatrix ε` and the transvection along `y` with parameter `-a`
belongs to `Fock.unitaryGroup ε`, then there is a purely imaginary parameter `a'` giving the same
transvection and the same value of `a'.im * ∑ i, ‖y i‖ ^ 2`. -/
private theorem exists_re_eq_zero_unitaryTransvection {ε : n → ℤˣ} {a : ℂ} {y : n → ℂ}
    {t : Fock.unitaryGroup ε}
    (hy_iso : star y ⬝ᵥ Fock.signMatrix ε *ᵥ y = 0)
    (ht_eq : ((t : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) y (-a)) :
    ∃ a' : ℂ, a'.re = 0 ∧
      a'.im * ∑ i : n, ‖y i‖ ^ 2 = a.im * ∑ i : n, ‖y i‖ ^ 2 ∧
      ((t : GL n ℂ) : Matrix n n ℂ) =
        (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) y (-a') := by
  by_cases hy0 : y = 0
  · exact ⟨0, rfl, by simp [hy0], by simpa [hy0] using ht_eq⟩
  · refine ⟨a, ?_, rfl, ht_eq⟩
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy0
    have hJ : (Fock.signMatrix ε).IsHermitian := Fock.conjTranspose_signMatrix
    have hunit : (((t : GL n ℂ) : Matrix n n ℂ))ᴴ * Fock.signMatrix ε *
        ((t : GL n ℂ) : Matrix n n ℂ) = Fock.signMatrix ε := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroupOf_iff.mp t.property
    rw [ht_eq, Matrix.conjTranspose_unitaryTransvection_mul_mul_of_isotropic hJ hy_iso] at hunit
    have hsmul : (-a + star (-a)) •
        (Fock.signMatrix ε * vecMulVec y (star y) * Fock.signMatrix ε) = 0 := by
      simpa using sub_eq_zero.mpr hunit
    have hentry := congrArg (fun M : Matrix n n ℂ ↦ M i i) hsmul
    simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Fock.signMatrix_eq_diagonal,
      Matrix.diagonal_mul, Matrix.mul_diagonal, vecMulVec_apply, Pi.star_apply,
      Complex.star_def] at hentry
    have hdiag : ((ε i : ℤ) : ℂ) * (y i * (starRingEnd ℂ) (y i)) * ((ε i : ℤ) : ℂ) ≠ 0 := by
      have hε : ((ε i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
      exact mul_ne_zero (mul_ne_zero hε (mul_ne_zero hi (star_ne_zero.mpr hi))) hε
    have ha_sum : -a + (starRingEnd ℂ) (-a) = 0 := (mul_eq_zero.mp hentry).resolve_right hdiag
    have hre := congrArg Complex.re ha_sum
    simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.zero_re] at hre
    linarith

/-- Wrapper around the upper-half-plane transvection factorization returning elements of
`TauCeti.Fock.unitaryGroup ε` and `TauCeti.blockTriangularGroup ℂ o`. -/
private theorem exists_upperHalfPlane_factor {ε : n → ℤˣ} {o : n → ℤ} {u : n → ℤ} {A : ℝ}
    {a : ℂ} {y : n → ℂ} (ho : IsPosFirstOrder ε o) (hu : HasHolGap ε u 1)
    (h_wt : ∀ i : n, |(u i : ℝ)| ≤ A) (ha_re : a.re = 0)
    (hy_iso : star y ⬝ᵥ Fock.signMatrix ε *ᵥ y = 0)
    (hη_nonneg : 0 ≤ a.im * ∑ i : n, ‖y i‖ ^ 2) (hη_le : a.im * ∑ i : n, ‖y i‖ ^ 2 ≤ 2⁻¹)
    (z : ℍ) :
    ∃ (h : Fock.unitaryGroup ε) (b : blockTriangularGroup ℂ o),
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) y (-(a * ((z : ℂ) - Complex.I))) =
        ((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ) ∧
      ‖Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ)‖ ≤
        Real.exp (2 * A * (a.im * ∑ i : n, ‖y i‖ ^ 2)) /
          √(1 + z.im * (a.im * ∑ i : n, ‖y i‖ ^ 2)) := by
  obtain ⟨ho_inj, ho_pos⟩ := isPosFirstOrder_iff.mp ho
  obtain ⟨h, b, hb_tri, hb_det, hx_eq, hb_le⟩ :=
  exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le_upperHalfPlane
      ho_inj ho_pos (hasHolGap_iff.mp hu) h_wt
      (by simpa only [Fock.signMatrix_eq_diagonal] using hy_iso) ha_re rfl hη_nonneg hη_le z
  refine ⟨⟨h.val, (congrArg (fun M ↦ (h : GL n ℂ) ∈ Matrix.unitaryGroupOf M)
      (Fock.signMatrix_eq_diagonal ε)).mpr h.property⟩,
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero b hb_det,
      mem_blockTriangularGroup_iff.mpr hb_tri⟩, ?_, ?_⟩
  · simpa [Fock.signMatrix_eq_diagonal] using hx_eq
  · simpa [Matrix.diagChar_def] using hb_le

/-- An analytic extension `F'` realizing `IsHolOfWeight ε o u F` (with `ε' = 1`). -/
private def IsHolExt {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    (F : (Φ → Fock.unitaryGroup ε) → ℂ) (F' : (Φ → Matrix n n ℂ) → ℂ) : Prop :=
  ∀ (h : Φ → Fock.unitaryGroup ε) (b : Φ → blockTriangularGroup ℂ o),
    AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
      (fun τ i j ↦ (((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) i j) ∧
      F' (fun τ ↦ ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) =
        (∏ τ, Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F h

/-- Evaluating an extension witness `IsHolExt` on a matrix tuple factored entrywise as `h * b`. -/
private theorem IsHolExt.apply_of_eq {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (hF' : IsHolExt (ε := ε) (o := o) (u := u) F F') {M : Φ → Matrix n n ℂ}
    {h : Φ → Fock.unitaryGroup ε} {b : Φ → blockTriangularGroup ℂ o}
    (hM : ∀ τ, M τ = ((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) :
    F' M = (∏ τ, Matrix.diagChar (u τ) ((b τ : GL n ℂ) : Matrix n n ℂ)) * F h :=
  (congrArg F' (funext hM)).trans (hF' h b).2

omit [Fintype Φ] in
/-- The complexified one-parameter transvection path
`ζ ↦ (signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-(a τ * (ζ - I)))`. -/
private noncomputable def transvectionPath (ε : n → ℤˣ) (y : Φ → n → ℂ) (a : Φ → ℂ)
    (ζ : ℂ) (τ : Φ) : Matrix n n ℂ :=
  (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-(a τ * (ζ - Complex.I)))

omit [Fintype Φ] in
/-- At `ζ = I`, the transvection path evaluates to the identity matrix tuple `1`. -/
private theorem transvectionPath_I (ε : n → ℤˣ) (y : Φ → n → ℂ) (a : Φ → ℂ) :
    transvectionPath ε y a Complex.I = fun _ ↦ (1 : Matrix n n ℂ) :=
  funext fun _ ↦ by simp [transvectionPath]

/-- Along `transvectionPath ε y a`, a weight-`u` holomorphic function `F` invariant under
`t = transvectionPath ε y a (1 + I)` continues to a `1`-periodic holomorphic function on `ℍ`. -/
private theorem periodic_and_mdifferentiable_transvection {ε : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {F : (Φ → Fock.unitaryGroup ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    {a : Φ → ℂ} {y : Φ → n → ℂ} {t : Φ → Fock.unitaryGroup ε}
    (hy_iso : ∀ τ, star (y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0)
    (ht_eq : ∀ τ, ((t τ : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-a τ))
    (ht_fix : ∀ h, F (t * h) = F h)
    (h : ℍ → Φ → Fock.unitaryGroup ε) (b : ℍ → Φ → blockTriangularGroup ℂ o)
    (hx_eq : ∀ (z : ℍ) τ,
      transvectionPath ε y a z τ =
        ((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ))
    (hF'_mul : IsHolExt (ε := ε) (o := o) (u := u) F F') :
    Function.Periodic ((fun z : ℍ ↦ F' (transvectionPath ε y a z)) ∘ ofComplex) 1 ∧
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (fun z : ℍ ↦ F' (transvectionPath ε y a z)) := by
  have hy_iso' (τ : Φ) : (starRingEnd ℂ ∘ y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0 := by
    have h_star : starRingEnd ℂ ∘ y τ = star (y τ) :=
      funext fun i ↦ (congrFun Complex.star_def (y τ i)).symm
    rw [h_star]
    exact hy_iso τ
  have hx_add (ζ : ℂ) (τ : Φ) :
      ((t τ : GL n ℂ) : Matrix n n ℂ) * transvectionPath ε y a ζ τ =
        transvectionPath ε y a (ζ + 1) τ := by
    rw [ht_eq, transvectionPath, transvectionPath,
      Matrix.unitaryTransvection_mul_unitaryTransvection (hy_iso' τ)]
    congr 1
    ring
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex (h := 1) fun z ↦ ?_, fun z ↦ ?_⟩
  · have hx_shift : transvectionPath ε y a ((z : ℂ) + 1) = fun τ ↦
        (((t * h z) τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ) :=
      funext fun τ ↦ by
        rw [← hx_add, hx_eq z τ]
        simp [mul_assoc]
    simpa only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ), hx_shift,
      (hF'_mul (t * h z) (b z)).2, ht_fix] using (hF'_mul.apply_of_eq (hx_eq z)).symm
  · have hx_diff :
        DifferentiableAt ℂ (fun ζ : ℂ ↦ fun τ i j ↦ transvectionPath ε y a ζ τ i j) (z : ℂ) := by
      simp only [transvectionPath, Matrix.unitaryTransvection_def, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hF'_an' :
        AnalyticAt ℂ (F' ∘ fun w τ ↦ Matrix.of (w τ))
          (fun τ i j ↦ transvectionPath ε y a z τ i j) := by
      have hxe : (fun τ i j ↦ transvectionPath ε y a z τ i j) = fun τ i j ↦
          (((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ)) i j := by
        ext τ i j
        exact congrArg (fun M ↦ M i j) (hx_eq z τ)
      rw [hxe]
      exact (hF'_mul (h z) (b z)).1
    have hcomp : DifferentiableAt ℂ
        ((F' ∘ fun w τ ↦ Matrix.of (w τ)) ∘
          fun ζ : ℂ ↦ fun τ i j ↦ transvectionPath ε y a ζ τ i j) (z : ℂ) :=
      hF'_an'.differentiableAt.comp (z : ℂ) hx_diff
    exact hcomp.comp_mdifferentiableAt z.mdifferentiable_coe

/-- **Transvection-invariance decay bound for holomorphic functions of a weight.**
Let `o` be a positive-first ordering for `ε`, and let `F : (Φ → U(ε)) → ℂ` be holomorphic of
weight `u` (where each `u τ` has holomorphic gap `1` and entries bounded in modulus by `A`) and
globally bounded by `C`. Suppose `F` is left invariant under a tuple `t` of unitary transvections
along isotropic vectors `y τ` with parameters `-a τ` (unitarity of `t τ` forces `a τ` to be purely
imaginary whenever `y τ ≠ 0`). Setting `η τ = (a τ).im * ∑ i, ‖y τ i‖ ^ 2`, if `0 ≤ η τ ≤ 1 / 2`
for every `τ` and `0 < η τ₀` for at least one `τ₀`, then
`‖F 1‖ ≤ C * Real.exp (2 * A * (∑ τ, η τ) - 2 * Real.pi)`. -/
theorem norm_one_le_of_transvection_invariant {ε : n → ℤˣ} {o : n → ℤ} {u : Φ → n → ℤ}
    {F : (Φ → Fock.unitaryGroup ε) → ℂ} {A C : ℝ} {a : Φ → ℂ} {y : Φ → n → ℂ}
    {t : Φ → Fock.unitaryGroup ε}
    (ho : IsPosFirstOrder ε o) (h_gap : ∀ τ : Φ, HasHolGap ε (u τ) 1)
    (h_wt : ∀ (τ : Φ) (i : n), |(u τ i : ℝ)| ≤ A) (h_hol : IsHolOfWeight ε o u F)
    (hC : ∀ h, ‖F h‖ ≤ C)
    (hy_iso : ∀ τ, star (y τ) ⬝ᵥ Fock.signMatrix ε *ᵥ y τ = 0)
    (hη_nonneg : ∀ τ, 0 ≤ (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2)
    (hη_le : ∀ τ, (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2 ≤ 2⁻¹)
    (hη_pos : ∃ τ, 0 < (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2)
    (ht_eq : ∀ τ, ((t τ : GL n ℂ) : Matrix n n ℂ) =
      (Fock.signMatrix ε).unitaryTransvection (starRingEnd ℂ) (y τ) (-a τ))
    (ht_fix : ∀ h, F (t * h) = F h) :
    ‖F 1‖ ≤ C * Real.exp (2 * A * (∑ τ : Φ, (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2) - 2 * Real.pi) := by
  choose a' ha'_re ha'_η ht'_eq using
    fun τ ↦ exists_re_eq_zero_unitaryTransvection (hy_iso τ) (ht_eq τ)
  let η (τ : Φ) : ℝ := (a τ).im * ∑ i : n, ‖y τ i‖ ^ 2
  have hfactor (z : ℍ) (τ : Φ) :=
    exists_upperHalfPlane_factor ho (h_gap τ) (h_wt τ) (ha'_re τ) (hy_iso τ)
      (ha'_η τ ▸ hη_nonneg τ) (ha'_η τ ▸ hη_le τ) z
  choose h b hx_eq hb_le using hfactor
  have hx_path (z : ℍ) (τ : Φ) :
      transvectionPath ε y a' z τ =
        ((h z τ : GL n ℂ) : Matrix n n ℂ) * ((b z τ : GL n ℂ) : Matrix n n ℂ) := hx_eq z τ
  obtain ⟨F', hF'⟩ := isHolOfWeight_iff.mp h_hol
  have hF'_mul : IsHolExt (ε := ε) (o := o) (u := u) F F' := fun h' b' ↦
    hF' h' b' fun _ ↦ by simp [Fock.blockDiagonalSubalgebra_one]
  let f (z : ℍ) : ℂ := F' (transvectionPath ε y a' z)
  have hf_I : f UpperHalfPlane.I = F 1 := by
    simpa [f, transvectionPath_I, Matrix.diagChar_one] using (hF'_mul 1 1).2
  have hf_le (z : ℍ) : ‖f z‖ ≤ C * ∏ τ, Real.exp (2 * A * η τ) / √(1 + z.im * η τ) := by
    dsimp only [f]
    rw [hF'_mul.apply_of_eq (hx_path z), norm_mul, norm_prod, mul_comm]
    refine mul_le_mul (hC _) (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun τ _ ↦ ?_)
      (prod_nonneg fun _ _ ↦ norm_nonneg _) ((norm_nonneg _).trans (hC 1))
    simpa only [η, ← ha'_η τ] using hb_le z τ
  obtain ⟨hf_bdd, hf_lim⟩ := bounded_and_tendsto_zero_of_prod_div_sqrt_le
    ((norm_nonneg _).trans (hC 1)) hη_nonneg hη_pos hf_le
  obtain ⟨hf_per, hf_hol⟩ :=
    periodic_and_mdifferentiable_transvection hy_iso ht'_eq ht_fix h b hx_path hF'_mul
  have hschwarz := TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic (f := f) zero_lt_one
    hf_per hf_hol hf_lim (by simpa only [sub_zero] using hf_bdd) UpperHalfPlane.I
  rw [sub_zero, hf_I] at hschwarz
  simpa [mul_assoc, ← Real.exp_add, sub_eq_add_neg] using hschwarz

end TransvectionBound

end TauCeti.DiscreteSeries

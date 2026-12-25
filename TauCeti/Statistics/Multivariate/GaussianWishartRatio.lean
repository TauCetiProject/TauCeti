/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.NoncentralF.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralF.Moments
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Marginal
import TauCeti.Probability.HasLaw

/-!
# Distribution of a Gaussian quadratic form inverted by an independent Wishart matrix

If `y` has multivariate Gaussian law `N(δ, S)` with positive-definite covariance `S` in dimension
`p ≥ 1`, and `W` is independent of `y` with Gaussian-Gram Wishart law `W(m, S)` of degree
`m ≥ p`, then the scaled Hotelling-type quadratic form

`((m - p + 1) / p) * ⟪y, W⁻¹ y⟫`

has the noncentral `F` law with degrees of freedom `p` and `m - p + 1` and noncentrality
`⟪δ, S⁻¹ δ⟫`. Equivalently, with the averaged Wishart matrix `m⁻¹ • W`, the statistic
`((m - p + 1) / (p * m)) * ⟪y, (m⁻¹ • W)⁻¹ y⟫` has the same noncentral `F` law. When `δ = 0`,
this reduces to Fisher's central `F(p, m - p + 1)` law.

The proof reduces to `S = 1` by whitening with `(CFC.sqrt S)⁻¹` and then conjugates the Wishart
matrix by the measurable Householder reflection sending `u` to `‖u‖ • e₀`. Orthogonal invariance
of `W(m, 1)` leaves the joint law of `(u, H_u W H_uᵀ)` unchanged by Tonelli's theorem, which
splits `⟪u, W⁻¹ u⟫` into the independent squared norm `‖u‖²` (noncentral chi-squared) and the
reciprocal `(0, 0)` entry of `(H_u W H_uᵀ)⁻¹` (central chi-squared of degree `m - p + 1`).

## Main results

* `TauCeti.ae_posDef_of_hasLaw_wishartGramMeasure` and
  `TauCeti.ae_isUnit_det_of_hasLaw_wishartGramMeasure`: a Wishart random matrix of degree `m ≥ p`
  and positive-definite scale is almost surely positive definite and invertible.
* `TauCeti.map_inner_inv_wishartGramMeasure`: the measure-level law of
  `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` under `N(δ, S) ⊗ W(m, S)`.
* `TauCeti.hasLaw_noncentralF_inner_inv_wishartGram`: the random-variable noncentral `F` law for
  independent Gaussian `y` and Wishart `W`.
* `TauCeti.hasLaw_fisherSnedecor_inner_inv_wishartGram`: the central specialization (`δ = 0`).
* `TauCeti.hasLaw_noncentralF_inner_inv_div_wishartGram`: the scaled-Wishart form
  `((m - p + 1) / (p * m)) * ⟪y, (m⁻¹ • W)⁻¹ y⟫`.
* `TauCeti.integral_inner_inv_wishartGram`: expectation `(p + ⟪δ, S⁻¹ δ⟫) / (m - p - 1)` when
  `p + 1 < m`.

## References

* R. Wilkinson, *MATH3030 Multivariate Statistics*, lecture notes, Section 7.3, Definition 7.4,
  Proposition 7.11 and Proposition 7.12.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Section 3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace

namespace TauCeti

open TauCeti.Probability

/-! ### Householder reflection and orthogonal invariance -/

section Helpers

variable {p : ℕ}

/-- The first standard basis vector in `EuclideanSpace ℝ (Fin p)` for `1 ≤ p`. -/
private abbrev e0 (hp : 1 ≤ p) : EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)

/-- The measurable Householder reflection mapping `u` to `‖u‖ • e₀`. Because `2 / 0 = 0` in `ℝ`,
the formula automatically evaluates to `1` when `u = ‖u‖ • e₀`, requiring no case split. -/
private def householderMatrix (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  let v := u - ‖u‖ • e0 hp
  1 - (2 / ‖v‖ ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp

private theorem householderMatrix_transpose (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p)) :
    (householderMatrix hp u)ᵀ = householderMatrix hp u := by
  ext i j
  simp [householderMatrix, Matrix.one_apply, Matrix.vecMulVec_apply, mul_comm, eq_comm]

private theorem vecMulVec_mul_vecMulVec_self (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.vecMulVec v.ofLp v.ofLp * Matrix.vecMulVec v.ofLp v.ofLp =
      ‖v‖ ^ 2 • Matrix.vecMulVec v.ofLp v.ofLp := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.vecMulVec_apply]
  calc ∑ k : Fin p, v i * v k * (v k * v j)
      = ∑ k : Fin p, v k ^ 2 * (v i * v j) := Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin p, v k ^ 2) * (v i * v j) := (Finset.sum_mul ..).symm

private theorem householderMatrix_mul_self (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p)) :
    householderMatrix hp u * householderMatrix hp u = 1 := by
  set v := u - ‖u‖ • e0 hp
  change (1 - (2 / ‖v‖ ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp) *
      (1 - (2 / ‖v‖ ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp) = 1
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  rw [sub_mul, mul_sub, mul_sub]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    vecMulVec_mul_vecMulVec_self]
  have hc : 2 / ‖v‖ ^ 2 * (2 / ‖v‖ ^ 2 * ‖v‖ ^ 2) = 2 / ‖v‖ ^ 2 + 2 / ‖v‖ ^ 2 := by
    field_simp [hvn]
    ring
  rw [hc, add_smul]
  abel

private theorem vecMulVec_toEuclideanLin (v u : EuclideanSpace ℝ (Fin p)) :
    (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u = ⟪v, u⟫ • v := by
  ext i
  rw [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ j : Fin p, v i * v j * u j
      = ∑ j : Fin p, u j * v j * v i := Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin p, u j * v j) * v i := (Finset.sum_mul ..).symm

private theorem two_mul_inner_householder (hp : 1 ≤ p) (u : EuclideanSpace ℝ (Fin p)) :
    2 * ⟪u - ‖u‖ • e0 hp, u⟫ = ‖u - ‖u‖ • e0 hp‖ ^ 2 := by
  have he0 : ‖e0 hp‖ = 1 := by simp [e0]
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (norm_nonneg u), he0, mul_one,
    inner_sub_left, real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm (e0 hp) u]
  ring

private theorem householderMatrix_toEuclideanLin_self (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin p)) :
    (householderMatrix hp u).toEuclideanLin u = ‖u‖ • e0 hp := by
  set v := u - ‖u‖ • e0 hp
  change (1 - (2 / ‖v‖ ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u = ‖u‖ • e0 hp
  rcases eq_or_ne v 0 with hv | hv
  · have hu : u = ‖u‖ • e0 hp := sub_eq_zero.1 hv
    rw [hv, norm_zero, zero_pow two_ne_zero, div_zero, zero_smul, sub_zero,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    exact hu
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hinner : 2 / ‖v‖ ^ 2 * ⟪v, u⟫ = 1 := by
    rw [div_mul_eq_mul_div, two_mul_inner_householder hp u, div_self hvn]
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply, ← Matrix.toEuclideanLin, vecMulVec_toEuclideanLin,
    smul_smul, hinner, one_smul]
  exact sub_sub_cancel u (‖u‖ • e0 hp)

private theorem inner_inv_eq_norm_sq_mul_inv_householder (hp : 1 ≤ p)
    (u : EuclideanSpace ℝ (Fin p)) (V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ⟪u, ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin u⟫ =
      ‖u‖ ^ 2 *
        ((Matrix.symmetricCongruenceLinearMap (householderMatrix hp u) V :
            Matrix (Fin p) (Fin p) ℝ)⁻¹ ⟨0, hp⟩ ⟨0, hp⟩) := by
  set H := householderMatrix hp u
  have hHT : Hᵀ = H := householderMatrix_transpose hp u
  have hHH : H * H = 1 := householderMatrix_mul_self hp u
  have hHinv : H⁻¹ = H := Matrix.inv_eq_left_inv hHH
  have hcong : ((Matrix.symmetricCongruenceLinearMap H V : Matrix (Fin p) (Fin p) ℝ)⁻¹) =
      H * (V : Matrix (Fin p) (Fin p) ℝ)⁻¹ * H := by
    rw [Matrix.coe_symmetricCongruenceLinearMap_apply, hHT, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      hHinv, Matrix.mul_assoc]
  have hquad : ⟪u, ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin u⟫ =
      ⟪H.toEuclideanLin u,
        ((Matrix.symmetricCongruenceLinearMap H V :
            Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (H.toEuclideanLin u)⟫ := by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
      hHT, hcong]
    have hmul : H * (H * (V : Matrix (Fin p) (Fin p) ℝ)⁻¹ * H) * H =
        (V : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
      simp only [← Matrix.mul_assoc, hHH, Matrix.one_mul]
      rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
    rw [hmul]
  rw [hquad, householderMatrix_toEuclideanLin_self hp u, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq]
  congr 1
  simp [e0, EuclideanSpace.inner_single_left, Matrix.toEuclideanLin]

private theorem measurable_householderMatrix (hp : 1 ≤ p) :
    Measurable (householderMatrix hp) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  have hv : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ u - ‖u‖ • e0 hp) := by fun_prop
  have hcoord : ∀ k : Fin p, Measurable (fun u : EuclideanSpace ℝ (Fin p) ↦
      (u - ‖u‖ • e0 hp) k) :=
    fun k ↦ ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).comp hv).measurable
  have hfun : (fun u : EuclideanSpace ℝ (Fin p) ↦ householderMatrix hp u i j) =
      fun u ↦ (1 : Matrix (Fin p) (Fin p) ℝ) i j -
        2 / ‖u - ‖u‖ • e0 hp‖ ^ 2 * ((u - ‖u‖ • e0 hp) i * (u - ‖u‖ • e0 hp) j) := by
    funext u
    simp only [householderMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply]
  rw [hfun]
  exact measurable_const.sub ((measurable_const.div (by fun_prop)).mul ((hcoord i).mul (hcoord j)))

private theorem measurable_householderCongruence (hp : 1 ≤ p) :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (z.fst, Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd)) := by
  refine measurable_fst.prodMk ?_
  have hH : ∀ a b : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ householderMatrix hp z.fst a b) :=
    fun a b ↦ ((measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (measurable_householderMatrix hp))).comp measurable_fst
  have hV : ∀ a b : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (z.snd : Matrix (Fin p) (Fin p) ℝ) a b) :=
    fun a b ↦ (selfAdjoint.measurable_coe_apply a b).comp measurable_snd
  have hcoe : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd :
        Matrix (Fin p) (Fin p) ℝ)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have hfun : (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd :
          Matrix (Fin p) (Fin p) ℝ) i j) =
        fun z ↦ ∑ l : Fin p, (∑ k : Fin p, householderMatrix hp z.fst i k *
          (z.snd : Matrix (Fin p) (Fin p) ℝ) k l) * householderMatrix hp z.fst j l := by
      funext ⟨u, V⟩
      simp [Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.mul_apply]
    rw [hfun]
    exact Finset.measurable_sum _ fun l _ ↦
      (Finset.measurable_sum _ fun k _ ↦ (hH i k).mul (hV k l)).mul (hH j l)
  exact hcoe.subtype_mk

/-- If a jointly measurable fiber map `F a` preserves `ν` for every `a`, then the shear
`(a, b) ↦ (a, F a b)` preserves the product measure `μ.prod ν`. -/
private theorem map_prod_shear_eq_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α → β → β}
    (hF : Measurable fun z : α × β ↦ (z.fst, F z.fst z.snd))
    (hinv : ∀ a, ν.map (F a) = ν) :
    (μ.prod ν).map (fun z : α × β ↦ (z.fst, F z.fst z.snd)) = μ.prod ν := by
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.prod_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hFa : Measurable (F a) := (measurable_snd.comp hF).comp measurable_prodMk_left
  have hsa : MeasurableSet (Prod.mk a ⁻¹' s) := hs.preimage measurable_prodMk_left
  conv_rhs => rw [← hinv a]
  rw [Measure.map_apply hFa hsa]
  rfl

private theorem measurable_inner_inv_toEuclideanLin :
    Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) := by
  have hsum : (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      fun z ↦ ∑ i : Fin p, ∑ j : Fin p,
        ((symmetricInv z.snd : Matrix (Fin p) (Fin p) ℝ) i j * z.fst j) * z.fst i := by
    funext ⟨x, W⟩
    simp only [coe_symmetricInv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hentry : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (symmetricInv z.snd : Matrix (Fin p) (Fin p) ℝ) i j) :=
    ((selfAdjoint.measurable_coe_apply i j).comp measurable_symmetricInv).comp measurable_snd
  have hx : ∀ k : Fin p, Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦ z.fst k) :=
    fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) k).measurable.comp measurable_fst
  exact (hentry.mul (hx j)).mul (hx i)

private theorem map_inv_inv_apply_wishartGramMeasure_one {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    (wishartGramMeasure m (1 : Matrix (Fin p) (Fin p) ℝ)).map
        (fun V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹ ⟨0, hp⟩ ⟨0, hp⟩)⁻¹) =
      chiSquaredMeasure ((m : ℝ) - p + 1) := by
  have hm : (p : ℝ) - 1 < (m : ℝ) := by
    have : (p : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hpm
    linarith
  have h := map_inv_inv_apply_nonsingularWishartMeasure (S := (1 : Matrix (Fin p) (Fin p) ℝ))
    Matrix.PosDef.one hm ⟨0, hp⟩
  rw [inv_one, ← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hpm] at h
  simpa using h

private theorem map_householderCongruence_prod {m : ℕ} (hp : 1 ≤ p)
    (η : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (wishartGramMeasure m (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun z ↦ (z.fst, Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd)) =
      (multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (wishartGramMeasure m (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  refine map_prod_shear_eq_self
    (F := fun u V ↦ Matrix.symmetricCongruenceLinearMap (householderMatrix hp u) V)
    (measurable_householderCongruence hp) fun u ↦ ?_
  rw [map_symmetricCongruenceLinearMap_wishartGramMeasure m _ Matrix.PosSemidef.one,
    Matrix.mul_one, householderMatrix_transpose, householderMatrix_mul_self]

private theorem map_inner_inv_wishartGramMeasure_one {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    (η : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian η (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (wishartGramMeasure m (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun z ↦ ((m : ℝ) - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      noncentralFMeasure p ((m : ℝ) - p + 1) (‖η‖₊ ^ 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk0 : (0 : ℝ) < (m : ℝ) - p + 1 := by
    have : (p : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hpm
    linarith
  let g : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun z ↦ (z.fst, Matrix.symmetricCongruenceLinearMap (householderMatrix hp z.fst) z.snd)
  let f₁ : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ ‖u‖ ^ 2
  let f₂ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun V ↦ ((V : Matrix (Fin p) (Fin p) ℝ)⁻¹ ⟨0, hp⟩ ⟨0, hp⟩)⁻¹
  let r : ℝ × ℝ → ℝ := fun z ↦ z.fst / p / (z.snd / ((m : ℝ) - p + 1))
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by
    have h : Measurable (fun V : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((symmetricInv V : Matrix (Fin p) (Fin p) ℝ) ⟨0, hp⟩ ⟨0, hp⟩)⁻¹) :=
      ((selfAdjoint.measurable_coe_apply ⟨0, hp⟩ ⟨0, hp⟩).comp measurable_symmetricInv).inv
    simpa only [coe_symmetricInv] using h
  have hr : Measurable r := by fun_prop
  have hcomp : (fun z : EuclideanSpace ℝ (Fin p) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((m : ℝ) - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      (r ∘ Prod.map f₁ f₂) ∘ g := by
    funext ⟨u, V⟩
    simp only [Function.comp_apply, Prod.map_apply, r, f₁, f₂, g,
      inner_inv_eq_norm_sq_mul_inv_householder hp u V, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hcomp, ← Measure.map_map (hr.comp (hf₁.prodMap hf₂)) (measurable_householderCongruence hp),
    map_householderCongruence_prod hp η, ← Measure.map_map hr (hf₁.prodMap hf₂),
    ← Measure.map_prod_map _ _ hf₁ hf₂, map_norm_sq_multivariateGaussian_noncentral η,
    Fintype.card_fin, map_inv_inv_apply_wishartGramMeasure_one hp hpm,
    noncentralFMeasure_eq_map hp0 hk0]

private theorem inner_inv_whiten {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin p)) (W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ⟪(CFC.sqrt S)⁻¹.toEuclideanLin y,
        ((Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)⁻¹ W :
            Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin ((CFC.sqrt S)⁻¹.toEuclideanLin y)⟫ =
      ⟪y, ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin y⟫ := by
  have hKT : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_inv_sqrt S).eq
  have hKinv : ((CFC.sqrt S)⁻¹)⁻¹ = CFC.sqrt S :=
    Matrix.nonsing_inv_nonsing_inv _ hS.isUnit_det_sqrt
  have hmul1 : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
    Matrix.nonsing_inv_mul _ hS.isUnit_det_sqrt
  have hmul2 : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hS.isUnit_det_sqrt
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial, hKT,
    Matrix.coe_symmetricCongruenceLinearMap_apply, hKT, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    hKinv]
  have hsimp : (CFC.sqrt S)⁻¹ * (CFC.sqrt S * ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ * CFC.sqrt S)) *
      (CFC.sqrt S)⁻¹ = (W : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
    simp only [← Matrix.mul_assoc, hmul1, Matrix.one_mul]
    rw [Matrix.mul_assoc, hmul2, Matrix.mul_one]
  rw [hsimp]

end Helpers

/-! ### Almost-sure invertibility of Wishart matrices -/

section WishartInvertibility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m : ℕ}
  {S : Matrix (Fin p) (Fin p) ℝ} {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}

/-- A random Gaussian-Gram Wishart matrix of degree `m ≥ p` and positive-definite scale `S` is
positive definite almost surely. -/
theorem ae_posDef_of_hasLaw_wishartGramMeasure (hW : HasLaw W (wishartGramMeasure m S) P)
    (hS : S.PosDef) (hpm : p ≤ m) :
    ∀ᵐ ω ∂P, (W ω : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  hW.ae (ae_posDef_wishartGramMeasure hS hpm)

/-- A random Gaussian-Gram Wishart matrix of degree `m ≥ p` and positive-definite scale `S` is
almost surely invertible (has unit determinant). -/
theorem ae_isUnit_det_of_hasLaw_wishartGramMeasure (hW : HasLaw W (wishartGramMeasure m S) P)
    (hS : S.PosDef) (hpm : p ≤ m) :
    ∀ᵐ ω ∂P, IsUnit (W ω : Matrix (Fin p) (Fin p) ℝ).det :=
  (ae_posDef_of_hasLaw_wishartGramMeasure hW hS hpm).mono fun _ hpos ↦ hpos.det_pos.ne'.isUnit

end WishartInvertibility

/-! ### The Gaussian-Wishart ratio law -/

section GaussianWishartRatio

variable {p : ℕ}

/-- **Measure-level Gaussian-Wishart ratio law.** Under the product of `N(δ, S)` and `W(m, S)`
with `1 ≤ p ≤ m` and `S` positive definite, the scaled quadratic form
`((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` pushes forward to the noncentral `F` law with degrees `p` and
`m - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem map_inner_inv_wishartGramMeasure {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (δ : EuclideanSpace ℝ (Fin p)) :
    ((multivariateGaussian δ S).prod (wishartGramMeasure m S)).map
        (fun z ↦ ((m : ℝ) - p + 1) / p *
          ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) =
      noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫) := by
  let L₁ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := (CFC.sqrt S)⁻¹.toEuclideanLin
  let L₂ : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)⁻¹
  let F : EuclideanSpace ℝ (Fin p) × selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) → ℝ :=
    fun z ↦ ((m : ℝ) - p + 1) / p *
      ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫
  have hL₁ : Measurable L₁ := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hL₂ : Measurable L₂ := (LinearMap.continuous_of_finiteDimensional _).measurable
  have hF : Measurable F := (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hgauss : (multivariateGaussian δ S).map L₁ = multivariateGaussian (L₁ δ) 1 := by
    have h := map_affine_multivariateGaussian δ hS.posSemidef (CFC.sqrt S)⁻¹ 0
    simpa only [L₁, add_zero, hS.inv_sqrt_mul_mul_transpose_inv_sqrt] using h
  have hwish : (wishartGramMeasure m S).map L₂ = wishartGramMeasure m 1 := by
    rw [map_symmetricCongruenceLinearMap_wishartGramMeasure m _ hS.posSemidef,
      hS.inv_sqrt_mul_mul_transpose_inv_sqrt]
  have hcomp : F = F ∘ Prod.map L₁ L₂ := by
    funext ⟨y, W⟩
    simp only [Function.comp_apply, Prod.map_apply, F, L₁, L₂, inner_inv_whiten hS]
  have hnc : Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫ = ‖L₁ δ‖₊ ^ 2 := by
    rw [← hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt δ]
    ext
    simp [L₁]
  change ((multivariateGaussian δ S).prod (wishartGramMeasure m S)).map F = _
  rw [hcomp, ← Measure.map_map hF (hL₁.prodMap hL₂), ← Measure.map_prod_map _ _ hL₁ hL₂,
    hgauss, hwish, hnc]
  exact map_inner_inv_wishartGramMeasure_one hp hpm (L₁ δ)

/-- **Gaussian vector against an independent Wishart matrix.** If `y` has law `N(δ, S)` with `S`
positive definite and `W` is independent of `y` with Wishart law `W(m, S)` of degree `m ≥ p ≥ 1`,
then `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` has the noncentral `F` law with degrees `p` and `m - p + 1`
and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem hasLaw_noncentralF_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P := by
  have : IsFiniteMeasure P := hy.isFiniteMeasure
  have hF : Measurable (fun z : EuclideanSpace ℝ (Fin p) ×
      selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((m : ℝ) - p + 1) / p *
        ⟪z.fst, ((z.snd : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hlaw := (HasLaw.mk hF.aemeasurable (map_inner_inv_wishartGramMeasure hp hpm hS δ)).fun_comp
    (hyW.hasLaw_prod hy hW)
  dsimp only at hlaw
  exact hlaw

/-- **Central Gaussian-Wishart ratio law.** When `y` is centred (`N(0, S)`) and independent of
`W ~ W(m, S)` with `S` positive definite and `1 ≤ p ≤ m`, `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` has
Fisher's central `F` law with degrees `p` and `m - p + 1`. -/
theorem hasLaw_fisherSnedecor_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian 0 S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / p *
        ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (fisherSnedecorMeasure p ((m : ℝ) - p + 1)) P := by
  simpa [noncentralFMeasure_zero_noncentrality] using
    hasLaw_noncentralF_inner_inv_wishartGram hp hpm hS 0 hy hW hyW

/-- **Hotelling `T²` scaling for an averaged Wishart matrix.** With `S_hat = m⁻¹ • W` estimating
`S`, the rescaled Hotelling form `((m - p + 1) / (p * m)) * ⟪y, (m⁻¹ • W)⁻¹ y⟫` has the
noncentral `F` law with degrees `p` and `m - p + 1` and noncentrality `⟪δ, S⁻¹ δ⟫`. -/
theorem hasLaw_noncentralF_inner_inv_div_wishartGram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ ((m : ℝ) - p + 1) / (p * m) *
        ⟪y ω, ((((m : ℝ)⁻¹ • (W ω : Matrix (Fin p) (Fin p) ℝ))⁻¹)).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure p ((m : ℝ) - p + 1) (Real.toNNReal ⟪δ, (S⁻¹).toEuclideanLin δ⟫)) P := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine (hasLaw_noncentralF_inner_inv_wishartGram hp hpm hS δ hy hW hyW).congr
    (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.nonsing_inv_smul, inv_inv, map_smul, LinearMap.smul_apply, inner_smul_right]
  field_simp

/-- **Mean of the Gaussian-Wishart quadratic form.** When `p + 1 < m` (so `m - p + 1 > 2`), the
unscaled quadratic form `⟪y, W⁻¹ y⟫` has expectation `(p + ⟪δ, S⁻¹ δ⟫) / (m - p - 1)`. -/
theorem integral_inner_inv_wishartGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (hp : 1 ≤ p) (hpm : p + 1 < m) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (δ : EuclideanSpace ℝ (Fin p)) {y : Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ S) P) (hW : HasLaw W (wishartGramMeasure m S) P)
    (hyW : IndepFun y W P) :
    ∫ ω, ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P =
      ((p : ℝ) + ⟪δ, (S⁻¹).toEuclideanLin δ⟫) / ((m : ℝ) - p - 1) := by
  have hle : p ≤ m := by omega
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk2 : (2 : ℝ) < (m : ℝ) - p + 1 := by
    have : (p : ℝ) + 1 < (m : ℝ) := by exact_mod_cast hpm
    linarith
  have hk0 : (0 : ℝ) < (m : ℝ) - p + 1 := by linarith
  have hlaw := hasLaw_noncentralF_inner_inv_wishartGram hp hle hS δ hy hW hyW
  have hint := hlaw.integral_eq.trans (integral_id_noncentralFMeasure hp0 hk2 _)
  have hnn : 0 ≤ ⟪δ, (S⁻¹).toEuclideanLin δ⟫ := by
    rw [← hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt δ]
    positivity
  rw [integral_const_mul, Real.coe_toNNReal _ hnn] at hint
  have hdiv : ((m : ℝ) - p + 1) / p ≠ 0 := div_ne_zero hk0.ne' hp0.ne'
  have hsub : ((m : ℝ) - p + 1) - 2 = (m : ℝ) - p - 1 := by ring
  rw [hsub] at hint
  have hden : (m : ℝ) - p - 1 ≠ 0 := by linarith
  have hkey : ∫ ω, ⟪y ω, ((W ω : Matrix (Fin p) (Fin p) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P =
      (((m : ℝ) - p + 1) / p)⁻¹ *
        (((m : ℝ) - p + 1) * ((p : ℝ) + ⟪δ, (S⁻¹).toEuclideanLin δ⟫) /
          ((p : ℝ) * ((m : ℝ) - p - 1))) := by
    rw [← hint, inv_mul_cancel_left₀ hdiv]
  rw [hkey]
  field_simp

end GaussianWishartRatio

/-! ### Checks and sharpness examples -/

section Checks

/-- Univariate check (`p = 1`): for a positive scalar variance `v`, `m * ⟪y, W⁻¹ y⟫` has the
noncentral `F(1, m; δ₀² / v)` law. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m) {v : ℝ}
    (hv : 0 < v) (δ : EuclideanSpace ℝ (Fin 1)) {y : Ω → EuclideanSpace ℝ (Fin 1)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)}
    (hy : HasLaw y (multivariateGaussian δ (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P)
    (hW : HasLaw W (wishartGramMeasure m (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P)
    (hyW : IndepFun y W P) :
    HasLaw (fun ω ↦ (m : ℝ) * ⟪y ω, ((W ω : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
      (noncentralFMeasure 1 m (Real.toNNReal (δ 0 ^ 2 / v))) P := by
  have hS : (v • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have h := hasLaw_noncentralF_inner_inv_wishartGram (p := 1) le_rfl hm hS δ hy hW hyW
  have hnc : ⟪δ, ((v • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹).toEuclideanLin δ⟫ = δ 0 ^ 2 / v := by
    rw [Matrix.inner_toEuclideanLin_smul_one_inv]
    simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.real_norm_sq_eq]
    simp
  simpa only [Nat.cast_one, sub_add_cancel, div_one, hnc] using h

/-- Numerical mean check: for `p = 2`, `m = 6` (`k = 5`), `S = 1`, and noncentrality `3`, the
expectation of `((m - p + 1) / p) * ⟪y, W⁻¹ y⟫` is `25 / 6`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {y : Ω → EuclideanSpace ℝ (Fin 2)}
    {W : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)}
    (hy : HasLaw y (multivariateGaussian (WithLp.toLp 2 ![Real.sqrt 3, 0]) 1) P)
    (hW : HasLaw W (wishartGramMeasure 6 1) P) (hyW : IndepFun y W P) :
    ∫ ω, ((6 : ℝ) - 2 + 1) / 2 *
        ⟪y ω, ((W ω : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin (y ω)⟫ ∂P = 25 / 6 := by
  have hlaw := hasLaw_noncentralF_inner_inv_wishartGram (p := 2) (m := 6) (by decide) (by decide)
    Matrix.PosDef.one (WithLp.toLp 2 ![Real.sqrt 3, 0]) hy hW hyW
  have hnc : ⟪WithLp.toLp 2 ![Real.sqrt 3, 0],
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin (WithLp.toLp 2 ![Real.sqrt 3, 0])⟫ = 3 := by
    rw [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hint := hlaw.integral_eq.trans
    (integral_id_noncentralFMeasure (by norm_num) (by norm_num) _)
  rw [hnc] at hint
  norm_num at hint ⊢
  exact hint

/-- Sharpness of `p ≤ m`: when `p = 2` and `m = 1`, the pushforward of the quadratic form is a
probability measure, whereas `noncentralFMeasure 2 0 0` is the zero measure. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 2 + 1) / 2 *
          ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 2 ((1 : ℝ) - 2 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
      ((1 : ℝ) - 2 + 1) / 2 *
        ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hprob : IsProbabilityMeasure (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 2 + 1) / 2 *
        ⟪z.fst, ((z.snd : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).toEuclideanLin z.fst⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [h, noncentralFMeasure_of_not_pos (by norm_num)] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Sharpness of `1 ≤ p`: when `p = 0` and `m = 1`, the pushforward is a probability measure while
`noncentralFMeasure 0 2 0` is the zero measure. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 0) (Fin 0) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 0 + 1) / 0 *
          ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 0 ((1 : ℝ) - 0 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 0) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) ↦
      ((1 : ℝ) - 0 + 1) / 0 *
        ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have hprob : IsProbabilityMeasure (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1).prod
      (wishartGramMeasure 1 (1 : Matrix (Fin 0) (Fin 0) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 0 + 1) / 0 *
        ⟪z.fst, ((z.snd : Matrix (Fin 0) (Fin 0) ℝ)⁻¹).toEuclideanLin z.fst⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  rw [h, noncentralFMeasure_of_not_pos (by norm_num)] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Sharpness of `S.PosDef`: when `p = m = 1` and `S = 0` (positive semidefinite but singular),
the statistic is identically `0` and puts mass `1` at `{0}`, whereas `noncentralFMeasure 1 1 0` is
atomless. -/
example :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 0).prod
        (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun z ↦ ((1 : ℝ) - 1 + 1) / 1 *
          ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) ≠
      noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0 := by
  intro h
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ×
      selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
      ((1 : ℝ) - 1 + 1) / 1 *
        ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) :=
    (measurable_const_mul _).comp measurable_inner_inv_toEuclideanLin
  have h0 : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 0).prod
      (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
      (fun z ↦ ((1 : ℝ) - 1 + 1) / 1 *
        ⟪z.fst, ((z.snd : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin z.fst⟫) {0} = 1 := by
    rw [Measure.map_apply hmeas (measurableSet_singleton 0), multivariateGaussian_zero_right]
    have hwish0 : wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac 0 := by
      rw [wishartGramMeasure_eq_map_sqrt 1 Matrix.PosSemidef.zero, CFC.sqrt_zero]
      have hzero : (Matrix.symmetricCongruenceLinearMap (0 : Matrix (Fin 1) (Fin 1) ℝ) :
          selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) →
            selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)) = fun _ ↦ 0 :=
        funext fun A ↦ Subtype.ext (by simp)
      rw [hzero, Measure.map_const]
      simp
    rw [hwish0, Measure.dirac_prod_dirac, Measure.dirac_apply_of_mem]
    simp
  rw [h, measure_singleton] at h0
  exact zero_ne_one h0

private theorem hasLaw_wishartGram_single_one :
    HasLaw (fun x : EuclideanSpace ℝ (Fin 1) ↦ wishartGram (fun _ : Fin 1 ↦ x))
      (wishartGramMeasure 1 1) (multivariateGaussian 0 1) := by
  have hWmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ wishartGram (fun _ : Fin 1 ↦ x)) :=
    measurable_wishartGram.comp (Measurable.of_eval fun _ ↦ measurable_id)
  refine ⟨hWmeas.aemeasurable, ?_⟩
  rw [wishartGramMeasure_eq_map_pi]
  conv_lhs =>
    rw [← (measurePreserving_funUnique (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Fin 1)).map_eq]
  rw [Measure.map_map hWmeas (MeasurableEquiv.measurable _)]
  congr 1
  funext f
  change wishartGram (fun _ : Fin 1 ↦ f 0) = wishartGram f
  congr 1
  funext i
  fin_cases i
  rfl

/-- Sharpness of independence: for `p = m = 1`, `S = 1`, `y ~ N(0, 1)`, and `W = y yᵀ ~ W(1, 1)`,
both marginal laws hold yet `⟪y, W⁻¹ y⟫ = 1` almost surely, so its law cannot equal the atomless
law `noncentralFMeasure 1 1 0`. -/
example :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1))) (y : EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (W : EuclideanSpace ℝ (Fin 1) → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)),
      HasLaw y (multivariateGaussian 0 1) P ∧
      HasLaw W (wishartGramMeasure 1 1) P ∧
      ¬ HasLaw (fun ω ↦ ((1 : ℝ) - 1 + 1) / 1 *
          ⟪y ω, ((W ω : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin (y ω)⟫)
        (noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0) P := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 1
  let W : EuclideanSpace ℝ (Fin 1) → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) :=
    fun x ↦ wishartGram (fun _ : Fin 1 ↦ x)
  refine ⟨P, id, W, ⟨aemeasurable_id, Measure.map_id⟩, hasLaw_wishartGram_single_one,
    fun hlaw ↦ ?_⟩
  have hne : ∀ᵐ x ∂P, x 0 ≠ 0 :=
    ae_eval_ne_multivariateGaussian Matrix.PosSemidef.one 0 (by simp) 0
  have h1 : ∀ᵐ x ∂P, ((1 : ℝ) - 1 + 1) / 1 *
      ⟪x, ((W x : Matrix (Fin 1) (Fin 1) ℝ)⁻¹).toEuclideanLin x⟫ = 1 :=
    hne.mono fun x hx ↦ by
      have hW0 : (W x : Matrix (Fin 1) (Fin 1) ℝ) = (x 0 ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [W, coe_wishartGram, Matrix.vecMulVec_apply, sq]
      rw [hW0, Matrix.inner_toEuclideanLin_smul_one_inv]
      simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.real_norm_sq_eq]
      simp [div_self (pow_ne_zero 2 hx)]
  have hne1_law : ∀ᵐ r ∂noncentralFMeasure 1 ((1 : ℝ) - 1 + 1) 0, r ≠ 1 := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬a ≠ 1} = {1} := by ext r; simp
    rw [hset, measure_singleton]
  have hfalse : ∀ᵐ _ ∂P, False := (h1.and (hlaw.ae hne1_law)).mono fun _ ⟨ha, hb⟩ ↦ hb ha
  exact absurd (ae_iff.1 hfalse) (by simp)

end Checks

end TauCeti

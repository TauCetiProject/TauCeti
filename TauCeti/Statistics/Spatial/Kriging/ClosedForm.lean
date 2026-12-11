/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Spatial.Kriging.Universal
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Universal and ordinary kriging in closed form

For a random field `Z_β(t) = f(t) ⬝ β + ε(t)` with known regressors `f : T → Fin p → ℝ`, an
unknown trend parameter `β` and a centred second-order residual field `ε`, write
`𝐅 = designMatrix f x`, `𝐊 = obsCov P ε x`, `𝐤 = crossCov P ε x x₀` and `k₀ = Var ε(x₀)`. When `𝐊`
is nonsingular and `𝐅` has full column rank, the kriging system of `TauCeti.isBLUP_iff` has an
explicit solution, given through the generalized least-squares estimate of `β`.

## Main definitions

* `TauCeti.glsMatrix K F`: the generalized least-squares matrix `(𝐅ᵀ𝐊⁻¹𝐅)⁻¹𝐅ᵀ𝐊⁻¹`, so that
  `glsMatrix K F *ᵥ 𝐳` is the generalized least-squares estimate `𝐛` from the data `𝐳`.

## Main results

* `TauCeti.glsMatrix_mul_eq_one`: `glsMatrix K F` is a left inverse of `F` whenever `𝐅ᵀ𝐊⁻¹𝐅` is
  invertible.
* `TauCeti.transpose_mul_inv_mul_glsMatrix`, `TauCeti.transpose_mulVec_inv_mulVec_gls_residual`:
  the GLS matrix satisfies the normal equations, and its residual is orthogonal to the design
  matrix with respect to `𝐊⁻¹`.
* `Matrix.PosDef.isUnit_det_transpose_mul_inv_mul`, `TauCeti.glsMatrix_mul_eq_one_of_posDef`:
  for positive definite `𝐊` and `𝐅` of full column rank, `𝐅ᵀ𝐊⁻¹𝐅` is nonsingular and
  `glsMatrix K F * F = 1`.
* `Matrix.IsSymm.inv_transpose_mul_mul`, `TauCeti.transpose_glsMatrix`: for symmetric `𝐊⁻¹`,
  `(𝐅ᵀ𝐊⁻¹𝐅)⁻¹` is symmetric and `(glsMatrix K F)ᵀ = 𝐊⁻¹𝐅(𝐅ᵀ𝐊⁻¹𝐅)⁻¹`.
* `TauCeti.isBLUP_universalKriging`: for nonsingular `𝐊` and `𝐅` of full column rank, the weights
  `𝐊⁻¹𝐤 + 𝐊⁻¹𝐅(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`, with `g = f(x₀) − 𝐅ᵀ𝐊⁻¹𝐤`, give the best linear unbiased predictor;
  it equals `f(x₀)ᵀ𝐛 + 𝐤ᵀ𝐊⁻¹(𝐙 − 𝐅𝐛)`, and its mean squared error is
  `k₀ − 𝐤ᵀ𝐊⁻¹𝐤 + gᵀ(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`.
* `TauCeti.isBLUP_ordinaryKriging`: for a constant mean (`p = 1`, `f ≡ 1`), at least one site
  and nonsingular `𝐊`, with `𝐞` the vector of ones, the weights
  `𝐊⁻¹𝐤 + ((1 − 𝐞ᵀ𝐊⁻¹𝐤)/(𝐞ᵀ𝐊⁻¹𝐞)) 𝐊⁻¹𝐞` give the best linear unbiased predictor; they sum to `1`,
  and its mean squared error is
  `k₀ − 𝐤ᵀ𝐊⁻¹𝐤 + (1 − 𝐞ᵀ𝐊⁻¹𝐤)²/(𝐞ᵀ𝐊⁻¹𝐞)`.

Here `⁻¹` is `Matrix.inv`, which is `0` for a singular matrix, so the closed forms assume
nonsingularity. The kriging theorems assume a finite measure, not necessarily nonzero; a
probability measure is the case of interest.

The definition of `glsMatrix` and the statement and proof of the universal kriging theorem
are adapted from `MSSS/Geostatistics/Kriging.lean` of B. Braams, `lean-MSSS`
(<https://github.com/bjbraams/lean-MSSS>) (`glsMatrix`, `isBLUP_universalKriging`).

## References

* M. L. Stein, *Interpolation of Spatial Data: Some Theory for Kriging*, Springer Series in
  Statistics, Springer, 1999, §1.5, (10)–(11), p. 8.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer Series in Statistics,
  Springer, 2010, Proposition 1.10, (1.36)–(1.37), p. 44.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, Theorem 2.4, (2.12)–(2.13), p. 31, and §2.10, (2.14)–(2.15), pp. 32–33.
* J.-P. Chilès, P. Delfiner, *Geostatistics: Modeling Spatial Uncertainty*, 2nd ed., Wiley,
  2012, (3.17)–(3.18), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

section GLS

variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- The **generalized least-squares matrix** `(𝐅ᵀ𝐊⁻¹𝐅)⁻¹𝐅ᵀ𝐊⁻¹` of a covariance matrix `𝐊` and a
design matrix `𝐅`: `glsMatrix K F *ᵥ 𝐳` is the generalized least-squares estimate of the trend
parameter from the data `𝐳`. Here `⁻¹` is `Matrix.inv`, which is `0` for a singular matrix. -/
noncomputable def glsMatrix (K : Matrix ι ι R) (F : Matrix ι κ R) : Matrix κ ι R :=
  (Fᵀ * K⁻¹ * F)⁻¹ * Fᵀ * K⁻¹

theorem glsMatrix_def (K : Matrix ι ι R) (F : Matrix ι κ R) :
    glsMatrix K F = (Fᵀ * K⁻¹ * F)⁻¹ * Fᵀ * K⁻¹ :=
  (rfl)

/-- The generalized least-squares matrix is a left inverse of the design matrix whenever
`𝐅ᵀ𝐊⁻¹𝐅` is invertible. -/
theorem glsMatrix_mul_eq_one {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) : glsMatrix K F * F = 1 := by
  rw [glsMatrix_def, Matrix.mul_assoc _ K⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ,
    nonsing_inv_mul _ h]

/-- The generalized least-squares matrix satisfies the matrix normal equations. -/
theorem transpose_mul_inv_mul_glsMatrix {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) :
    Fᵀ * K⁻¹ * F * glsMatrix K F = Fᵀ * K⁻¹ := by
  simp only [glsMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul]

/-- The GLS residual is orthogonal to the design matrix with respect to `K⁻¹`. -/
theorem transpose_mulVec_inv_mulVec_gls_residual {K : Matrix ι ι R} {F : Matrix ι κ R}
    (h : IsUnit (Fᵀ * K⁻¹ * F).det) (z : ι → R) :
    Fᵀ *ᵥ (K⁻¹ *ᵥ (z - F *ᵥ (glsMatrix K F *ᵥ z))) = 0 := by
  simp only [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    transpose_mul_inv_mul_glsMatrix h, sub_self]

omit [DecidableEq ι] in
/-- If `𝐀` is symmetric, then so is `(𝐅ᵀ𝐀𝐅)⁻¹`. -/
theorem _root_.Matrix.IsSymm.inv_transpose_mul_mul {A : Matrix ι ι R} (hA : A.IsSymm)
    (F : Matrix ι κ R) : ((Fᵀ * A * F)⁻¹).IsSymm := by
  simpa only [transpose_transpose] using (hA.mul_mul_transpose Fᵀ).inv

/-- For a symmetric `𝐊⁻¹`, the transpose of the generalized least-squares matrix is
`𝐊⁻¹𝐅(𝐅ᵀ𝐊⁻¹𝐅)⁻¹`. -/
theorem transpose_glsMatrix {K : Matrix ι ι R} (hK : K⁻¹.IsSymm) (F : Matrix ι κ R) :
    (glsMatrix K F)ᵀ = K⁻¹ * F * (Fᵀ * K⁻¹ * F)⁻¹ := by
  rw [glsMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hK.eq,
    (hK.inv_transpose_mul_mul F).eq]
  simp only [Matrix.mul_assoc]

/-- `𝐅ᵀ𝐊⁻¹𝐅` is nonsingular for a real positive definite `𝐊` and a matrix `𝐅` of full column
rank. -/
theorem _root_.Matrix.PosDef.isUnit_det_transpose_mul_inv_mul {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {F : Matrix ι κ ℝ} (hF : Function.Injective F.mulVec) : IsUnit (Fᵀ * K⁻¹ * F).det :=
  (isUnit_iff_isUnit_det _).1 (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hK.inv.conjTranspose_mul_mul_same hF).isUnit)

/-- For a real positive definite `𝐊` and a matrix `𝐅` of full column rank, the generalized
least-squares matrix is a left inverse of `𝐅`. -/
theorem glsMatrix_mul_eq_one_of_posDef {K : Matrix ι ι ℝ} (hK : K.PosDef) {F : Matrix ι κ ℝ}
    (hF : Function.Injective F.mulVec) : glsMatrix K F * F = 1 :=
  glsMatrix_mul_eq_one (hK.isUnit_det_transpose_mul_inv_mul hF)

end GLS

variable {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {p : ℕ}
  {P : Measure Ω} [IsFiniteMeasure P] {ε : T → Ω → ℝ} {f : T → Fin p → ℝ} (x : ι → T) (x₀ : T)

/-- **Universal kriging**: for a centred second-order residual field under a finite measure, a
nonsingular covariance matrix `𝐊` and a design matrix `𝐅` of full column rank, the weights
`w = 𝐊⁻¹𝐤 + 𝐊⁻¹𝐅(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`, with `g = f(x₀) − 𝐅ᵀ𝐊⁻¹𝐤`, give a best linear unbiased predictor;
for all data `𝐳` it equals `f(x₀)ᵀ𝐛 + 𝐤ᵀ𝐊⁻¹(𝐳 − 𝐅𝐛)`, with `𝐛 = glsMatrix K F *ᵥ 𝐳` the
generalized least-squares estimate; and its mean squared error is
`k₀ − 𝐤ᵀ𝐊⁻¹𝐤 + gᵀ(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g` at every `β`. -/
theorem isBLUP_universalKriging (hε : IsSecondOrderField ε P) (hc : ∀ t, P[ε t] = 0)
    (hK : IsUnit (obsCov P ε x).det) (hF : Function.Injective (designMatrix f x).mulVec) :
    let K := obsCov P ε x
    let F := designMatrix f x
    let k := crossCov P ε x x₀
    let g := f x₀ - Fᵀ *ᵥ (K⁻¹ *ᵥ k)
    let w := K⁻¹ *ᵥ k + K⁻¹ *ᵥ (F *ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g))
    IsBLUP P ε f x x₀ w ∧
      (∀ z : ι → ℝ, w ⬝ᵥ z = f x₀ ⬝ᵥ (glsMatrix K F *ᵥ z) +
        k ⬝ᵥ (K⁻¹ *ᵥ (z - F *ᵥ (glsMatrix K F *ᵥ z)))) ∧
      ∀ β, ukMSE P ε f x x₀ β 0 w =
        Var[ε x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) + g ⬝ᵥ ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g) := by
  intro K F k g w
  have hK' : IsUnit K.det := hK
  have hKpos : K.PosDef := posDef_obsCov_of_isUnit_det hε x hK
  have hB : IsUnit (Fᵀ * K⁻¹ * F).det := hKpos.isUnit_det_transpose_mul_inv_mul hF
  have hKs : K⁻¹.IsSymm := hKpos.inv.isHermitian.isSymm
  -- `w` solves the kriging system with the multiplier `−(𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`
  have hKw : K *ᵥ w + F *ᵥ (-((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g)) = k := by
    simp only [w, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hK',
      Matrix.one_mul, one_mulVec, mulVec_neg]
    abel
  have hw : Fᵀ *ᵥ w = f x₀ := by
    simp only [w, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hB,
      one_mulVec, g]
    abel
  refine ⟨isBLUP_of_krigingSystem x x₀ hε hc hKw hw, fun z ↦ ?_, fun β ↦ ?_⟩
  · -- `w = Gᵀ f(x₀) + (𝐊⁻¹(1 − 𝐅G))ᵀ 𝐤` with `G = glsMatrix K F`
    have hwG : w = (glsMatrix K F)ᵀ *ᵥ f x₀ + (K⁻¹ * (1 - F * glsMatrix K F))ᵀ *ᵥ k := by
      simp only [transpose_mul, transpose_sub, transpose_one, hKs.eq, transpose_glsMatrix hKs,
        w, g, Matrix.sub_mul, Matrix.one_mul, mulVec_sub, sub_mulVec, mulVec_mulVec,
        Matrix.mul_assoc]
      abel
    rw [dotProduct_comm w, hwG, dotProduct_add, dotProduct_transpose_mulVec,
      dotProduct_transpose_mulVec]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
  · -- `wᵀ𝐤 = 𝐤ᵀ𝐊⁻¹𝐤 + qᵀ𝐅ᵀ𝐊⁻¹𝐤` with `q = (𝐅ᵀ𝐊⁻¹𝐅)⁻¹g`
    have hwk : w ⬝ᵥ k = k ⬝ᵥ (K⁻¹ *ᵥ k) +
        ((Fᵀ * K⁻¹ * F)⁻¹ *ᵥ g) ⬝ᵥ (Fᵀ *ᵥ (K⁻¹ *ᵥ k)) := by
      rw [add_dotProduct, dotProduct_comm _ k, dotProduct_comm _ k,
        hKs.dotProduct_mulVec_comm (x := k) (y := F *ᵥ _), dotProduct_transpose_mulVec,
        dotProduct_comm (F *ᵥ _)]
    rw [ukMSE_eq_of_krigingSystem x x₀ hε hc hKw hw β, hwk, dotProduct_comm g, neg_dotProduct]
    simp only [g, dotProduct_sub]
    ring

/-- **Ordinary kriging**: for a constant unknown mean (`p = 1`, `f ≡ 1`), a centred
second-order residual field under a finite measure, at least one site and a nonsingular
covariance matrix `𝐊`, with `𝐞` the vector of ones, the weights
`w = 𝐊⁻¹𝐤 + ((1 − 𝐞ᵀ𝐊⁻¹𝐤)/(𝐞ᵀ𝐊⁻¹𝐞)) 𝐊⁻¹𝐞` give a best linear unbiased predictor; they sum to `1`,
and its mean squared error is
`k₀ − 𝐤ᵀ𝐊⁻¹𝐤 + (1 − 𝐞ᵀ𝐊⁻¹𝐤)²/(𝐞ᵀ𝐊⁻¹𝐞)` at every `β`. -/
theorem isBLUP_ordinaryKriging [Nonempty ι] (hε : IsSecondOrderField ε P)
    (hc : ∀ t, P[ε t] = 0) (hK : IsUnit (obsCov P ε x).det) :
    let K := obsCov P ε x
    let k := crossCov P ε x x₀
    let one : ι → ℝ := fun _ ↦ 1
    let w := K⁻¹ *ᵥ k + ((1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one))) • (K⁻¹ *ᵥ one)
    IsBLUP P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ w ∧ ∑ i, w i = 1 ∧
      ∀ β, ukMSE P ε (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x x₀ β 0 w =
        Var[ε x₀; P] - k ⬝ᵥ (K⁻¹ *ᵥ k) +
          (1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) ^ 2 / (one ⬝ᵥ (K⁻¹ *ᵥ one)) := by
  intro K k one w
  have hK' : IsUnit K.det := hK
  have hKpos : K.PosDef := posDef_obsCov_of_isUnit_det hε x hK
  have hKs : K⁻¹.IsSymm := hKpos.inv.isHermitian.isSymm
  -- `𝐞ᵀ𝐊⁻¹𝐞 > 0`, since `𝐊⁻¹` is positive definite and `𝐞 ≠ 0`
  have hs : 0 < one ⬝ᵥ (K⁻¹ *ᵥ one) := by
    simpa only [star_trivial] using hKpos.inv.dotProduct_mulVec_pos
      (x := one) fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary ι))
  have hsum : one ⬝ᵥ w = 1 := by
    simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  have hKw : K *ᵥ w + designMatrix (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x *ᵥ
      (fun _ ↦ -((1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one)))) = k := by
    simp only [w, mulVec_add, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hK', one_mulVec,
      designMatrix_mulVec]
    ext i
    simp only [dotProduct, one_mul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, mul_neg,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, one_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_one, add_neg_cancel_right, one]
  -- `one` is the constant vector `1`, so `one ⬝ᵥ w` is the sum of the weights
  have hsum' : ∑ i, w i = 1 := (one_dotProduct w).symm.trans hsum
  have hw : (designMatrix (fun (_ : T) (_ : Fin 1) ↦ (1 : ℝ)) x)ᵀ *ᵥ w = fun _ ↦ 1 := by
    rw [transpose_designMatrix_mulVec]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, hsum']
  refine ⟨isBLUP_of_krigingSystem x x₀ hε hc hKw hw, hsum', fun β ↦ ?_⟩
  -- `wᵀ𝐤 = 𝐤ᵀ𝐊⁻¹𝐤 + a 𝐞ᵀ𝐊⁻¹𝐤` with `a = (1 − 𝐞ᵀ𝐊⁻¹𝐤)/(𝐞ᵀ𝐊⁻¹𝐞)`
  have hwk : w ⬝ᵥ k = k ⬝ᵥ (K⁻¹ *ᵥ k) + (1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) /
      (one ⬝ᵥ (K⁻¹ *ᵥ one)) * (one ⬝ᵥ (K⁻¹ *ᵥ k)) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm _ k, dotProduct_comm _ k,
      hKs.dotProduct_mulVec_comm (x := k) (y := one)]
  have hμ : (fun _ : Fin 1 ↦ -((1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one)))) ⬝ᵥ
      (fun _ ↦ (1 : ℝ)) = -((1 - one ⬝ᵥ (K⁻¹ *ᵥ k)) / (one ⬝ᵥ (K⁻¹ *ᵥ one))) := by
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, mul_one,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, one_smul]
  rw [ukMSE_eq_of_krigingSystem x x₀ hε hc hKw hw β, hwk, hμ]
  field_simp
  ring

end TauCeti

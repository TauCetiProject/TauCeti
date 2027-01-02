/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Statistics.LinearModel.WilksLambda
public import TauCeti.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.Matrix.LogDet.Likelihood
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The multivariate Gaussian likelihood ratio and Wilks' Λ

For a sample `Y : ι → EuclideanSpace ℝ (Fin p)` of `N = Fintype.card ι` rows of `p` real
responses and a subspace `L` of the observation space `EuclideanSpace ℝ ι`, the multivariate
Gaussian linear model `gaussianModel L` consists of all pairs `(M, C)` whose mean columns lie
in `L` and whose covariance matrix `C` is positive definite. The Gaussian likelihood
`sampleLikelihood M C Y` is the product over `r : ι` of the densities of `N(M r, C)` at `Y r`.

Rewriting the sum of quadratic forms via `TauCeti.Probability.trace_mul_coe_wishartGram`, the
exponent is `-tr (C⁻¹ * wishartGram (Y - M)) / 2`. For any `M` with columns in `L`, orthogonal
projection splits `wishartGram (Y - M)` into `projectedSSCP Lᗮ Y` plus the positive semidefinite
Gram sum of the columnwise differences `projectedMean L Y - M`. For fixed positive semidefinite
`C`, the likelihood is maximized at the fitted mean `projectedMean L Y`. By the log-determinant
trace inequality, when the error matrix `E = projectedSSCP Lᗮ Y` is positive definite the
likelihood attains its greatest value
`((2π)ᵖ det (N⁻¹ • E))^(-N/2) exp (-Np/2)` at `(projectedMean L Y, N⁻¹ • E)`.

For nested subspaces `L₀ ≤ L` with `E = projectedSSCP Lᗮ Y` positive definite and hypothesis
matrix `H = projectedSSCP (L ⊓ L₀ᗮ) Y`, the identity `E + H = projectedSSCP L₀ᗮ Y`
(`TauCeti.projectedSSCP_orthogonal_add_projectedSSCP_inf`) makes `E + H` positive definite too,
and the ratio of the maximum likelihood under `L₀` to the maximum likelihood under `L` is
`(Matrix.wilksLambda E H) ^ (N / 2)`.

## Main definitions

* `TauCeti.sampleLikelihood`: the Gaussian likelihood of mean rows `M` and covariance `C` at `Y`.
* `Submodule.gaussianModel`: pairs `(M, C)` with mean columns in `L` and `C.PosDef`.
* `Submodule.projectedMean`: the fitted means from projecting each column of `Y` onto `L`.

## Main statements

* `TauCeti.sampleLikelihood_eq` and `TauCeti.sampleLikelihood_eq_rpow`: the trace form of the
  Gaussian likelihood using `TauCeti.Probability.wishartGram`.
* `TauCeti.wishartGram_sub_eq_projectedSSCP_add`: orthogonal decomposition of the residual Gram
  sum for mean columns in `L`.
* `TauCeti.sampleLikelihood_le_sampleLikelihood_projectedMean`: maximization over the mean for
  fixed positive semidefinite `C`.
* `TauCeti.projectedMean_mem_gaussianModel` and `TauCeti.sampleLikelihood_projectedMean_mle`:
  the fitted parameters belong to the model and attain the closed form below.
* `TauCeti.isGreatest_sampleLikelihood`: the exact maximum of `sampleLikelihood` over
  `gaussianModel L` when `projectedSSCP Lᗮ Y` is positive definite.
* `TauCeti.exists_isGreatest_sampleLikelihood_div_eq`: for `L₀ ≤ L` and positive definite error
  matrix `E`, the ratio of the maximum likelihoods equals `wilksLambda E H ^ (N / 2)`.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015,
  http://istics.net/pdfs/multivariate.pdf: Lemma 9.1 (pp. 163, 168) and (9.49) (p. 169).
-/

public section

noncomputable section

open Submodule
open scoped Matrix RealInnerProductSpace

section

open TauCeti

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-! ### Definitions -/

namespace TauCeti

/-- The Gaussian likelihood of the mean rows `M` and the covariance `C` at the sample `Y`,
the product over `r` of `((2π)ᵖ det C)^(-1/2) exp (-⟪Yᵣ - Mᵣ, C⁻¹ (Yᵣ - Mᵣ)⟫ / 2)`. -/
def sampleLikelihood (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∏ r, Probability.multivariateGaussianPDFReal (M r) C (Y r)

/-- The likelihood is the product of the row densities. -/
theorem sampleLikelihood_eq_prod (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y = ∏ r, Probability.multivariateGaussianPDFReal (M r) C (Y r) := (rfl)

/-- The likelihood written with the square-root normalization for each row. -/
theorem sampleLikelihood_def (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y = ∏ r, (√((2 * Real.pi) ^ p * C.det))⁻¹ *
      Real.exp (-⟪Y r - M r, (C⁻¹).toEuclideanLin (Y r - M r)⟫ / 2) := by
  rw [sampleLikelihood_eq_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ p), mul_inv,
    Real.inv_sqrt_eq_rpow, Real.inv_sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring_nf

end TauCeti

namespace Submodule

/-- The Gaussian model with mean columns in the subspace `L` and a positive definite
covariance. -/
def gaussianModel (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Set ((ι → EuclideanSpace ℝ (Fin p)) × Matrix (Fin p) (Fin p) ℝ) :=
  {θ | (∀ j, (WithLp.toLp 2 fun r ↦ θ.1 r j) ∈ L) ∧ θ.2.PosDef}

omit [Fintype ι] in
/-- A parameter belongs to the model exactly when all mean columns belong to `L` and its
covariance is positive definite. -/
@[simp]
theorem mem_gaussianModel_iff {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    {θ : (ι → EuclideanSpace ℝ (Fin p)) × Matrix (Fin p) (Fin p) ℝ} :
    θ ∈ gaussianModel L ↔ (∀ j, (WithLp.toLp 2 fun r ↦ θ.1 r j) ∈ L) ∧ θ.2.PosDef := Iff.rfl

/-- The fitted mean rows obtained by orthogonally projecting each column of `Y` onto `L`. -/
def projectedMean (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (r : ι) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ L.starProjection (WithLp.toLp 2 fun s ↦ Y s j) r

/-- Entry `(r,j)` of the fitted mean is entry `r` of the projected column `j`. -/
@[simp]
theorem projectedMean_apply (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (r : ι) (j : Fin p) :
    projectedMean L Y r j = L.starProjection (WithLp.toLp 2 fun s ↦ Y s j) r := (rfl)

/-- The fitted column is the orthogonal projection of the sample column onto `L`. -/
theorem projectedMean_col (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (WithLp.toLp 2 fun r ↦ projectedMean L Y r j) =
      L.starProjection (WithLp.toLp 2 fun s ↦ Y s j) := (rfl)

/-- Every column of `projectedMean L Y` belongs to `L`. -/
theorem projectedMean_col_mem (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (WithLp.toLp 2 fun r ↦ projectedMean L Y r j) ∈ L := by
  rw [projectedMean_col]
  exact L.starProjection_apply_mem _

end Submodule

namespace TauCeti

/-! ### Basic likelihood identities -/

/-- The Gaussian likelihood has normalizing factor `(√((2π)ᵖ det C))⁻ᴺ` and exponent
`-tr (C⁻¹ * wishartGram (Y - M)) / 2`. -/
theorem sampleLikelihood_eq (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y =
      (√((2 * Real.pi) ^ p * C.det))⁻¹ ^ Fintype.card ι *
        Real.exp (-(C⁻¹ * (Probability.wishartGram fun r ↦ Y r - M r :
          Matrix (Fin p) (Fin p) ℝ)).trace / 2) := by
  rw [sampleLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib,
    ← Probability.trace_mul_coe_wishartGram C⁻¹ (fun r ↦ Y r - M r)]

/-- When `0 ≤ C.det`, the normalizing prefactor in `sampleLikelihood` simplifies to a real power
`((2π)ᵖ det C)^(-N/2)`. -/
theorem sampleLikelihood_eq_rpow (M : ι → EuclideanSpace ℝ (Fin p))
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : 0 ≤ C.det) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y =
      ((2 * Real.pi) ^ p * C.det) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-(C⁻¹ * (Probability.wishartGram fun r ↦ Y r - M r :
          Matrix (Fin p) (Fin p) ℝ)).trace / 2) := by
  rw [sampleLikelihood_eq]
  congr 1
  have ha : 0 ≤ (2 * Real.pi) ^ p * C.det := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha, ← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  ring

/-- In dimension zero every Gaussian likelihood equals `1`. -/
@[simp]
theorem sampleLikelihood_fin_zero (M : ι → EuclideanSpace ℝ (Fin 0))
    (C : Matrix (Fin 0) (Fin 0) ℝ) (Y : ι → EuclideanSpace ℝ (Fin 0)) :
    sampleLikelihood M C Y = 1 := by
  simp [sampleLikelihood]

/-! ### Profile maximization over the mean -/

/-- For any mean `M` whose columns lie in `L`, the residual Gram sum splits orthogonally into
`projectedSSCP Lᗮ Y` and the Gram sum of `projectedMean L Y - M`. -/
theorem wishartGram_sub_eq_projectedSSCP_add {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    {M : ι → EuclideanSpace ℝ (Fin p)} (hM : ∀ j, (WithLp.toLp 2 fun r ↦ M r j) ∈ L)
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    Probability.wishartGram (fun r ↦ Y r - M r) =
      projectedSSCP Lᗮ Y + Probability.wishartGram fun r ↦ projectedMean L Y r - M r := by
  have hcol : (fun j ↦ WithLp.toLp 2 fun r ↦ (Y r - M r) j) =
      (fun j ↦ Lᗮ.starProjection (WithLp.toLp 2 fun r ↦ Y r j)) +
        fun j ↦ WithLp.toLp 2 fun r ↦ (projectedMean L Y r - M r) j := by
    ext j r
    have hproj := congrArg (fun v : EuclideanSpace ℝ ι ↦ v r)
      (L.starProjection_add_starProjection_orthogonal (WithLp.toLp 2 fun s ↦ Y s j))
    simp only [Pi.add_apply, PiLp.add_apply, PiLp.sub_apply, projectedMean_apply] at hproj ⊢
    linarith
  refine Subtype.ext ?_
  rw [Submodule.coe_add, Probability.coe_wishartGram_eq_gram, coe_projectedSSCP,
    Probability.coe_wishartGram_eq_gram, hcol]
  refine Matrix.gram_add_of_inner_eq_zero fun j k ↦ ?_
  have hmem : (WithLp.toLp 2 fun r ↦ (projectedMean L Y r - M r) k) ∈ L := by
    convert L.sub_mem (projectedMean_col_mem L Y k) (hM k) using 1
    ext r
    simp only [PiLp.sub_apply]
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal L _).1 (Lᗮ.starProjection_apply_mem _) _ hmem

end TauCeti

namespace Submodule

/-- The residual Gram sum about the fitted mean `projectedMean L Y` is `projectedSSCP Lᗮ Y`. -/
@[simp]
theorem wishartGram_sub_projectedMean (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    Probability.wishartGram (fun r ↦ Y r - projectedMean L Y r) = projectedSSCP Lᗮ Y := by
  rw [wishartGram_sub_eq_projectedSSCP_add (projectedMean_col_mem L Y) Y]
  suffices Probability.wishartGram (fun r ↦ projectedMean L Y r - projectedMean L Y r) = 0 by
    rw [this, add_zero]
  refine Subtype.ext ?_
  simp [Probability.coe_wishartGram]

/-- The Gaussian likelihood evaluated at the fitted mean `projectedMean L Y`. -/
theorem sampleLikelihood_projectedMean (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (C : Matrix (Fin p) (Fin p) ℝ) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood (projectedMean L Y) C Y =
      (√((2 * Real.pi) ^ p * C.det))⁻¹ ^ Fintype.card ι *
        Real.exp (-(C⁻¹ * (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)).trace / 2) := by
  rw [sampleLikelihood_eq, wishartGram_sub_projectedMean]

end Submodule

namespace TauCeti

/-- For a fixed positive semidefinite covariance `C`, the Gaussian likelihood over all means with
columns in `L` is maximized at the fitted mean `projectedMean L Y`. -/
theorem sampleLikelihood_le_sampleLikelihood_projectedMean {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    {M : ι → EuclideanSpace ℝ (Fin p)} (hM : ∀ j, (WithLp.toLp 2 fun r ↦ M r j) ∈ L)
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosSemidef) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y ≤ sampleLikelihood (projectedMean L Y) C Y := by
  rw [sampleLikelihood_eq, sampleLikelihood_projectedMean,
    wishartGram_sub_eq_projectedSSCP_add hM Y, Submodule.coe_add, Matrix.mul_add, Matrix.trace_add]
  have htr : 0 ≤ (C⁻¹ * (Probability.wishartGram fun r ↦ projectedMean L Y r - M r :
      Matrix (Fin p) (Fin p) ℝ)).trace :=
    by
      simpa using hC.inv.trace_transpose_mul_mul_mul_nonneg
        (Probability.posSemidef_coe_wishartGram (fun r ↦ projectedMean L Y r - M r)) 1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ?_
  positivity

/-! ### Maximization over the covariance -/

/-- If `0 < p` and `projectedSSCP K Y` is positive definite, then the observation index type `ι`
is nonempty, so `0 < Fintype.card ι`. -/
private theorem card_pos_of_posDef_projectedSSCP (hp : 0 < p)
    {K : Submodule ℝ (EuclideanSpace ℝ ι)} {Y : ι → EuclideanSpace ℝ (Fin p)}
    (hE : (projectedSSCP K Y : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    0 < Fintype.card ι := by
  rw [coe_projectedSSCP] at hE
  apply hp.trans_le
  simpa only [Fintype.card_fin, finrank_euclideanSpace] using
    (Matrix.linearIndependent_of_posDef_gram hE).fintype_card_le_finrank

/-- The projected mean and estimated covariance belong to the Gaussian model. -/
theorem projectedMean_mem_gaussianModel {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    (Y : ι → EuclideanSpace ℝ (Fin p))
    (hE : (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (projectedMean L Y, (Fintype.card ι : ℝ)⁻¹ •
      (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)) ∈ gaussianModel L := by
  refine mem_gaussianModel_iff.2 ⟨L.projectedMean_col_mem Y, ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · suffices ∀ A : Matrix (Fin 0) (Fin 0) ℝ, A.PosDef from this _
    intro A
    rw [Subsingleton.elim A 1]
    exact Matrix.PosDef.one
  exact hE.smul (inv_pos.2 (Nat.cast_pos.2 (card_pos_of_posDef_projectedSSCP hp hE)))

/-- The likelihood at the projected mean and scaled residual `N⁻¹ • E`, even when the
latter is singular. -/
theorem sampleLikelihood_projectedMean_mle (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood (projectedMean L Y)
        ((Fintype.card ι : ℝ)⁻¹ • (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)) Y =
      (((2 * Real.pi) ^ p *
          ((Fintype.card ι : ℝ)⁻¹ • (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)).det) ^
          (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-((Fintype.card ι : ℝ) * p) / 2)) := by
  set E : Matrix (Fin p) (Fin p) ℝ := (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)
  set S : Matrix (Fin p) (Fin p) ℝ := (Fintype.card ι : ℝ)⁻¹ • E
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    simp [sampleLikelihood_eq_prod]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h
  by_cases hd : S.det = 0
  · rw [sampleLikelihood_eq_rpow _ hd.ge, hd, mul_zero, Real.zero_rpow (by linarith)]
    simp
  have hS : S.PosDef := by
    have hS' : S.PosSemidef := (Lᗮ.posSemidef_coe_projectedSSCP Y).smul (by positivity)
    exact hS'.posDef_iff_det_ne_zero.2 hd
  have htr : (S⁻¹ * E).trace = (Fintype.card ι : ℝ) * p := by
    have hES : E = (Fintype.card ι : ℝ) • S := by
      rw [smul_inv_smul₀ hN.ne']
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.2 hS.det_pos.ne')
    rw [hES, Matrix.mul_smul, hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
  rw [sampleLikelihood_eq_rpow _ hS.det_pos.le, wishartGram_sub_projectedMean, htr]

/-- For a subspace `L` and a sample `Y` whose error matrix `E = projectedSSCP Lᗮ Y` is positive
definite, the Gaussian likelihood attains its greatest value on `gaussianModel L`, equal to
`((2π)ᵖ det (N⁻¹ • E))^(-N/2) exp (-Np/2)`, at `(projectedMean L Y, N⁻¹ • E)`. -/
theorem isGreatest_sampleLikelihood {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    (Y : ι → EuclideanSpace ℝ (Fin p))
    (hE : (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel L)
      (((2 * Real.pi) ^ p *
          ((Fintype.card ι : ℝ)⁻¹ • (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)).det) ^
          (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (-((Fintype.card ι : ℝ) * p) / 2)) := by
  have hmem := projectedMean_mem_gaussianModel Y hE
  have hS := (mem_gaussianModel_iff.1 hmem).2
  refine ⟨⟨_, hmem, sampleLikelihood_projectedMean_mle L Y⟩, ?_⟩
  rintro _ ⟨⟨M, C⟩, hθ, rfl⟩
  obtain ⟨hM, hC⟩ := mem_gaussianModel_iff.1 hθ
  dsimp only at hM hC hS ⊢
  refine (sampleLikelihood_le_sampleLikelihood_projectedMean hM hC.posSemidef Y).trans ?_
  rw [sampleLikelihood_eq_rpow _ hC.det_pos.le, wishartGram_sub_projectedMean,
    Real.mul_rpow (by positivity) hC.det_pos.le, Real.mul_rpow (by positivity) hS.det_pos.le,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Fintype.card_fin] using
    hE.det_rpow_mul_exp_trace_le hC.posSemidef (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))

/-- The likelihood ratio. For subspaces `L₀ ≤ L` and a sample whose error matrix
`E = projectedSSCP Lᗮ Y` is positive definite, the likelihood attains its maximum over each of the
two Gaussian models, and the maximum under `L₀` divided by the maximum under `L` is `Λ ^ (N / 2)`,
with `Λ = wilksLambda E H`, `H = projectedSSCP (L ⊓ L₀ᗮ) Y` and `N` the number of rows. -/
theorem exists_isGreatest_sampleLikelihood_div_eq {L₀ L : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hL : L₀ ≤ L) (Y : ι → EuclideanSpace ℝ (Fin p))
    (hE : (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∃ ℓ₀ ℓ : ℝ,
      IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel L) ℓ ∧
      IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel L₀) ℓ₀ ∧
      ℓ₀ / ℓ = Matrix.wilksLambda (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)
        (projectedSSCP (L ⊓ L₀ᗮ) Y) ^ ((Fintype.card ι : ℝ) / 2) := by
  set E : Matrix (Fin p) (Fin p) ℝ := (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)
  set H : Matrix (Fin p) (Fin p) ℝ := (projectedSSCP (L ⊓ L₀ᗮ) Y : Matrix (Fin p) (Fin p) ℝ)
  set E₀ : Matrix (Fin p) (Fin p) ℝ := (projectedSSCP L₀ᗮ Y : Matrix (Fin p) (Fin p) ℝ)
  have hadd : E + H = E₀ :=
    congrArg Subtype.val (projectedSSCP_orthogonal_add_projectedSSCP_inf hL Y)
  have hE₀ : E₀.PosDef := hadd ▸ hE.add_posSemidef (posSemidef_coe_projectedSSCP (L ⊓ L₀ᗮ) Y)
  refine ⟨_, _, isGreatest_sampleLikelihood Y hE, isGreatest_sampleLikelihood Y hE₀, ?_⟩
  rw [mul_div_mul_right _ _ (Real.exp_ne_zero _)]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Matrix.wilksLambda_def]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (card_pos_of_posDef_projectedSSCP hp hE)
  set c : ℝ := (2 * Real.pi) ^ p * ((Fintype.card ι : ℝ)⁻¹) ^ p
  have hc : 0 < c := by positivity
  have hdet (A : Matrix (Fin p) (Fin p) ℝ) :
      (2 * Real.pi) ^ p * ((Fintype.card ι : ℝ)⁻¹ • A).det = c * A.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    ring
  have hratio : (c * E₀.det) ^ (-(Fintype.card ι : ℝ) / 2) /
      (c * E.det) ^ (-(Fintype.card ι : ℝ) / 2) =
        (E.det / E₀.det) ^ ((Fintype.card ι : ℝ) / 2) := by
    rw [← Real.div_rpow (mul_nonneg hc.le hE₀.det_pos.le) (mul_nonneg hc.le hE.det_pos.le),
      mul_div_mul_left _ _ hc.ne', neg_div, Real.rpow_neg_eq_inv_rpow, inv_div]
  rw [hdet E₀, hdet E, hratio, ← hadd, Matrix.wilksLambda_def]

/-! ### Sharpness and concrete checks -/

/-- If the response column can be fitted exactly and the sample is nonempty, then the
univariate Gaussian likelihood has no maximum. -/
theorem not_exists_isGreatest_sampleLikelihood [Nonempty ι] {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    {Y : ι → EuclideanSpace ℝ (Fin 1)} (hY : ∀ j, (WithLp.toLp 2 fun r ↦ Y r j) ∈ L) :
    ¬ ∃ ℓ : ℝ, IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel L) ℓ := by
  rintro ⟨ℓ, _, hmax⟩
  set t : ℝ := max ℓ 0 + 1
  have ht : 0 < t := by positivity
  set c : ℝ := (2 * Real.pi * t ^ 2)⁻¹
  have hc : 0 < c := by positivity
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ c
  have hC : C.PosDef := Matrix.posDef_diagonal_iff.2 fun _ ↦ hc
  have hmem : (Y, C) ∈ gaussianModel L := mem_gaussianModel_iff.2 ⟨hY, hC⟩
  have hval : sampleLikelihood Y C Y = t ^ Fintype.card ι := by
    have hdet : C.det = c := by simp [C]
    simp only [sampleLikelihood_def, pow_one, hdet, sub_self, inner_zero_left, neg_zero,
      zero_div, Real.exp_zero, mul_one, c, Finset.prod_const, Finset.card_univ]
    have hmul : 2 * Real.pi * (2 * Real.pi * t ^ 2)⁻¹ = (t ^ 2)⁻¹ := by
      field_simp
    rw [hmul, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_inv]
  have hle : t ^ Fintype.card ι ≤ ℓ := hval ▸ hmax ⟨(Y, C), hmem, rfl⟩
  have ht' : 1 ≤ t := by simp [t]
  have := (le_self_pow₀ ht' (Fintype.card_ne_zero (α := ι))).trans hle
  linarith [le_max_left ℓ 0]

end TauCeti

end

namespace TauCeti

/-- When the error matrix is singular (`E = 0`), the likelihood on `gaussianModel ⊥` is unbounded
as `C → 0`, so no greatest value exists. -/
example :
    ¬ ∃ ℓ : ℝ, IsGreatest
      ((fun θ ↦ sampleLikelihood θ.1 θ.2 (0 : Fin 1 → EuclideanSpace ℝ (Fin 1))) ''
        gaussianModel ⊥) ℓ := by
  apply not_exists_isGreatest_sampleLikelihood
  intro j
  rw [Submodule.mem_bot]
  ext
  simp

/-- Without `L₀ ≤ L`, the error matrix `E = projectedSSCP Lᗮ Y` can be positive definite while
`gaussianModel L₀` has no greatest likelihood (`L = ⊥`, `L₀ = ⊤`, `Y = ![!₂[1]]`). -/
example :
    let Y : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1]]
    (projectedSSCP (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))ᗮ Y :
      Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    ¬ ∃ ℓ₀ : ℝ, IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel ⊤) ℓ₀ := by
  intro Y
  refine ⟨?_, ?_⟩
  · have hEeq : (projectedSSCP (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))ᗮ Y :
        Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [Y]
    exact hEeq ▸ Matrix.posDef_diagonal_iff.2 fun _ ↦ by positivity
  · exact not_exists_isGreatest_sampleLikelihood fun _ ↦ Submodule.mem_top

/-- Concrete check (`p = 1`, `N = 2`, `Y = (0, 2)`, `L` the constant vectors, `L₀ = ⊥`):
`E = 2`, `H = 2`, `Λ = 1 / 2`, and the ratio of maximum likelihoods is `1 / 2`. -/
example :
    let Y : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2]]
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ℝ ∙ (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))
    ∃ ℓ₀ ℓ : ℝ,
      IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel L) ℓ ∧
      IsGreatest ((fun θ ↦ sampleLikelihood θ.1 θ.2 Y) '' gaussianModel ⊥) ℓ₀ ∧
      ℓ₀ / ℓ = 1 / 2 := by
  intro Y L
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have hu : u ∈ L := Submodule.mem_span_singleton_self u
  have hv : v ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [v, PiLp.inner_apply, Fin.sum_univ_two]
  have hcol : (WithLp.toLp 2 fun r ↦ Y r 0) = u + v := by
    ext r
    fin_cases r
    · simp [Y, u, v]
    · simp [Y, u, v]; norm_num
  have hpL : L.starProjection (WithLp.toLp 2 fun r ↦ Y r 0) = u := by
    rw [hcol, map_add, L.starProjection_eq_self_iff.2 hu,
      L.starProjection_apply_eq_zero_iff.2 hv, add_zero]
  have hEeq : (projectedSSCP Lᗮ Y : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ 2 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, coe_projectedSSCP, Matrix.gram_apply,
      Matrix.diagonal_apply_eq, Submodule.starProjection_orthogonal_val, hpL, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp [Y, u]
    norm_num
  have hHeq : (projectedSSCP (L ⊓ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))ᗮ) Y :
      Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal fun _ ↦ 2 := by
    ext i j
    have hinf : L ⊓ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))ᗮ = L := by simp
    rw [hinf, Fin.eq_zero i, Fin.eq_zero j, coe_projectedSSCP, Matrix.gram_apply,
      Matrix.diagonal_apply_eq, hpL, PiLp.inner_apply, Fin.sum_univ_two]
    simp [u]
    norm_num
  have hE : (projectedSSCP Lᗮ Y : Matrix (Fin 1) (Fin 1) ℝ).PosDef :=
    hEeq ▸ Matrix.posDef_diagonal_iff.2 fun _ ↦ by positivity
  obtain ⟨ℓ₀, ℓ, hℓ, hℓ₀, hratio⟩ := exists_isGreatest_sampleLikelihood_div_eq bot_le Y hE
  refine ⟨ℓ₀, ℓ, hℓ, hℓ₀, ?_⟩
  rw [hratio, hEeq, hHeq, Matrix.wilksLambda_def]
  norm_num [Matrix.det_fin_one]

end TauCeti

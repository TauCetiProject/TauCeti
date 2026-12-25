/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Statistics.LinearModel.WilksLambda

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Gram.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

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
Gram sum of the columnwise differences `projectedMean L Y - M`, so for each positive definite `C`
the likelihood is maximized at the fitted mean `projectedMean L Y`. Over positive definite `C`,
applying the exponential determinant-trace inequality to `CFC.sqrt S * C⁻¹ * CFC.sqrt S` with
`S = (N : ℝ)⁻¹ • E` shows that when the error matrix `E = projectedSSCP Lᗮ Y` is positive
definite, the likelihood attains its greatest value
`((2π)ᵖ det (N⁻¹ • E))^(-N/2) exp (-Np/2)` at `(projectedMean L Y, N⁻¹ • E)`.

For nested subspaces `L₀ ≤ L` with `E = projectedSSCP Lᗮ Y` positive definite and hypothesis
matrix `H = projectedSSCP (L ⊓ L₀ᗮ) Y`, the identity `E + H = projectedSSCP L₀ᗮ Y`
(`TauCeti.projectedSSCP_orthogonal_add_projectedSSCP_inf`) makes `E + H` positive definite too,
and the ratio of the maximum likelihood under `L₀` to the maximum likelihood under `L` is
`(Matrix.wilksLambda E H) ^ (N / 2)`.

## Main definitions

* `TauCeti.sampleLikelihood`: the Gaussian likelihood of mean rows `M` and covariance `C` at `Y`.
* `TauCeti.gaussianModel`: pairs `(M, C)` with mean columns in `L` and `C.PosDef`.
* `TauCeti.projectedMean`: the fitted mean rows obtained by projecting each column of `Y` onto `L`.

## Main statements

* `TauCeti.sampleLikelihood_eq` and `TauCeti.sampleLikelihood_eq_rpow`: the trace form of the
  Gaussian likelihood using `TauCeti.Probability.wishartGram`.
* `TauCeti.wishartGram_sub_eq_projectedSSCP_add`: orthogonal decomposition of the residual Gram
  sum for mean columns in `L`.
* `TauCeti.sampleLikelihood_le_projectedMean`: profile maximization over the mean `M` for fixed
  positive semidefinite `C`.
* `TauCeti.det_rpow_mul_exp_trace_le`: covariance maximization over positive semidefinite `C`.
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

namespace TauCeti

section

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- The Gaussian likelihood of the mean rows `M` and the covariance `C` at the sample `Y`,
the product over `r` of `((2π)ᵖ det C)^(-1/2) exp (-⟪Yᵣ - Mᵣ, C⁻¹ (Yᵣ - Mᵣ)⟫ / 2)`. -/
def sampleLikelihood (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∏ r, (√((2 * Real.pi) ^ p * C.det))⁻¹ *
    Real.exp (-⟪Y r - M r, (C⁻¹).toEuclideanLin (Y r - M r)⟫ / 2)

/-- The Gaussian model with mean columns in the subspace `L` and a positive definite
covariance. -/
def gaussianModel (L : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Set ((ι → EuclideanSpace ℝ (Fin p)) × Matrix (Fin p) (Fin p) ℝ) :=
  {θ | (∀ j, (WithLp.toLp 2 fun r ↦ θ.1 r j) ∈ L) ∧ θ.2.PosDef}

/-- The fitted mean rows obtained by orthogonally projecting each column of `Y` onto `L`. -/
def projectedMean (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (r : ι) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ L.starProjection (WithLp.toLp 2 fun s ↦ Y s j) r

/-! ### Basic likelihood identities -/

/-- The Gaussian likelihood in trace form, rewriting the sum of quadratic forms via
`TauCeti.Probability.trace_mul_coe_wishartGram`. -/
theorem sampleLikelihood_eq (M : ι → EuclideanSpace ℝ (Fin p)) (C : Matrix (Fin p) (Fin p) ℝ)
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y =
      (√((2 * Real.pi) ^ p * C.det))⁻¹ ^ Fintype.card ι *
        Real.exp (-(C⁻¹ * (Probability.wishartGram fun r ↦ Y r - M r :
          Matrix (Fin p) (Fin p) ℝ)).trace / 2) := by
  rw [sampleLikelihood, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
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
  have hzero (x : EuclideanSpace ℝ (Fin 0)) : x = 0 := Subsingleton.elim _ _
  simp [sampleLikelihood, hzero]

/-- The projected SSCP matrix is positive semidefinite. -/
theorem posSemidef_coe_projectedSSCP (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) :
    (projectedSSCP K Y : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by
  rw [coe_projectedSSCP]
  exact Matrix.posSemidef_gram ℝ _

/-! ### Profile maximization over the mean -/

/-- Every column of `projectedMean L Y` belongs to `L`. -/
theorem projectedMean_col_mem (L : Submodule ℝ (EuclideanSpace ℝ ι))
    (Y : ι → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (WithLp.toLp 2 fun r ↦ projectedMean L Y r j) ∈ L := by
  change L.starProjection (WithLp.toLp 2 fun s ↦ Y s j) ∈ L
  exact L.starProjection_apply_mem _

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
    simp only [Pi.add_apply, PiLp.add_apply, PiLp.sub_apply, projectedMean] at hproj ⊢
    linarith
  refine Subtype.ext ?_
  rw [Submodule.coe_add, Probability.coe_wishartGram_eq_gram, coe_projectedSSCP,
    Probability.coe_wishartGram_eq_gram, hcol]
  refine Matrix.gram_add_of_inner_eq_zero fun j k ↦ ?_
  have hmem : (WithLp.toLp 2 fun r ↦ (projectedMean L Y r - M r) k) ∈ L := by
    convert L.sub_mem (projectedMean_col_mem L Y k) (hM k) using 1
    ext r
    rfl
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal L _).1 (Lᗮ.starProjection_apply_mem _) _ hmem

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

/-- The trace of a product of two real positive semidefinite matrices is nonnegative. -/
private theorem trace_mul_nonneg_of_posSemidef {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  rw [Matrix.trace_mul_comm, ← hA.trace_sqrt_mul_mul_sqrt B]
  exact (hB.sqrt_mul_mul_sqrt A).trace_nonneg

/-- For a fixed positive semidefinite covariance `C`, the Gaussian likelihood over all means with
columns in `L` is maximized at the fitted mean `projectedMean L Y`. -/
theorem sampleLikelihood_le_projectedMean {L : Submodule ℝ (EuclideanSpace ℝ ι)}
    {M : ι → EuclideanSpace ℝ (Fin p)} (hM : ∀ j, (WithLp.toLp 2 fun r ↦ M r j) ∈ L)
    {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosSemidef) (Y : ι → EuclideanSpace ℝ (Fin p)) :
    sampleLikelihood M C Y ≤ sampleLikelihood (projectedMean L Y) C Y := by
  rw [sampleLikelihood_eq, sampleLikelihood_projectedMean,
    wishartGram_sub_eq_projectedSSCP_add hM Y, Submodule.coe_add, Matrix.mul_add, Matrix.trace_add]
  have htr : 0 ≤ (C⁻¹ * (Probability.wishartGram fun r ↦ projectedMean L Y r - M r :
      Matrix (Fin p) (Fin p) ℝ)).trace :=
    trace_mul_nonneg_of_posSemidef hC.inv (Probability.posSemidef_coe_wishartGram _)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ?_
  positivity

/-! ### Maximization over the covariance -/

/-- Applying the exponential determinant-trace inequality to `CFC.sqrt S * C⁻¹ * CFC.sqrt S`
gives `det S / det C ≤ exp (tr (C⁻¹ * S) - card d)`. -/
private theorem det_div_le_exp_trace_sub {d : Type*} [Fintype d] [DecidableEq d]
    {S C : Matrix d d ℝ} (hS : S.PosDef) (hC : C.PosDef) :
    S.det / C.det ≤ Real.exp ((C⁻¹ * S).trace - Fintype.card d) := by
  have hT := (hC.inv.posSemidef.sqrt_mul_mul_sqrt S).re_det_le_exp_re_trace_sub_card
  simp only [RCLike.re_to_real] at hT
  rw [hS.posSemidef.det_sqrt_mul_mul_sqrt, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    ← div_eq_mul_inv, hS.posSemidef.trace_sqrt_mul_mul_sqrt] at hT
  exact hT

/-- **Covariance maximization (Marden, Lemma 9.1).** For positive definite `E`, positive
semidefinite `C`, and any `0 ≤ n`, the covariance profile `(det C)^(-n/2) exp (-tr (C⁻¹ E) / 2)`
is at most `(det (n⁻¹ • E))^(-n/2) exp (-n * card d / 2)`. -/
theorem det_rpow_mul_exp_trace_le {d : Type*} [Fintype d] [DecidableEq d]
    {E C : Matrix d d ℝ} (hE : E.PosDef) (hC : C.PosSemidef) {n : ℝ} (hn : 0 ≤ n) :
    C.det ^ (-n / 2) * Real.exp (-(C⁻¹ * E).trace / 2) ≤
      (n⁻¹ • E).det ^ (-n / 2) * Real.exp (-(n * Fintype.card d) / 2) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [neg_zero, zero_div, Real.rpow_zero, one_mul, zero_mul, Real.exp_zero]
    exact Real.exp_le_one_iff.2 (by
      linarith [trace_mul_nonneg_of_posSemidef hC.inv hE.posSemidef])
  set S := n⁻¹ • E
  have hS : S.PosDef := hE.smul (inv_pos.2 hn)
  by_cases hCdet : C.det = 0
  · rw [hCdet, Real.zero_rpow (by linarith), zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hS.det_pos.le _) (Real.exp_nonneg _)
  have hC' : C.PosDef := hC.posDef_iff_det_ne_zero.2 hCdet
  have hdet : S.det / C.det ≤ Real.exp (n⁻¹ * (C⁻¹ * E).trace - Fintype.card d) := by
    simpa [S, Matrix.mul_smul, Matrix.trace_smul] using det_div_le_exp_trace_sub hS hC'
  have hbase : C.det⁻¹ * Real.exp (-(n⁻¹ * (C⁻¹ * E).trace)) ≤
      S.det⁻¹ * Real.exp (-(Fintype.card d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hdet
      (mul_nonneg (inv_nonneg.2 hS.det_pos.le) (Real.exp_nonneg (-(n⁻¹ * (C⁻¹ * E).trace))))
    have h1 : S.det⁻¹ * Real.exp (-(n⁻¹ * (C⁻¹ * E).trace)) * (S.det / C.det) =
        C.det⁻¹ * Real.exp (-(n⁻¹ * (C⁻¹ * E).trace)) := by
      have hS0 : S.det ≠ 0 := hS.det_pos.ne'
      field_simp
    have h2 : S.det⁻¹ * Real.exp (-(n⁻¹ * (C⁻¹ * E).trace)) *
        Real.exp (n⁻¹ * (C⁻¹ * E).trace - Fintype.card d) =
        S.det⁻¹ * Real.exp (-(Fintype.card d : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.2 hC'.det_pos.le) (Real.exp_nonneg _)) hbase
    (by positivity : (0 : ℝ) ≤ n / 2)
  rw [Real.mul_rpow (inv_nonneg.2 hC'.det_pos.le) (Real.exp_nonneg _),
    Real.mul_rpow (inv_nonneg.2 hS.det_pos.le) (Real.exp_nonneg _),
    Real.inv_rpow hC'.det_pos.le, Real.inv_rpow hS.det_pos.le,
    ← Real.rpow_neg hC'.det_pos.le, ← Real.rpow_neg hS.det_pos.le,
    ← neg_div, ← Real.exp_mul, ← Real.exp_mul] at hpow
  convert hpow using 2
  · congr 1; field_simp
  · congr 1; ring

/-! ### Maximum likelihood and likelihood ratio -/

/-- If `0 < p` and `projectedSSCP K Y` is positive definite, then the observation index type `ι`
is nonempty, so `0 < Fintype.card ι`. -/
private theorem card_pos_of_posDef_projectedSSCP (hp : 0 < p)
    {K : Submodule ℝ (EuclideanSpace ℝ ι)} {Y : ι → EuclideanSpace ℝ (Fin p)}
    (hE : (projectedSSCP K Y : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    0 < Fintype.card ι := by
  refine Fintype.card_pos_iff.2 ?_
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.1 h
  have hzero : (projectedSSCP K Y : Matrix (Fin p) (Fin p) ℝ) = 0 := by
    ext i j
    simp [coe_projectedSSCP, Matrix.gram_apply, Subsingleton.elim (K.starProjection _) 0]
  have hdet := hE.det_pos
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.1 hp
  rw [hzero, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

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
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, Matrix.det_isEmpty, mul_one, Real.one_rpow, Nat.cast_zero, mul_zero,
      neg_zero, zero_div, Real.exp_zero]
    refine ⟨⟨(0, 1), ⟨fun j ↦ Fin.elim0 j, Matrix.PosDef.one⟩, sampleLikelihood_fin_zero _ _ _⟩,
      ?_⟩
    rintro _ ⟨θ, _, rfl⟩
    dsimp only
    rw [sampleLikelihood_fin_zero]
  set E : Matrix (Fin p) (Fin p) ℝ := (projectedSSCP Lᗮ Y : Matrix (Fin p) (Fin p) ℝ)
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (card_pos_of_posDef_projectedSSCP hp hE)
  set S : Matrix (Fin p) (Fin p) ℝ := (Fintype.card ι : ℝ)⁻¹ • E
  have hS : S.PosDef := hE.smul (inv_pos.2 hN)
  have htr : (S⁻¹ * E).trace = (Fintype.card ι : ℝ) * p := by
    have hES : E = (Fintype.card ι : ℝ) • S := by
      rw [smul_inv_smul₀ hN.ne']
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.2 hS.det_pos.ne')
    rw [hES, Matrix.mul_smul, hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul]
  refine ⟨⟨(projectedMean L Y, S), ⟨projectedMean_col_mem L Y, hS⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [sampleLikelihood_eq_rpow _ hS.det_pos.le, wishartGram_sub_projectedMean, htr]
  · rintro _ ⟨⟨M, C⟩, ⟨hM, hC⟩, rfl⟩
    dsimp only
    refine (sampleLikelihood_le_projectedMean hM hC.posSemidef Y).trans ?_
    rw [sampleLikelihood_eq_rpow _ hC.det_pos.le, wishartGram_sub_projectedMean,
      Real.mul_rpow (by positivity) hC.det_pos.le, Real.mul_rpow (by positivity) hS.det_pos.le,
      mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [Fintype.card_fin] using det_rpow_mul_exp_trace_le hE hC.posSemidef hN.le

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
  rw [hdet E₀, hdet E, ← Real.div_rpow (mul_nonneg hc.le hE₀.det_pos.le)
      (mul_nonneg hc.le hE.det_pos.le), mul_div_mul_left _ _ hc.ne', neg_div,
    Real.rpow_neg (div_nonneg hE₀.det_pos.le hE.det_pos.le),
    ← Real.inv_rpow (div_nonneg hE₀.det_pos.le hE.det_pos.le), inv_div, ← hadd,
    Matrix.wilksLambda_def]

end

/-! ### Sharpness and concrete checks -/

/-- When the error matrix is singular (`E = 0`), the likelihood on `gaussianModel ⊥` is unbounded
as `C → 0`, so no greatest value exists. -/
example :
    ¬ ∃ ℓ : ℝ, IsGreatest
      ((fun θ ↦ sampleLikelihood θ.1 θ.2 (0 : Fin 1 → EuclideanSpace ℝ (Fin 1))) ''
        gaussianModel ⊥) ℓ := by
  rintro ⟨ℓ, _, hmax⟩
  set t : ℝ := max ℓ 0 + 1
  have ht : 0 < t := by positivity
  set c : ℝ := (2 * Real.pi * t ^ 2)⁻¹
  have hc : 0 < c := by positivity
  let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ c
  have hC : C.PosDef := Matrix.posDef_diagonal_iff.2 fun _ ↦ hc
  have hmem : (0, C) ∈ gaussianModel (p := 1) (ι := Fin 1) ⊥ :=
    ⟨fun _ ↦ by rw [Submodule.mem_bot]; ext; rfl, hC⟩
  have hval : sampleLikelihood 0 C (0 : Fin 1 → EuclideanSpace ℝ (Fin 1)) = t := by
    have hdet : C.det = c := by simp [C]
    simp only [sampleLikelihood, Fin.prod_univ_one, pow_one, hdet, sub_self, inner_zero_left,
      neg_zero, zero_div, Real.exp_zero, mul_one, c]
    have hmul : 2 * Real.pi * (2 * Real.pi * t ^ 2)⁻¹ = (t ^ 2)⁻¹ := by
      field_simp
    rw [hmul, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_inv]
  have hle : t ≤ ℓ := hval ▸ hmax ⟨(0, C), hmem, rfl⟩
  linarith [le_max_left ℓ 0]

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
  · rintro ⟨ℓ₀, _, hmax⟩
    set t : ℝ := max ℓ₀ 0 + 1
    have ht : 0 < t := by positivity
    set c : ℝ := (2 * Real.pi * t ^ 2)⁻¹
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ c
    have hC : C.PosDef := Matrix.posDef_diagonal_iff.2 fun _ ↦ by positivity
    have hval : sampleLikelihood Y C Y = t := by
      have hdet : C.det = c := by simp [C]
      simp only [sampleLikelihood, Fin.prod_univ_one, pow_one, hdet, sub_self, inner_zero_left,
        neg_zero, zero_div, Real.exp_zero, mul_one, c]
      have hmul : 2 * Real.pi * (2 * Real.pi * t ^ 2)⁻¹ = (t ^ 2)⁻¹ := by
        field_simp
      rw [hmul, Real.sqrt_inv, Real.sqrt_sq ht.le, inv_inv]
    have hle : t ≤ ℓ₀ := hval ▸ hmax ⟨(Y, C), ⟨fun _ ↦ Submodule.mem_top, hC⟩, rfl⟩
    linarith [le_max_left ℓ₀ 0]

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

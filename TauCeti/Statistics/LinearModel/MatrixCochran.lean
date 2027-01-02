/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Statistics.LinearModel.WilksLambda

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Gaussian.Product
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Wishart.HasLaw
import TauCeti.Probability.HasLaw

/-!
# Cochran's theorem for matrices

Let `Y : ι → EuclideanSpace ℝ (Fin p)` be a random sample of `N = Fintype.card ι` independent rows
with multivariate Gaussian laws `N(μ r, S)` sharing a common covariance parameter `S`, and let
`K a` be pairwise orthogonal subspaces of the observation space `EuclideanSpace ℝ ι`.

Each projected sum-of-squares-and-products matrix `(K a).projectedSSCP Y` depends on the underlying
standard Gaussian sample only through the orthogonal projection of its columns onto `K a`. Because
orthogonal projections of a standard Gaussian vector onto mutually orthogonal subspaces are jointly
independent, the matrices `(K a).projectedSSCP Y` are mutually independent for *arbitrary* mean
rows `μ`, *arbitrary* (even infinite) index types `κ`, and *arbitrary* covariance parameters `S`
(including singular and non-positive-semidefinite matrices).

When every mean column `r ↦ μ r j` is annihilated by `(K a).starProjection`, the matrix
`(K a).projectedSSCP Y` has the Gaussian-Gram Wishart law `wishartGramMeasure (finrank ℝ (K a)) S`,
and for a finite pairwise orthogonal family the joint law is the product of these Wishart laws.

## Main results

* `TauCeti.map_projectedSSCP`, `ProbabilityTheory.HasLaw.hasLaw_projectedSSCP`: single-subspace
  Wishart law of
  `K.projectedSSCP Y` when `K.starProjection` annihilates every mean column.
* `TauCeti.iIndepFun_projectedSSCP_pi`, `ProbabilityTheory.HasLaw.iIndepFun_projectedSSCP`,
  `ProbabilityTheory.HasLaw.indepFun_projectedSSCP`: joint and pairwise independence
  of projected SSCP matrices for pairwise orthogonal subspaces.
* `TauCeti.map_pi_projectedSSCP`, `ProbabilityTheory.HasLaw.hasLaw_pi_projectedSSCP`,
  `TauCeti.hasLaw_pi_projectedSSCP_of_iIndepFun`,
  `ProbabilityTheory.HasLaw.hasLaw_prod_projectedSSCP`: the matrix
  form of Cochran's theorem, identifying the joint law of projected SSCP matrices on pairwise
  orthogonal subspaces annihilating the mean columns with the product of Gaussian-Gram Wishart laws.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015,
  http://istics.net/pdfs/multivariate.pdf: Lemma 3.1 and Corollary 3.1 (pp. 58–59).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module Submodule TauCeti.Probability
open scoped Matrix MatrixOrder RealInnerProductSpace

variable {p : ℕ} {ι : Type*}

namespace TauCeti

/-! ### Standard Gaussian matrix representation -/

section Helpers

/-- Reshapes a vector in `EuclideanSpace ℝ (ι × Fin p)` into `ι` rows in
`EuclideanSpace ℝ (Fin p)`. -/
private def toSample (z : EuclideanSpace ℝ (ι × Fin p)) (r : ι) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ z (r, j)

private theorem continuous_toSample : Continuous (toSample (ι := ι) (p := p)) :=
  continuous_pi fun r ↦ (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (r, j)

/-- The `j`-th column of a vector in `EuclideanSpace ℝ (ι × Fin p)`. -/
private def colVec (z : EuclideanSpace ℝ (ι × Fin p)) (j : Fin p) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun r ↦ z (r, j)

private theorem colVec_add (u v : EuclideanSpace ℝ (ι × Fin p)) (j : Fin p) :
    colVec (u + v) j = colVec u j + colVec v j := by
  ext r; rfl

private theorem colVec_sub (u v : EuclideanSpace ℝ (ι × Fin p)) (j : Fin p) :
    colVec (u - v) j = colVec u j - colVec v j := by
  ext r; rfl

private theorem colVec_zero (j : Fin p) :
    colVec (0 : EuclideanSpace ℝ (ι × Fin p)) j = 0 := by
  ext r; rfl

private theorem colVec_smul (c : ℝ) (u : EuclideanSpace ℝ (ι × Fin p)) (j : Fin p) :
    colVec (c • u) j = c • colVec u j := by
  ext r; rfl

/-- The subspace of `EuclideanSpace ℝ (ι × Fin p)` whose `p` columns all lie in `K`. -/
private def columnSubspace (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Submodule ℝ (EuclideanSpace ℝ (ι × Fin p)) where
  carrier := {z | ∀ j : Fin p, colVec z j ∈ K}
  add_mem' {u v} hu hv j := colVec_add u v j ▸ K.add_mem (hu j) (hv j)
  zero_mem' j := colVec_zero j ▸ K.zero_mem
  smul_mem' c {z} hz j := colVec_smul c z j ▸ K.smul_mem c (hz j)

private theorem mem_columnSubspace {K : Submodule ℝ (EuclideanSpace ℝ ι)}
    {z : EuclideanSpace ℝ (ι × Fin p)} :
    z ∈ columnSubspace (p := p) K ↔ ∀ j : Fin p, colVec z j ∈ K :=
  Iff.rfl

variable [Fintype ι]

private theorem inner_eq_sum_inner_colVec (u v : EuclideanSpace ℝ (ι × Fin p)) :
    ⟪u, v⟫ = ∑ j : Fin p, ⟪colVec u j, colVec v j⟫ := by
  simp only [PiLp.inner_apply, colVec, Fintype.sum_prod_type_right]

/-- Reshaping a standard Gaussian vector on `ι × Fin p` gives independent standard Gaussian rows
indexed by `ι`. -/
private theorem measurePreserving_toSample_stdGaussian :
    MeasurePreserving (toSample (ι := ι) (p := p)) (stdGaussian (EuclideanSpace ℝ (ι × Fin p)))
      (Measure.pi fun _ : ι ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1) := by
  exact (MeasurePreserving.mk (by fun_prop) (map_pi_gaussianReal_to_vectors (ι := ι)
    (κ := Fin p))).comp measurePreserving_ofLp_stdGaussian

/-- The defining affine transformation of independent standard rows produces the product
Gaussian law, including the default law for a non-positive-semidefinite matrix. -/
private theorem measurePreserving_affine_toSample (μ : ι → EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) :
    MeasurePreserving
      (fun z : EuclideanSpace ℝ (ι × Fin p) ↦
        fun r ↦ (CFC.sqrt S).toEuclideanLin (toSample z r) + μ r)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin p)))
      (Measure.pi fun r ↦ multivariateGaussian (μ r) S) := by
  have hrow (r : ι) :
      MeasurePreserving (fun x : EuclideanSpace ℝ (Fin p) ↦ (CFC.sqrt S).toEuclideanLin x + μ r)
        (multivariateGaussian 0 1) (multivariateGaussian (μ r) S) := by
    refine ⟨by fun_prop, ?_⟩
    rw [multivariateGaussian_zero_one, multivariateGaussian]
    congr 1
    funext z
    exact add_comm _ _
  exact (measurePreserving_pi _ _ hrow).comp measurePreserving_toSample_stdGaussian

/-! ### Column subspaces and orthogonal projection -/

private theorem isOrtho_columnSubspace {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (h : K ⟂ L) :
    columnSubspace (p := p) K ⟂ columnSubspace (p := p) L := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  rw [inner_eq_sum_inner_colVec]
  exact Finset.sum_eq_zero fun j _ ↦
    h.inner_eq (mem_columnSubspace.1 hu j) (mem_columnSubspace.1 hv j)

/-- Orthogonal projection onto `columnSubspace K` acts by projecting each column onto `K`. -/
private theorem colVec_starProjection_columnSubspace (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (z : EuclideanSpace ℝ (ι × Fin p)) (j : Fin p) :
    colVec ((columnSubspace (p := p) K).starProjection z) j = K.starProjection (colVec z j) := by
  let w : EuclideanSpace ℝ (ι × Fin p) :=
    WithLp.toLp 2 fun x ↦ K.starProjection (colVec z x.snd) x.fst
  have hw_col (l : Fin p) : colVec w l = K.starProjection (colVec z l) := by ext r; rfl
  have hw_mem : w ∈ columnSubspace (p := p) K := mem_columnSubspace.2 fun l ↦
    hw_col l ▸ K.starProjection_apply_mem _
  have hw_ortho : z - w ∈ (columnSubspace (p := p) K)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [inner_eq_sum_inner_colVec]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [colVec_sub, hw_col]
    exact K.sub_starProjection_mem_orthogonal (colVec z l) (colVec u l)
      (mem_columnSubspace.1 hu l)
  rw [Submodule.eq_starProjection_of_mem_orthogonal hw_mem hw_ortho, hw_col]

/-- The projected SSCP matrix of `toSample z` equals the Gram sum of the sample reshaped from the
projection of `z` onto `columnSubspace K`. -/
private theorem projectedSSCP_toSample_eq_wishartGram (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (z : EuclideanSpace ℝ (ι × Fin p)) :
    K.projectedSSCP (toSample z) =
      wishartGram (toSample ((columnSubspace (p := p) K).orthogonalProjectionOnto z :
        EuclideanSpace ℝ (ι × Fin p))) := by
  refine Subtype.ext ?_
  rw [coe_projectedSSCP, coe_wishartGram_eq_gram]
  congr 1
  funext j
  rw [← Submodule.starProjection_apply]
  exact (colVec_starProjection_columnSubspace K z j).symm

/-- For arbitrary `R` and `μ`, the projected SSCP matrix of the affine sample `r ↦ R (z r) + μ r`
depends on `z` only through its orthogonal projection onto `columnSubspace K`. -/
private theorem projectedSSCP_affine_toSample_eq (R : Matrix (Fin p) (Fin p) ℝ)
    (μ : ι → EuclideanSpace ℝ (Fin p)) (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (z : EuclideanSpace ℝ (ι × Fin p)) :
    K.projectedSSCP (fun r ↦ R.toEuclideanLin (toSample z r) + μ r) =
      K.projectedSSCP (fun r ↦
        R.toEuclideanLin (toSample ((columnSubspace (p := p) K).orthogonalProjectionOnto z :
          EuclideanSpace ℝ (ι × Fin p)) r) + μ r) := by
  refine Subtype.ext ?_
  rw [coe_projectedSSCP, coe_projectedSSCP]
  congr 1
  funext j
  rw [Matrix.starProjection_toEuclideanLin_add, Matrix.starProjection_toEuclideanLin_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change _ • K.starProjection (colVec z k) = _ • K.starProjection
    (colVec (↑((columnSubspace (p := p) K).orthogonalProjectionOnto z)) k)
  rw [← Submodule.starProjection_apply, colVec_starProjection_columnSubspace,
    K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem _)]

/-! ### Isometric identification of `columnSubspace K` with `EuclideanSpace ℝ (Fin k × Fin p)` -/

/-- Forward map of the linear isometry equivalence between `columnSubspace K` and
`EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p)` using `stdOrthonormalBasis ℝ K`. -/
private def columnSubspaceToCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (w : columnSubspace (p := p) K) : EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p) :=
  WithLp.toLp 2 fun x ↦ (stdOrthonormalBasis ℝ K).repr
    ⟨colVec w x.2, mem_columnSubspace.mp w.property x.2⟩ x.1

/-- Inverse map reconstructing a member of `columnSubspace K` from its coordinates in
`stdOrthonormalBasis ℝ K`. -/
private def columnSubspaceOfCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (y : EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p)) : columnSubspace (p := p) K :=
  ⟨WithLp.toLp 2 fun x ↦
    ((stdOrthonormalBasis ℝ K).repr.symm (colVec y x.2) : EuclideanSpace ℝ ι) x.1,
    mem_columnSubspace.mpr fun j ↦ ((stdOrthonormalBasis ℝ K).repr.symm (colVec y j)).property⟩

private theorem columnSubspaceOfCoord_toCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (w : columnSubspace (p := p) K) :
    columnSubspaceOfCoord K (columnSubspaceToCoord K w) = w := by
  let b := (stdOrthonormalBasis ℝ K).repr
  refine Subtype.ext ?_
  ext x
  have e := b.symm_apply_apply ⟨colVec w x.2, mem_columnSubspace.mp w.property x.2⟩
  exact congrArg (fun v : K ↦ (v : EuclideanSpace ℝ ι) x.1) e

private theorem columnSubspaceToCoord_ofCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (y : EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p)) :
    columnSubspaceToCoord K (columnSubspaceOfCoord K y) = y := by
  ext x
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (finrank ℝ K)) ↦ v x.1)
    ((stdOrthonormalBasis ℝ K).repr.apply_symm_apply (colVec y x.2))

private theorem inner_colVec_columnSubspaceToCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (w : columnSubspace (p := p) K) (j l : Fin p) :
    ⟪colVec (columnSubspaceToCoord K w) j, colVec (columnSubspaceToCoord K w) l⟫ =
      ⟪colVec (w : EuclideanSpace ℝ (ι × Fin p)) j, colVec w l⟫ := by
  have h (i : Fin p) : colVec (columnSubspaceToCoord K w) i =
      (stdOrthonormalBasis ℝ K).repr ⟨colVec w i, mem_columnSubspace.mp w.property i⟩ := by
    ext x
    rfl
  rw [h, h, LinearIsometryEquiv.inner_map_map]
  rfl

private theorem norm_columnSubspaceToCoord (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (w : columnSubspace (p := p) K) :
    ‖columnSubspaceToCoord K w‖ = ‖w‖ := by
  change _ = ‖(w : EuclideanSpace ℝ (ι × Fin p))‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_sum_inner_colVec, inner_eq_sum_inner_colVec]
  exact Finset.sum_congr rfl fun j _ ↦ inner_colVec_columnSubspaceToCoord K w j j

/-- Linear isometry equivalence identifying `columnSubspace K` with
`EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p)` via `stdOrthonormalBasis ℝ K`. -/
private def columnSubspaceEquiv (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    columnSubspace (p := p) K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ K) × Fin p) where
  toFun := columnSubspaceToCoord K
  invFun := columnSubspaceOfCoord K
  map_add' u v := by
    ext x
    let f := (stdOrthonormalBasis ℝ K).repr
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (finrank ℝ K)) ↦ v x.1)
      (map_add f ⟨colVec u x.2, mem_columnSubspace.mp u.property x.2⟩
        ⟨colVec v x.2, mem_columnSubspace.mp v.property x.2⟩)
  map_smul' c u := by
    ext x
    let f := (stdOrthonormalBasis ℝ K).repr
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (finrank ℝ K)) ↦ v x.1)
      (map_smul f c ⟨colVec u x.2, mem_columnSubspace.mp u.property x.2⟩)
  left_inv := columnSubspaceOfCoord_toCoord K
  right_inv := columnSubspaceToCoord_ofCoord K
  norm_map' := norm_columnSubspaceToCoord K

/-- Passing through `columnSubspaceEquiv K` preserves the Gram matrix of the columns. -/
private theorem wishartGram_toSample_columnSubspaceEquiv (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (w : columnSubspace (p := p) K) :
    wishartGram (toSample (columnSubspaceEquiv K w)) =
      wishartGram (toSample (w : EuclideanSpace ℝ (ι × Fin p))) := by
  refine Subtype.ext ?_
  ext j l
  rw [coe_wishartGram_eq_gram, coe_wishartGram_eq_gram, Matrix.gram_apply, Matrix.gram_apply]
  exact inner_colVec_columnSubspaceToCoord K w j l

/-- Pushing `stdGaussian (columnSubspace K)` forward by `wishartGram ∘ toSample` gives the
standard Gaussian-Gram Wishart law of degree `finrank ℝ K`. -/
private theorem map_wishartGram_toSample_stdGaussian_columnSubspace
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (stdGaussian (columnSubspace (p := p) K)).map
        (fun w : columnSubspace (p := p) K ↦
          wishartGram (toSample (w : EuclideanSpace ℝ (ι × Fin p)))) =
      wishartGramMeasure (finrank ℝ K) 1 := by
  have hfun : (fun w : columnSubspace (p := p) K ↦
        wishartGram (toSample (w : EuclideanSpace ℝ (ι × Fin p)))) =
      (wishartGram ∘ toSample) ∘ (columnSubspaceEquiv K) :=
    funext fun w ↦ (wishartGram_toSample_columnSubspaceEquiv K w).symm
  rw [hfun, ← Measure.map_map (measurable_wishartGram.comp continuous_toSample.measurable)
      (columnSubspaceEquiv K).continuous.measurable,
    stdGaussian_map, ← Measure.map_map measurable_wishartGram continuous_toSample.measurable,
    measurePreserving_toSample_stdGaussian.map_eq, wishartGramMeasure_eq_map_pi]
end Helpers

/-! ### Measure-level matrix Cochran theorems -/

section MeasureLevel

variable [Fintype ι]

/-- **Single-subspace Gaussian-Gram Wishart law.** Let the rows of a sample be independent with
laws `N(μ r, S)`, and let `K` be a subspace whose orthogonal projection annihilates every mean
column `r ↦ μ r j`. Then `K.projectedSSCP` has the Gaussian-Gram Wishart law of degree `dim K`
and scale `S`. Singular and non-positive-semidefinite covariance matrices are included. -/
theorem map_projectedSSCP (μ : ι → EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hμ : ∀ j, K.starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    (Measure.pi fun r ↦ multivariateGaussian (μ r) S).map K.projectedSSCP =
      wishartGramMeasure (finrank ℝ K) S := by
  by_cases hS : S.PosSemidef
  · have haff := measurePreserving_affine_toSample μ S
    have hM (j : Fin p) : (WithLp.toLp 2 fun r ↦ μ r j) ∈ Kᗮ :=
      K.starProjection_apply_eq_zero_iff.1 (hμ j)
    have hcomp : K.projectedSSCP ∘
        (fun z : EuclideanSpace ℝ (ι × Fin p) ↦
          fun r ↦ (CFC.sqrt S).toEuclideanLin (toSample z r) + μ r) =
        (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) ∘
          (fun w : columnSubspace (p := p) K ↦
            wishartGram (toSample (w : EuclideanSpace ℝ (ι × Fin p)))) ∘
          (columnSubspace (p := p) K).orthogonalProjectionOnto := by
      funext z
      simp only [Function.comp_def, Matrix.projectedSSCP_toEuclideanLin_add _ _ hM,
        projectedSSCP_toSample_eq_wishartGram]
    have hcong : Measurable (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable
    have hgram : Measurable (fun w : columnSubspace (p := p) K ↦
        wishartGram (toSample (w : EuclideanSpace ℝ (ι × Fin p)))) :=
      measurable_wishartGram.comp (continuous_toSample.comp continuous_subtypeVal).measurable
    rw [← haff.map_eq, Measure.map_map K.measurable_projectedSSCP haff.measurable, hcomp,
      ← Measure.map_map hcong (hgram.comp (by fun_prop)),
      ← Measure.map_map hgram (by fun_prop),
      Submodule.map_orthogonalProjectionOnto_stdGaussian,
      map_wishartGram_toSample_stdGaussian_columnSubspace,
      ← wishartGramMeasure_eq_map_sqrt _ hS]
  · simp only [multivariateGaussian_of_not_posSemidef _ hS,
      wishartGramMeasure_of_not_posSemidef _ hS]
    rw [Measure.pi_dirac,
      Measure.map_dirac' K.measurable_projectedSSCP]
    refine congrArg Measure.dirac (Subtype.ext ?_)
    rw [coe_projectedSSCP, ZeroMemClass.coe_zero]
    simp only [hμ]
    exact Matrix.gram_zero (𝕜 := ℝ) (n := Fin p)

/-- **Joint independence of projected SSCP matrices.** Under independent Gaussian rows `N(μ r, S)`,
the matrices `(K a).projectedSSCP Y` for any pairwise orthogonal family of subspaces `K a` are
jointly independent. Neither finiteness of the index type `κ`, nor mean annihilation, nor positive
semidefiniteness of `S` is needed. -/
theorem iIndepFun_projectedSSCP_pi (μ : ι → EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) {κ : Type*} (K : κ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : Pairwise fun a b ↦ K a ⟂ K b) :
    iIndepFun (fun a Y ↦ (K a).projectedSSCP Y)
      (Measure.pi fun r ↦ multivariateGaussian (μ r) S) := by
  have haff := measurePreserving_affine_toSample μ S
  let g (a : κ) (w : columnSubspace (p := p) (K a)) :=
    (K a).projectedSSCP fun r ↦
      (CFC.sqrt S).toEuclideanLin (toSample (w : EuclideanSpace ℝ (ι × Fin p)) r) + μ r
  have hg (a : κ) : Measurable (g a) := by
    refine (K a).continuous_projectedSSCP.measurable.comp (measurable_pi_iff.2 fun r ↦ ?_)
    have hlin : Continuous (CFC.sqrt S).toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    exact ((hlin.comp ((continuous_apply r).comp
      (continuous_toSample.comp continuous_subtypeVal))).add continuous_const).measurable
  have hind := (iIndepFun_orthogonalProjectionOnto_stdGaussian
    (fun a ↦ columnSubspace (p := p) (K a))
    (fun _ _ hab ↦ isOrtho_columnSubspace (hK hab))).comp g hg
  have hfun : (fun a (z : EuclideanSpace ℝ (ι × Fin p)) ↦
      (K a).projectedSSCP fun r ↦ (CFC.sqrt S).toEuclideanLin (toSample z r) + μ r) =
      fun a z ↦ g a ((columnSubspace (p := p) (K a)).orthogonalProjectionOnto z) :=
    funext fun a ↦ funext fun z ↦ projectedSSCP_affine_toSample_eq (CFC.sqrt S) μ (K a) z
  have hi : iIndepFun (fun a (z : EuclideanSpace ℝ (ι × Fin p)) ↦
      (K a).projectedSSCP fun r ↦ (CFC.sqrt S).toEuclideanLin (toSample z r) + μ r)
      (stdGaussian (EuclideanSpace ℝ (ι × Fin p))) := hfun.symm ▸ hind
  exact hi.of_identDistrib ((haff.hasLaw.identDistrib HasLaw.id).comp
    (measurable_pi_iff.mpr fun a ↦ (K a).measurable_projectedSSCP))

/-- **Matrix Cochran theorem (measure form).** Under independent Gaussian rows `N(μ r, S)`, if
`K a` (`a : κ`) are pairwise orthogonal subspaces whose orthogonal projections annihilate every
mean column, then the joint law of `a ↦ (K a).projectedSSCP Y` is the product of the Gaussian-Gram
Wishart laws `wishartGramMeasure (finrank ℝ (K a)) S`. -/
theorem map_pi_projectedSSCP (μ : ι → EuclideanSpace ℝ (Fin p)) (S : Matrix (Fin p) (Fin p) ℝ)
    {κ : Type*} [Fintype κ] (K : κ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : Pairwise fun a b ↦ K a ⟂ K b)
    (hμ : ∀ a j, (K a).starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    (Measure.pi fun r ↦ multivariateGaussian (μ r) S).map (fun Y a ↦ (K a).projectedSSCP Y) =
      Measure.pi fun a ↦ wishartGramMeasure (finrank ℝ (K a)) S :=
  ((iIndepFun_projectedSSCP_pi μ S K hK).hasLaw_pi fun a ↦
    HasLaw.mk (K a).measurable_projectedSSCP.aemeasurable
      (map_projectedSSCP μ S (K a) (hμ a))).map_eq

end MeasureLevel

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti

/-! ### Random-variable matrix Cochran theorems -/

section RandomVariable

variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Single-subspace Gaussian-Gram Wishart law for a random sample.** If `Y` has independent
Gaussian rows `N(μ r, S)` and `K.starProjection` annihilates every mean column `r ↦ μ r j`, then
`K.projectedSSCP Y` has law `wishartGramMeasure (finrank ℝ K) S`. -/
theorem hasLaw_projectedSSCP {Y : Ω → ι → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : HasLaw Y (Measure.pi fun r ↦ multivariateGaussian (μ r) S) P)
    (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hμ : ∀ j, K.starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    HasLaw (fun ω ↦ K.projectedSSCP (Y ω)) (wishartGramMeasure (finrank ℝ K) S) P :=
  (HasLaw.mk K.measurable_projectedSSCP.aemeasurable (map_projectedSSCP μ S K hμ)).comp hY

/-- **Joint independence of projected SSCP matrices for a random sample.** If `Y` has independent
Gaussian rows `N(μ r, S)` and `K a` are pairwise orthogonal subspaces, then the matrices
`(K a).projectedSSCP (Y ω)` are jointly independent, for any index type `κ`, any mean `μ`, and any
covariance matrix `S`. -/
theorem iIndepFun_projectedSSCP {Y : Ω → ι → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : HasLaw Y (Measure.pi fun r ↦ multivariateGaussian (μ r) S) P)
    {κ : Type*} (K : κ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : Pairwise fun a b ↦ K a ⟂ K b) :
    iIndepFun (fun a ω ↦ (K a).projectedSSCP (Y ω)) P :=
  (iIndepFun_projectedSSCP_pi μ S K hK).of_identDistrib
    ((HasLaw.id.identDistrib hY).comp (measurable_pi_iff.mpr fun a ↦
      (K a).measurable_projectedSSCP))

/-- **Pairwise independence of projected SSCP matrices.** If `Y` has independent Gaussian rows
`N(μ r, S)` and `K ⟂ K'`, then `K.projectedSSCP (Y ω)` and `K'.projectedSSCP (Y ω)` are
independent, without requiring mean annihilation or positive semidefiniteness. -/
theorem indepFun_projectedSSCP {Y : Ω → ι → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : HasLaw Y (Measure.pi fun r ↦ multivariateGaussian (μ r) S) P)
    {K K' : Submodule ℝ (EuclideanSpace ℝ ι)} (hK : K ⟂ K') :
    IndepFun (fun ω ↦ K.projectedSSCP (Y ω)) (fun ω ↦ K'.projectedSSCP (Y ω)) P := by
  let V : Bool → Submodule ℝ (EuclideanSpace ℝ ι) := fun b ↦ if b then K' else K
  have hV : Pairwise fun a b ↦ V a ⟂ V b := by
    intro a b hab
    cases a <;> cases b <;> simp_all [V, hK.symm]
  exact (iIndepFun_projectedSSCP hY V hV).indepFun (i := false) (j := true) (by decide)

/-- **Cochran's theorem for matrices.** Let the rows of `Y` be independent with laws `N(μ r, S)`
and let `K a` be pairwise orthogonal subspaces of the observation space that annihilate every mean
column `r ↦ μ r j`. Then the matrices `(K a).projectedSSCP (Y ω)` are independent, and the `a`-th
has the Gaussian-Gram Wishart law of degree `finrank ℝ (K a)` and scale `S`. -/
theorem hasLaw_pi_projectedSSCP {Y : Ω → ι → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : HasLaw Y (Measure.pi fun r ↦ multivariateGaussian (μ r) S) P)
    {κ : Type*} [Fintype κ] (K : κ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : Pairwise fun a b ↦ K a ⟂ K b)
    (hμ : ∀ a j, (K a).starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    HasLaw (fun ω a ↦ (K a).projectedSSCP (Y ω))
      (Measure.pi fun a ↦ wishartGramMeasure (finrank ℝ (K a)) S) P :=
  (HasLaw.mk (measurable_pi_iff.2 fun a ↦ (K a).measurable_projectedSSCP).aemeasurable
    (map_pi_projectedSSCP μ S K hK hμ)).comp hY

/-- **Joint law of two orthogonal projected SSCP matrices.** If `Y` has independent Gaussian rows
`N(μ r, S)` and `K ⟂ K'` both annihilate every mean column, then
`(K.projectedSSCP Y, K'.projectedSSCP Y)` has the product of their Gaussian-Gram Wishart laws. -/
theorem hasLaw_prod_projectedSSCP {Y : Ω → ι → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : HasLaw Y (Measure.pi fun r ↦ multivariateGaussian (μ r) S) P)
    {K K' : Submodule ℝ (EuclideanSpace ℝ ι)} (hK : K ⟂ K')
    (hμ : ∀ j, K.starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0)
    (hμ' : ∀ j, K'.starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    HasLaw (fun ω ↦ (K.projectedSSCP (Y ω), K'.projectedSSCP (Y ω)))
      ((wishartGramMeasure (finrank ℝ K) S).prod (wishartGramMeasure (finrank ℝ K') S)) P := by
  let _ := hY.isProbabilityMeasure
  exact (indepFun_projectedSSCP hY hK).hasLaw_prod
    (hasLaw_projectedSSCP hY K hμ) (hasLaw_projectedSSCP hY K' hμ')

end RandomVariable

end ProbabilityTheory.HasLaw

namespace TauCeti

variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Cochran's theorem for matrices from individually given independent rows.** -/
theorem hasLaw_pi_projectedSSCP_of_iIndepFun {Y : ι → Ω → EuclideanSpace ℝ (Fin p)}
    {μ : ι → EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ}
    (hY : ∀ r, HasLaw (Y r) (multivariateGaussian (μ r) S) P) (hind : iIndepFun Y P)
    {κ : Type*} [Fintype κ] (K : κ → Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : Pairwise fun a b ↦ K a ⟂ K b)
    (hμ : ∀ a j, (K a).starProjection (WithLp.toLp 2 fun r ↦ μ r j) = 0) :
    HasLaw (fun ω a ↦ (K a).projectedSSCP fun r ↦ Y r ω)
      (Measure.pi fun a ↦ wishartGramMeasure (finrank ℝ (K a)) S) P :=
  (hind.hasLaw_pi hY).hasLaw_pi_projectedSSCP K hK hμ

/-! ### Sharpness examples -/

section Sharpness

/-- Necessity of the mean-annihilation hypothesis `hμ`: for `N = 1`, `p = 1`, `K = ⊤`, `μ = 1`,
and `S = 0`, `K.projectedSSCP Y` is identically the matrix `1`, whereas `wishartGramMeasure 1 0` is
the Dirac mass at `0`. -/
example :
    ¬ HasLaw
        (fun Y : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).projectedSSCP Y)
        (wishartGramMeasure
          (finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))))
          (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (Measure.pi fun _ : Fin 1 ↦
          multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
  intro hlaw
  have hmean := hlaw.integral_coe_apply_wishartGramMeasure Matrix.PosSemidef.zero 0 0
  have hpi : (Measure.pi fun _ : Fin 1 ↦
        multivariateGaussian (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) 0) =
      Measure.dirac (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by
    simp only [multivariateGaussian_zero_right]
    rw [Measure.pi_dirac]
  rw [hpi, integral_dirac] at hmean
  simp [Matrix.vecMulVec_apply] at hmean

/-- Necessity of pairwise orthogonality `hK`: for `N = 1`, `p = 1`, `μ = 0`, `S = 1`, taking
`K 0 = K 1 = ⊤` violates independence because the `(0, 0)` entry of `⊤.projectedSSCP Y` has
variance `2 ≠ 0`. -/
example :
    ¬ iIndepFun
        (fun (_ : Fin 2) (Y : Fin 1 → EuclideanSpace ℝ (Fin 1)) ↦
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).projectedSSCP Y)
        (Measure.pi fun _ : Fin 1 ↦
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro hind
  have hlaw : HasLaw
      (fun Y : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).projectedSSCP Y)
      (wishartGramMeasure (finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))) 1)
      (Measure.pi fun _ : Fin 1 ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    HasLaw.id.hasLaw_projectedSSCP ⊤ fun j ↦ by
      rw [show (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)) j) = 0 by ext; rfl,
        map_zero]
  have hcov := hlaw.covariance_coe_apply_wishartGramMeasure Matrix.PosSemidef.one 0 0 0 0
  have hmem := hlaw.memLp_coe_apply_wishartGramMeasure 0 0 2
  have hind01 := (hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
    (selfAdjoint.measurable_coe_apply (0 : Fin 1) 0)
    (selfAdjoint.measurable_coe_apply (0 : Fin 1) 0)
  have hzero : cov[fun Y : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
        ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).projectedSSCP Y :
          Matrix (Fin 1) (Fin 1) ℝ) 0 0,
      fun Y ↦ ((⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).projectedSSCP Y :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0; Measure.pi
      fun _ : Fin 1 ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1] = 0 :=
    hind01.covariance_eq_zero hmem hmem
  rw [hzero, finrank_top, finrank_euclideanSpace_fin] at hcov
  norm_num at hcov

/-- Necessity of row independence in `hY`: if `N = 2`, `p = 1`, and the two rows are identical
copies of a single standard normal `Z ~ N(0, 1)`, then every column is orthogonal to `e₀ - e₁`, so
the projected SSCP matrix onto `K = ℝ ∙ (e₀ - e₁)` vanishes identically while
`wishartGramMeasure 1 1` has mean `1`. -/
example :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ v
    ¬ HasLaw
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ K.projectedSSCP fun _ : Fin 2 ↦ z)
        (wishartGramMeasure (finrank ℝ K) (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro v K hlaw
  have hv : v ≠ 0 := by
    intro h0
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [v] at this
  have hdim : finrank ℝ K = 1 := finrank_span_singleton hv
  have hmean := hlaw.integral_coe_apply_wishartGramMeasure Matrix.PosSemidef.one 0 0
  have hzero (z : EuclideanSpace ℝ (Fin 1)) :
      (K.projectedSSCP (fun _ : Fin 2 ↦ z) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by
    have horth : (WithLp.toLp 2 fun _ : Fin 2 ↦ z 0) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [v, PiLp.inner_apply, Fin.sum_univ_two]
    simp [coe_projectedSSCP, Matrix.gram_apply, K.starProjection_apply_eq_zero_iff.2 horth]
  simp only [hzero, integral_zero, hdim, Nat.cast_one, Matrix.one_apply_eq, mul_one] at hmean
  exact zero_ne_one hmean

end Sharpness

end TauCeti

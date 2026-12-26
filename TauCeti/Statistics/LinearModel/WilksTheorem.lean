/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wilks.Basic
public import TauCeti.Probability.Distributions.Wilks.FisherSnedecor
public import TauCeti.Statistics.LinearModel.WilksLambda

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Gram.ChangeOfFamily
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Wishart.Agreement

/-!
# Wilks' theorem for independent Wishart matrices

Let `W` and `B` be independent random symmetric `p × p` matrices with Gaussian-Gram Wishart laws
`wishartGramMeasure ν S` and `wishartGramMeasure q S`, where the common scale `S` is positive
definite, `p ≤ ν`, and `1 ≤ q`. Wilks' theorem shows that Wilks' ratio
`Matrix.wilksLambda W B = det W / det (W + B)` has Wilks' law `wilksMeasure p ν q`, the law of a
product of `p` independent beta variables with shapes `(ν - i) / 2` and `q / 2` for `i < p`. In
particular, the null law is completely independent of the scale matrix `S`.

## Proof outline

1. **Scale invariance.** Writing `R = CFC.sqrt S`, congruence by `R` maps the standard Wishart
   laws `W(ν, 1)` and `W(q, 1)` to `W(ν, S)` and `W(q, S)`. Since `S` is positive definite,
   `det R ≠ 0`, and `TauCeti.wilksLambda_mul_mul_transpose` removes `R` from the ratio.
2. **Column realisation.** For `S = 1`, transposing a `(ν + q) × p` array of independent standard
   normal entries identifies `(W, B)` in law with `(gram (leftProj ∘ X), gram (rightProj ∘ X))`
   for `p` independent standard Gaussian columns `X 0, …, X (p - 1)` in `ℝ^(ν + q)`, so
   `W + B = gram X`.
3. **Inductive beta factorisation.** Appending a column multiplies a Gram determinant by the
   squared distance to the previous span (`det_gram_finSnoc`). Conditional on linearly independent
   prefix projections `leftProj ∘ X_{<k}`, the ratio step `Λ_{k+1} / Λ_k` equals
   `‖P_M x‖² / (‖P_M x‖² + ‖P_{L ⊓ Mᗮ} x‖²)` for orthogonal subspaces of dimensions `ν - k` and `q`,
   so its law under `stdGaussian` is `Beta((ν - k) / 2, q / 2)`, independent of the prefix.
   `MeasureTheory.MeasurePreserving.skew_product` propagates the product law inductively.

## Main results

* `TauCeti.Probability.map_wilksLambda_prod_wishartGramMeasure_zero`: in dimension zero, Wilks'
  ratio has law `wilksMeasure 0 ν q = Measure.dirac 1` unconditionally.
* `TauCeti.Probability.map_wilksLambda_prod_wishartGramMeasure_eq_one`: for any positive definite
  scale `S`, the law of Wilks' ratio is identical to the standard-scale law `S = 1`.
* `TauCeti.Probability.map_wilksLambda_prod_wishartGramMeasure`: measure-level form of Wilks'
  theorem for `S.PosDef`, `p ≤ ν`, and `1 ≤ q`.
* `TauCeti.Probability.hasLaw_wilksLambda_wilksMeasure`: random-variable form of Wilks' theorem.
* `TauCeti.Probability.hasLaw_wilksLambda_betaMeasure_one` and
  `TauCeti.Probability.hasLaw_fisherSnedecor_wilksLambda_one`: one-dimensional beta and
  Fisher–Snedecor specializations.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015, Section 7.2.4 and Section 9.4.1.
* V. Witkovský, *Exact distribution of selected multivariate test criteria by numerical inversion
  of their characteristic functions*, arXiv:1801.02248, Section 3, (17).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module Submodule
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace TauCeti.Probability

/-! ### Gram determinant step and coordinate subspaces -/

section LinearAlgebra

/-- Reindexing `Fin.snoc u v` along `finSumFinEquiv` produces `Sum.elim u (fun _ ↦ v)`. -/
private theorem finSnoc_comp_finSumFinEquiv {α : Type*} {k : ℕ} (u : Fin k → α) (v : α) :
    Fin.snoc u v ∘ finSumFinEquiv = Sum.elim u (fun _ : Fin 1 ↦ v) := by
  funext x
  cases x with
  | inl i =>
    change (Fin.snoc u v : Fin (k + 1) → α) (Fin.castAdd 1 i) = u i
    have hcast : Fin.castAdd 1 i = i.castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  | inr i =>
    rw [Subsingleton.elim i 0]
    change (Fin.snoc u v : Fin (k + 1) → α) (Fin.natAdd k 0) = v
    have hlast : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
    rw [hlast, Fin.snoc_last]

/-- Appending one vector `v` to a finite family `u` multiplies its Gram determinant by the squared
norm of the orthogonal projection of `v` onto `(span (range u))ᗮ`. -/
private theorem det_gram_finSnoc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (u : Fin k → E) (v : E) :
    (Matrix.gram ℝ (Fin.snoc u v)).det =
      (Matrix.gram ℝ u).det * ‖(span ℝ (Set.range u))ᗮ.starProjection v‖ ^ 2 := by
  set W := span ℝ (Set.range u)
  have hsub : (Matrix.gram ℝ (Fin.snoc u v)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.gram ℝ (Sum.elim u (fun _ : Fin 1 ↦ v)) := by
    ext x y
    simpa [Matrix.submatrix_apply, Matrix.gram_apply] using
      congrArg₂ (inner ℝ) (congrFun (finSnoc_comp_finSumFinEquiv u v) x)
        (congrFun (finSnoc_comp_finSumFinEquiv u v) y)
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hsub]
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).1 (W.starProjection_apply_mem v)
  let U : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks 1 0 (Matrix.of fun _ : Fin 1 ↦ a) 1
  have hUdet : U.det = 1 := by simp [U]
  have hchange : Sum.elim u (fun _ : Fin 1 ↦ v) = fun x ↦
      ∑ y, U x y • Sum.elim u (fun _ : Fin 1 ↦ Wᗮ.starProjection v) y := by
    funext x
    cases x with
    | inl i => simp [U, Fintype.sum_sum_type, Matrix.one_apply]
    | inr i =>
      rw [Subsingleton.elim i 0]
      simp [U, Fintype.sum_sum_type, Matrix.one_apply, ha]
  rw [hchange, Matrix.det_gram_sum_smul_of_det_eq_one hUdet]
  have hblock : Matrix.gram ℝ (Sum.elim u (fun _ : Fin 1 ↦ Wᗮ.starProjection v)) =
      Matrix.fromBlocks (Matrix.gram ℝ u) 0 0
        (Matrix.gram ℝ fun _ : Fin 1 ↦ Wᗮ.starProjection v) := by
    ext x y
    cases x <;> cases y <;> simp only [Matrix.gram_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr]
    · exact inner_right_of_mem_orthogonal (K := W) (subset_span (Set.mem_range_self _))
        (Wᗮ.starProjection_apply_mem v)
    · exact inner_left_of_mem_orthogonal (K := W) (subset_span (Set.mem_range_self _))
        (Wᗮ.starProjection_apply_mem v)
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, Matrix.gram_apply,
    real_inner_self_eq_norm_sq]

/-- Isometric embedding of `EuclideanSpace ℝ (Fin ν)` into the first `ν` coordinates of
`EuclideanSpace ℝ (Fin ν ⊕ Fin q)`. -/
private def leftEmbed (ν q : ℕ) :
    EuclideanSpace ℝ (Fin ν) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ν ⊕ Fin q) where
  toFun v := WithLp.toLp 2 (Sum.elim v.ofLp 0)
  map_add' x y := by
    ext t
    cases t <;> simp
  map_smul' c x := by
    ext t
    cases t <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fintype.sum_sum_type]

/-- Continuous linear projection from `EuclideanSpace ℝ (Fin ν ⊕ Fin q)` onto its first `ν`
coordinates. -/
private def leftProj (ν q : ℕ) :
    EuclideanSpace ℝ (Fin ν ⊕ Fin q) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun r ↦ x (Sum.inl r)
      map_add' := fun _ _ ↦ by ext r; rfl
      map_smul' := fun _ _ ↦ by ext r; rfl }

/-- `leftProj` is the adjoint of `leftEmbed`. -/
private theorem inner_leftEmbed (ν q : ℕ) (v : EuclideanSpace ℝ (Fin ν))
    (x : EuclideanSpace ℝ (Fin ν ⊕ Fin q)) :
    ⟪leftEmbed ν q v, x⟫ = ⟪v, leftProj ν q x⟫ := by
  simp [leftEmbed, leftProj, PiLp.inner_apply, Fintype.sum_sum_type]

/-- Orthogonal projection onto an embedded subspace `K.map (leftEmbed ν q)` agrees with projecting
`leftProj ν q x` onto `K` and re-embedding. -/
private theorem starProjection_map_leftEmbed (ν q : ℕ)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin ν))) (x : EuclideanSpace ℝ (Fin ν ⊕ Fin q)) :
    (K.map (leftEmbed ν q).toLinearMap).starProjection x =
      leftEmbed ν q (K.starProjection (leftProj ν q x)) := by
  set M := K.map (leftEmbed ν q).toLinearMap
  set y := leftEmbed ν q (K.starProjection (leftProj ν q x))
  have hyM : y ∈ M := ⟨K.starProjection (leftProj ν q x), K.starProjection_apply_mem _, rfl⟩
  have hxy : x - y ∈ Mᗮ := by
    rw [mem_orthogonal]
    rintro _ ⟨v, hv, rfl⟩
    simp only [LinearIsometry.coe_toLinearMap]
    rw [inner_sub_right, inner_leftEmbed, (leftEmbed ν q).inner_map_map, ← inner_sub_right]
    exact Submodule.sub_starProjection_mem_orthogonal (leftProj ν q x) v hv
  have hsplit : x = y + (x - y) := by abel
  conv_lhs => rw [hsplit]
  rw [map_add, M.starProjection_eq_self_iff.2 hyM, M.starProjection_apply_eq_zero_iff.2 hxy,
    add_zero]

/-- The norm of the projection onto `K.map (leftEmbed ν q)` equals the norm of the projection of
`leftProj ν q x` onto `K`. -/
private theorem norm_starProjection_map_leftEmbed (ν q : ℕ)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin ν))) (x : EuclideanSpace ℝ (Fin ν ⊕ Fin q)) :
    ‖(K.map (leftEmbed ν q).toLinearMap).starProjection x‖ =
      ‖K.starProjection (leftProj ν q x)‖ := by
  rw [starProjection_map_leftEmbed, (leftEmbed ν q).norm_map]

end LinearAlgebra

/-! ### Column-space Gaussian model and inductive step -/

section ColumnModel

/-- Ratio of the Gram determinant of the first `ν` coordinates to the full Gram determinant for
`k` vectors in `EuclideanSpace ℝ (Fin ν ⊕ Fin q)`. -/
private def gramRatio {ν q k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q)) : ℝ :=
  (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det / (Matrix.gram ℝ X).det

/-- The Gram matrix of a finite family of Euclidean vectors is continuous in the family. -/
private theorem continuous_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} : Continuous (Matrix.gram ℝ : (Fin k → E) → Matrix (Fin k) (Fin k) ℝ) :=
  continuous_matrix fun i j ↦ (continuous_apply i).inner (continuous_apply j)

/-- `gramRatio` is measurable. -/
private theorem measurable_gramRatio {ν q k : ℕ} :
    Measurable (gramRatio (ν := ν) (q := q) (k := k)) := by
  have hnum : Continuous fun X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q) ↦
      (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det :=
    (continuous_gram.comp (continuous_pi fun i ↦ (leftProj ν q).continuous.comp
      (continuous_apply i))).matrix_det
  have hden : Continuous fun X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q) ↦
      (Matrix.gram ℝ X).det := continuous_gram.matrix_det
  exact hnum.measurable.div hden.measurable

/-- Transposing `p` independent standard Gaussian columns in `ℝ^(ν + q)` produces independent
standard Gaussian rows in `ℝ^p`, split into blocks of `ν` and `q` rows. -/
private theorem measurePreserving_colsToRows (p ν q : ℕ) :
    MeasurePreserving
      (fun X : Fin p → EuclideanSpace ℝ (Fin ν ⊕ Fin q) ↦
        ((fun r : Fin ν ↦ WithLp.toLp 2 fun j : Fin p ↦ X j (Sum.inl r)),
         (fun s : Fin q ↦ WithLp.toLp 2 fun j : Fin p ↦ X j (Sum.inr s))))
      (Measure.pi fun _ : Fin p ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q)))
      ((Measure.pi fun _ : Fin ν ↦ stdGaussian (EuclideanSpace ℝ (Fin p))).prod
        (Measure.pi fun _ : Fin q ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))) := by
  have h1 := measurePreserving_pi
    (fun _ : Fin p ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q)))
    (fun _ : Fin p ↦ Measure.pi fun _ : Fin ν ⊕ Fin q ↦ gaussianReal 0 1)
    fun _ ↦ measurePreserving_ofLp_stdGaussian
  have h2 := TauCeti.measurePreserving_flip
    (fun (_ : Fin p) (_ : Fin ν ⊕ Fin q) ↦ gaussianReal 0 1)
  have h3 := measurePreserving_pi
    (fun _ : Fin ν ⊕ Fin q ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
    (fun _ : Fin ν ⊕ Fin q ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
    fun _ ↦ measurePreserving_toLp_pi_gaussianReal
  have h4 := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin ν ⊕ Fin q ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
  exact ((h4.comp h3).comp h2).comp h1

/-- Measurability of Wilks' ratio on pairs of symmetric matrices. -/
private theorem measurable_wilksLambda_selfAdjoint {p : ℕ} :
    Measurable (fun WB : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ×
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      Matrix.wilksLambda (WB.fst : Matrix (Fin p) (Fin p) ℝ) WB.snd) := by
  simp_rw [Matrix.wilksLambda_def]
  exact (continuous_subtypeVal.comp continuous_fst).matrix_det.measurable.div
    ((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).matrix_det.measurable

/-- The Wilks ratio on `(W(ν, 1), W(q, 1))` is the pushforward of `gramRatio` on `p` independent
standard Gaussian columns in `ℝ^(ν + q)`. -/
private theorem map_wilksLambda_prod_wishartGramMeasure_one_eq_map_gramRatio (p ν q : ℕ) :
    ((wishartGramMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (wishartGramMeasure q (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin p) (Fin p) ℝ) WB.snd) =
      (Measure.pi fun _ : Fin p ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q))).map
        gramRatio := by
  rw [wishartGramMeasure_eq_map_pi, wishartGramMeasure_eq_map_pi, multivariateGaussian_zero_one,
    Measure.map_prod_map _ _ measurable_wishartGram measurable_wishartGram,
    ← (measurePreserving_colsToRows p ν q).map_eq,
    Measure.map_map measurable_wilksLambda_selfAdjoint
      (measurable_wishartGram.prodMap measurable_wishartGram),
    Measure.map_map
      (measurable_wilksLambda_selfAdjoint.comp
        (measurable_wishartGram.prodMap measurable_wishartGram))
      (measurePreserving_colsToRows p ν q).measurable]
  congr 1
  funext X
  simp only [Function.comp_apply, Prod.map_apply, Matrix.wilksLambda_def, gramRatio]
  have hadd : (wishartGram (fun r : Fin ν ↦ WithLp.toLp 2 fun j : Fin p ↦ X j (Sum.inl r)) :
        Matrix (Fin p) (Fin p) ℝ) +
      (wishartGram (fun s : Fin q ↦ WithLp.toLp 2 fun j : Fin p ↦ X j (Sum.inr s)) :
        Matrix (Fin p) (Fin p) ℝ) = Matrix.gram ℝ X := by
    rw [coe_wishartGram_eq_gram, coe_wishartGram_eq_gram]
    ext i j
    simp [Matrix.gram_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rw [hadd, coe_wishartGram_eq_gram]
  rfl

/-- For `k ≤ ν`, the projected Gram matrix of `k` independent standard Gaussian columns in
`ℝ^(ν + q)` has nonzero determinant almost surely. -/
private theorem ae_det_gram_leftProj_ne_zero {ν q k : ℕ} (hk : k ≤ ν) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q))),
      (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det ≠ 0 := by
  have hmp : MeasurePreserving
      (fun X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q) ↦
        wishartGram fun r : Fin ν ↦ WithLp.toLp 2 fun j : Fin k ↦ X j (Sum.inl r))
      (Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q)))
      (wishartGramMeasure ν (1 : Matrix (Fin k) (Fin k) ℝ)) := by
    have hwish : MeasurePreserving
        (wishartGram (p := k) (ι := Fin ν))
        (Measure.pi fun _ : Fin ν ↦ stdGaussian (EuclideanSpace ℝ (Fin k)))
        (wishartGramMeasure ν (1 : Matrix (Fin k) (Fin k) ℝ)) :=
      ⟨measurable_wishartGram, by rw [wishartGramMeasure_eq_map_pi, multivariateGaussian_zero_one]⟩
    exact hwish.comp (measurePreserving_fst.comp (measurePreserving_colsToRows k ν q))
  filter_upwards [hmp.quasiMeasurePreserving.ae
    (ae_posDef_wishartGramMeasure (p := k) Matrix.PosDef.one hk)] with X hX
  rw [coe_wishartGram_eq_gram] at hX
  exact hX.det_pos.ne'

/-- Any vector orthogonal to the first-coordinate projections `leftProj ∘ X` embeds into the
orthogonal complement of `span (range X)`. -/
private theorem map_leftEmbed_orthogonal_le {ν q k : ℕ}
    (X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q)) :
    (span ℝ (Set.range fun i ↦ leftProj ν q (X i)))ᗮ.map (leftEmbed ν q).toLinearMap ≤
      (span ℝ (Set.range X))ᗮ := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_orthogonal]
  intro u hu
  refine span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
  rcases hy with ⟨i, rfl⟩
  simp only [LinearIsometry.coe_toLinearMap]
  rw [real_inner_comm, inner_leftEmbed, real_inner_comm]
  exact hv _ (subset_span ⟨i, rfl⟩)

/-- Embedding along `leftEmbed` preserves the finite rank of any subspace. -/
private theorem finrank_map_leftEmbed (ν q : ℕ) (K : Submodule ℝ (EuclideanSpace ℝ (Fin ν))) :
    finrank ℝ (K.map (leftEmbed ν q).toLinearMap) = finrank ℝ K := by
  have hrange : LinearMap.range ((leftEmbed ν q).toLinearMap.domRestrict K) =
      K.map (leftEmbed ν q).toLinearMap := by
    ext y
    simp
  rw [← hrange,
    LinearMap.finrank_range_of_inj fun x y h ↦ Subtype.ext ((leftEmbed ν q).injective h)]

/-- Geometric dimensions and inclusion for the subspaces `M = (span (leftProj ∘ X))ᗮ.map leftEmbed`
and `L = (span X)ᗮ` when `leftProj ∘ X` is nonsingular. -/
private theorem subspaces_of_det_gram_leftProj_ne_zero {ν q k : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q)}
    (hX : (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det ≠ 0) :
    let M := (span ℝ (Set.range fun i ↦ leftProj ν q (X i)))ᗮ.map (leftEmbed ν q).toLinearMap
    let L := (span ℝ (Set.range X))ᗮ
    M ≤ L ∧ finrank ℝ M = ν - k ∧ finrank ℝ ↥(L ⊓ Mᗮ) = q ∧ gramRatio X ≠ 0 := by
  set Wz := span ℝ (Set.range fun i ↦ leftProj ν q (X i))
  set Wx := span ℝ (Set.range X)
  set M := Wzᗮ.map (leftEmbed ν q).toLinearMap
  set L := Wxᗮ
  have hlinZ : LinearIndependent ℝ (fun i ↦ leftProj ν q (X i)) :=
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).1 hX
  have hlinX : LinearIndependent ℝ X := hlinZ.of_comp (leftProj ν q).toLinearMap
  have hdetX : (Matrix.gram ℝ X).det ≠ 0 :=
    (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).2 hlinX
  have hML : M ≤ L := map_leftEmbed_orthogonal_le X
  have hdimWz : finrank ℝ Wz = k := by rw [finrank_span_eq_card hlinZ, Fintype.card_fin]
  have hdimWx : finrank ℝ Wx = k := by rw [finrank_span_eq_card hlinX, Fintype.card_fin]
  have hdimM : finrank ℝ M = ν - k := by
    rw [finrank_map_leftEmbed]
    have h := Wz.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, hdimWz] at h
    omega
  have hdimL : finrank ℝ L = ν + q - k := by
    have h := Wx.finrank_add_finrank_orthogonal
    change finrank ℝ Wx + finrank ℝ L = finrank ℝ (EuclideanSpace ℝ (Fin ν ⊕ Fin q)) at h
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdimWx] at h
    omega
  have hdimLM : finrank ℝ ↥(L ⊓ Mᗮ) = q := by
    have hsup : M ⊔ L ⊓ Mᗮ = L := by
      rw [inf_comm]
      exact sup_orthogonal_inf_of_hasOrthogonalProjection hML
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq M (L ⊓ Mᗮ)
    have hinf : M ⊓ (L ⊓ Mᗮ) = ⊥ := by rw [inf_left_comm, inf_orthogonal_eq_bot, inf_bot_eq]
    have hle : k ≤ ν := by
      have := Submodule.finrank_le Wz
      rw [finrank_euclideanSpace_fin, hdimWz] at this
      exact this
    rw [hsup, hinf, finrank_bot, add_zero, hdimM, hdimL] at hsum
    omega
  exact ⟨hML, hdimM, hdimLM, div_ne_zero hX hdetX⟩

/-- Algebraic identity expressing one Gram-ratio step as a ratio of squared orthogonal projection
norms onto `M` and `L ⊓ Mᗮ`. -/
private theorem stepRatio_eq_div_add_norm_sq {ν q k : ℕ}
    {X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q)}
    (hX : (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det ≠ 0)
    (x : EuclideanSpace ℝ (Fin ν ⊕ Fin q)) :
    let M := (span ℝ (Set.range fun i ↦ leftProj ν q (X i)))ᗮ.map (leftEmbed ν q).toLinearMap
    let L := (span ℝ (Set.range X))ᗮ
    gramRatio (Fin.snoc X x) / gramRatio X =
      ‖M.starProjection x‖ ^ 2 / (‖M.starProjection x‖ ^ 2 + ‖(L ⊓ Mᗮ).starProjection x‖ ^ 2) := by
  set Wz := span ℝ (Set.range fun i ↦ leftProj ν q (X i))
  set M := Wzᗮ.map (leftEmbed ν q).toLinearMap
  set L := (span ℝ (Set.range X))ᗮ
  obtain ⟨hML, _, _, hratio⟩ := subspaces_of_det_gram_leftProj_ne_zero hX
  have hcomp : (fun i : Fin (k + 1) ↦ leftProj ν q ((Fin.snoc X x : Fin (k + 1) → _) i)) =
      Fin.snoc (fun i ↦ leftProj ν q (X i)) (leftProj ν q x) := by
    funext i
    cases i using Fin.lastCases <;> simp
  have hsup : M ⊔ L ⊓ Mᗮ = L := by
    rw [inf_comm]
    exact sup_orthogonal_inf_of_hasOrthogonalProjection hML
  have horth : M ⟂ L ⊓ Mᗮ := (isOrtho_orthogonal_right M).mono_right inf_le_right
  have hpyth : ‖L.starProjection x‖ ^ 2 =
      ‖M.starProjection x‖ ^ 2 + ‖(L ⊓ Mᗮ).starProjection x‖ ^ 2 := by
    have hproj : L.starProjection x = M.starProjection x + (L ⊓ Mᗮ).starProjection x := by
      have h := (DFunLike.congr_fun horth.starProjection_sup x).trans (add_apply _ _ _)
      simpa only [hsup] using h
    rw [hproj]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real
      (horth.inner_eq (M.starProjection_apply_mem x) ((L ⊓ Mᗮ).starProjection_apply_mem x))
  have hstep : gramRatio (Fin.snoc X x) =
      gramRatio X * (‖M.starProjection x‖ ^ 2 /
        (‖M.starProjection x‖ ^ 2 + ‖(L ⊓ Mᗮ).starProjection x‖ ^ 2)) := by
    unfold gramRatio
    rw [hcomp, det_gram_finSnoc, det_gram_finSnoc, ← norm_starProjection_map_leftEmbed, hpyth,
      mul_div_mul_comm]
  rw [hstep, mul_div_cancel_left₀ _ hratio]

/-- Under `stdGaussian E`, the squared norm of the projection onto a subspace `K` of positive
dimension `d` has the gamma law `Gamma(d / 2, 1 / 2)`. -/
private theorem hasLaw_norm_sq_starProjection_gamma {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) {d : ℕ} (hd : finrank ℝ K = d) (hpos : 0 < d) :
    HasLaw (fun x : E ↦ ‖K.starProjection x‖ ^ 2) (gammaMeasure ((d : ℝ) / 2) (1 / 2))
      (stdGaussian E) := by
  have h := (HasLaw.id (μ := stdGaussian E)).norm_sq_orthogonalProjectionOnto_stdGaussian K
  rw [hd, chiSquaredMeasure_eq_gammaMeasure (by exact_mod_cast hpos)] at h
  simpa only [id_eq, Submodule.starProjection_apply, Submodule.norm_coe] using h

/-- For a fixed nonsingular prefix `X`, the one-step ratio
`x ↦ gramRatio (Fin.snoc X x) / gramRatio X` has law `Beta((ν - k) / 2, q / 2)` under
`stdGaussian`. -/
private theorem map_stepRatio_stdGaussian {ν q k : ℕ} (hk : k < ν) (hq : 1 ≤ q)
    {X : Fin k → EuclideanSpace ℝ (Fin ν ⊕ Fin q)}
    (hX : (Matrix.gram ℝ fun i ↦ leftProj ν q (X i)).det ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q))).map
        (fun x ↦ gramRatio (Fin.snoc X x) / gramRatio X) =
      betaMeasure (((ν : ℝ) - k) / 2) ((q : ℝ) / 2) := by
  let E := EuclideanSpace ℝ (Fin ν ⊕ Fin q)
  set M := (span ℝ (Set.range fun i ↦ leftProj ν q (X i)))ᗮ.map (leftEmbed ν q).toLinearMap
  set L := (span ℝ (Set.range X))ᗮ
  obtain ⟨_, hdimM, hdimLM, _⟩ := subspaces_of_det_gram_leftProj_ne_zero hX
  have horth : M ⟂ L ⊓ Mᗮ := (isOrtho_orthogonal_right M).mono_right inf_le_right
  have hU := hasLaw_norm_sq_starProjection_gamma M hdimM (Nat.sub_pos_of_lt hk)
  rw [Nat.cast_sub hk.le] at hU
  have hV := hasLaw_norm_sq_starProjection_gamma (L ⊓ Mᗮ) hdimLM hq
  have hind : IndepFun (fun x : E ↦ ‖M.starProjection x‖ ^ 2)
      (fun x : E ↦ ‖(L ⊓ Mᗮ).starProjection x‖ ^ 2) (stdGaussian E) := by
    have h0 := (HasLaw.id (μ := stdGaussian E)).indepFun_orthogonalProjectionOnto_stdGaussian horth
    have h := h0.comp (φ := fun y : M ↦ ‖y‖ ^ 2) (ψ := fun y : ↥(L ⊓ Mᗮ) ↦ ‖y‖ ^ 2)
      (by fun_prop) (by fun_prop)
    simpa only [Function.comp_def, id_eq, Submodule.starProjection_apply, Submodule.norm_coe]
      using h
  have ha : (0 : ℝ) < ((ν : ℝ) - k) / 2 := by
    have : (k : ℝ) < ν := by exact_mod_cast hk
    linarith
  have hb : (0 : ℝ) < (q : ℝ) / 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hbeta := hasLaw_div_add_gammaMeasure_of_indepFun ha hb one_half_pos hind hU hV
  rw [show (fun x ↦ gramRatio (Fin.snoc X x) / gramRatio X) =
      fun x ↦ ‖M.starProjection x‖ ^ 2 /
        (‖M.starProjection x‖ ^ 2 + ‖(L ⊓ Mᗮ).starProjection x‖ ^ 2) from
      funext (stepRatio_eq_div_add_norm_sq hX)]
  exact hbeta.map_eq

/-- Appending the last coordinate via `Fin.snoc` is measure preserving on finite products. -/
private theorem measurePreserving_finSnoc {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [SigmaFinite μ] (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → E) × E ↦ Fin.snoc p.fst p.snd)
      ((Measure.pi fun _ : Fin k ↦ μ).prod μ) (Measure.pi fun _ : Fin (k + 1) ↦ μ) := by
  have hmp := ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) (Fin.last k)).symm).comp
    Measure.measurePreserving_swap
  refine hmp.congr ?_ (.of_forall fun p ↦ ?_)
  · exact measurable_pi_iff.2 fun i ↦ by
      cases i using Fin.lastCases with
      | last =>
        simpa only [Fin.snoc_last] using measurable_snd
      | cast j =>
        simpa only [Fin.snoc_castSucc, Function.comp_def] using
          (measurable_pi_apply j).comp measurable_fst
  · exact (MeasurableEquiv.symm_apply_eq _).2
      (Prod.ext (by simp) (funext fun i ↦ by simp))

/-- Wilks' law in dimension `k + 1` is the multiplicative convolution of Wilks' law in dimension
`k` with the last beta factor `Beta((ν - k) / 2, q / 2)`. -/
private theorem wilksMeasure_succ {k ν q : ℕ} (hk : k + 1 ≤ ν) (hq : 1 ≤ q) :
    wilksMeasure (k + 1) ν q =
      ((wilksMeasure k ν q).prod (betaMeasure (((ν : ℝ) - k) / 2) ((q : ℝ) / 2))).map
        (fun p ↦ p.fst * p.snd) := by
  have hq' : (0 : ℝ) < (q : ℝ) / 2 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have (i : Fin (k + 1)) :
      IsProbabilityMeasure (betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)) := by
    refine isProbabilityMeasureBeta ?_ hq'
    have hi : ((i : ℕ) : ℝ) + 1 ≤ k + 1 := by exact_mod_cast i.isLt
    have hν : (k : ℝ) + 1 ≤ ν := by exact_mod_cast hk
    linarith
  have hmp := Measure.measurePreserving_swap.comp
    (measurePreserving_piFinSuccAbove
      (fun i : Fin (k + 1) ↦ betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)) (Fin.last k))
  have hpi : (Measure.pi fun i : Fin k ↦
        betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)).prod
      (betaMeasure (((ν : ℝ) - k) / 2) ((q : ℝ) / 2)) =
      (Measure.pi fun i : Fin (k + 1) ↦
        betaMeasure (((ν : ℝ) - (i : ℕ)) / 2) ((q : ℝ) / 2)).map
        (fun x ↦ (fun i : Fin k ↦ x i.castSucc, x (Fin.last k))) := by
    simpa [Function.comp_def, Fin.succAbove_last, Fin.init_def] using hmp.map_eq.symm
  rw [wilksMeasure_def, wilksMeasure_def, ← Measure.map_id (μ := betaMeasure _ _),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id, hpi,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [Function.comp_apply, Fin.prod_univ_castSucc]

/-- Inductive core of Wilks' theorem: `gramRatio` on `k ≤ ν` independent standard Gaussian columns
in `ℝ^(ν + q)` has law `wilksMeasure k ν q`. -/
private theorem map_gramRatio_eq_wilksMeasure {ν q : ℕ} (hq : 1 ≤ q) :
    ∀ k ≤ ν,
      (Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin ν ⊕ Fin q))).map gramRatio =
        wilksMeasure k ν q
  | 0, _ => by
    have hconst : (gramRatio (ν := ν) (q := q) (k := 0)) = fun _ ↦ 1 := by
      funext X
      simp [gramRatio]
    rw [hconst, Measure.map_const, measure_univ, one_smul, wilksMeasure_zero_left]
  | k + 1, hk => by
    let E := EuclideanSpace ℝ (Fin ν ⊕ Fin q)
    set γk := Measure.pi fun _ : Fin k ↦ stdGaussian E
    have ih : MeasurePreserving (gramRatio (ν := ν) (q := q) (k := k)) γk (wilksMeasure k ν q) :=
      ⟨measurable_gramRatio, map_gramRatio_eq_wilksMeasure hq k (Nat.le_of_succ_le hk)⟩
    have hae := ae_det_gram_leftProj_ne_zero (ν := ν) (q := q) (Nat.le_of_succ_le hk)
    have hmeas_snoc : Measurable
        (fun p : (Fin k → E) × E ↦ (Fin.snoc p.fst p.snd : Fin (k + 1) → E)) :=
      (measurePreserving_finSnoc (stdGaussian E) k).measurable
    have hmeas_step : Measurable (Function.uncurry fun (X : Fin k → E) (x : E) ↦
        gramRatio (Fin.snoc X x) / gramRatio X) :=
      (measurable_gramRatio.comp hmeas_snoc).div (measurable_gramRatio.comp measurable_fst)
    have hskew := ih.skew_product hmeas_step
      (hae.mono fun X hX ↦ map_stepRatio_stdGaussian hk hq hX)
    have hmul : ((γk.prod (stdGaussian E)).map
        (fun p : (Fin k → E) × E ↦ gramRatio p.fst * (gramRatio (Fin.snoc p.fst p.snd) /
          gramRatio p.fst))) = wilksMeasure (k + 1) ν q := by
      have h := congrArg (Measure.map fun z : ℝ × ℝ ↦ z.fst * z.snd) hskew.map_eq
      rw [Measure.map_map (by fun_prop) hskew.measurable, ← wilksMeasure_succ hk hq] at h
      exact h
    have hae_eq : (fun p : (Fin k → E) × E ↦
        gramRatio p.fst * (gramRatio (Fin.snoc p.fst p.snd) / gramRatio p.fst)) =ᵐ[
        γk.prod (stdGaussian E)] fun p ↦ gramRatio (Fin.snoc p.fst p.snd) := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hae] with p hp
      obtain ⟨_, _, _, hratio⟩ := subspaces_of_det_gram_leftProj_ne_zero hp
      exact mul_div_cancel₀ _ hratio
    rw [← (measurePreserving_finSnoc (stdGaussian E) k).map_eq,
      Measure.map_map measurable_gramRatio hmeas_snoc, ← hmul]
    exact Measure.map_congr hae_eq.symm

end ColumnModel

/-! ### Wilks' theorem and its specializations -/

section MainTheorems

variable {p : ℕ}

/-- In dimension zero, Wilks' ratio of independent Gaussian-Gram Wishart matrices has law
`wilksMeasure 0 ν q = Measure.dirac 1`, with no hypotheses on `ν`, `q`, or `S`. -/
theorem map_wilksLambda_prod_wishartGramMeasure_zero (ν q : ℕ)
    (S : Matrix (Fin 0) (Fin 0) ℝ) :
    ((wishartGramMeasure ν S).prod (wishartGramMeasure q S)).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 0) (Fin 0) ℝ) WB.snd) =
      wilksMeasure 0 ν q := by
  have hconst : (fun WB : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) ×
        selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ) ↦
      Matrix.wilksLambda (WB.fst : Matrix (Fin 0) (Fin 0) ℝ) WB.snd) = fun _ ↦ 1 := by
    funext WB
    simp [Matrix.wilksLambda_def]
  rw [hconst, Measure.map_const, measure_univ, one_smul, wilksMeasure_zero_left]

/-- **Scale invariance of Wilks' ratio.** For any positive definite scale `S` and arbitrary degrees
`ν` and `q`, the law of `Matrix.wilksLambda W B` for independent `W ~ W(ν, S)` and `B ~ W(q, S)`
is identical to the law at the identity scale `S = 1`. -/
theorem map_wilksLambda_prod_wishartGramMeasure_eq_one (ν q : ℕ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    ((wishartGramMeasure ν S).prod (wishartGramMeasure q S)).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin p) (Fin p) ℝ)
          (WB.snd : Matrix (Fin p) (Fin p) ℝ)) =
      ((wishartGramMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (wishartGramMeasure q (1 : Matrix (Fin p) (Fin p) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin p) (Fin p) ℝ)
          (WB.snd : Matrix (Fin p) (Fin p) ℝ)) := by
  have hcong : Measurable (Matrix.symmetricCongruenceLinearMap (CFC.sqrt S)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    have hsq : (CFC.sqrt S).det ^ 2 = S.det := by
      simpa only [Matrix.det_mul, pow_two] using
        congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
    exact fun h ↦ hS.det_pos.ne' (by rw [← hsq, h, zero_pow two_ne_zero])
  rw [wishartGramMeasure_eq_map_sqrt ν hS.posSemidef,
    wishartGramMeasure_eq_map_sqrt q hS.posSemidef,
    Measure.map_prod_map _ _ hcong hcong,
    Measure.map_map measurable_wilksLambda_selfAdjoint (hcong.prodMap hcong)]
  congr 1
  funext ⟨W, B⟩
  simp only [Function.comp_apply, Prod.map_apply, Matrix.coe_symmetricCongruenceLinearMap_apply]
  exact TauCeti.wilksLambda_mul_mul_transpose hdet _ _

/-- **Wilks' theorem (measure form).** For a positive definite scale `S`, error degrees of freedom
`ν ≥ p`, and hypothesis degrees of freedom `q ≥ 1`, the pushforward of `W(ν, S) ⊗ W(q, S)` under
Wilks' ratio `det W / det (W + B)` is Wilks' law `wilksMeasure p ν q`. -/
theorem map_wilksLambda_prod_wishartGramMeasure {ν q : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hp : p ≤ ν) (hq : 1 ≤ q) :
    ((wishartGramMeasure ν S).prod (wishartGramMeasure q S)).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin p) (Fin p) ℝ) WB.snd) =
      wilksMeasure p ν q := by
  rw [map_wilksLambda_prod_wishartGramMeasure_eq_one ν q hS,
    map_wilksLambda_prod_wishartGramMeasure_one_eq_map_gramRatio p ν q,
    map_gramRatio_eq_wilksMeasure hq p hp]

/-- **Wilks' theorem.** If `W` and `B` are independent random symmetric matrices with Gaussian-Gram
Wishart laws of degrees `ν` and `q` and a common positive definite scale `S`, with `p ≤ ν` and
`1 ≤ q`, then `det W / det (W + B)` has Wilks' law `wilksMeasure p ν q`, independent of `S`. -/
theorem hasLaw_wilksLambda_wilksMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)} {ν q : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hW : HasLaw W (wishartGramMeasure ν S) P) (hB : HasLaw B (wishartGramMeasure q S) P)
    (hWB : IndepFun W B P) (hp : p ≤ ν) (hq : 1 ≤ q) :
    HasLaw (fun ω ↦ Matrix.wilksLambda (W ω : Matrix (Fin p) (Fin p) ℝ) (B ω))
      (wilksMeasure p ν q) P := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  exact (HasLaw.mk measurable_wilksLambda_selfAdjoint.aemeasurable
    (map_wilksLambda_prod_wishartGramMeasure hS hp hq)).fun_comp (hWB.hasLaw_prod hW hB)

/-- **One-dimensional Wilks' theorem (beta law).** For `p = 1`, `1 ≤ ν`, `1 ≤ q`, and positive
definite `S`, Wilks' ratio `W / (W + B)` has the beta law `Beta(ν / 2, q / 2)`. -/
theorem hasLaw_wilksLambda_betaMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)} {ν q : ℕ}
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef)
    (hW : HasLaw W (wishartGramMeasure ν S) P) (hB : HasLaw B (wishartGramMeasure q S) P)
    (hWB : IndepFun W B P) (hν : 1 ≤ ν) (hq : 1 ≤ q) :
    HasLaw (fun ω ↦ Matrix.wilksLambda (W ω : Matrix (Fin 1) (Fin 1) ℝ) (B ω))
      (betaMeasure ((ν : ℝ) / 2) ((q : ℝ) / 2)) P :=
  wilksMeasure_one_left ν q ▸ hasLaw_wilksLambda_wilksMeasure hS hW hB hWB hν hq

/-- **One-dimensional Wilks' theorem (`F`-law).** For `p = 1`, `1 ≤ ν`, `1 ≤ q`, and positive
definite `S`, the scaled odds ratio `(ν / q) * (1 - Λ) / Λ` has Fisher–Snedecor law `F(q, ν)`. -/
theorem hasLaw_fisherSnedecor_wilksLambda_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ)} {ν q : ℕ}
    {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef)
    (hW : HasLaw W (wishartGramMeasure ν S) P) (hB : HasLaw B (wishartGramMeasure q S) P)
    (hWB : IndepFun W B P) (hν : 1 ≤ ν) (hq : 1 ≤ q) :
    HasLaw (fun ω ↦ (ν : ℝ) / q *
        ((1 - Matrix.wilksLambda (W ω : Matrix (Fin 1) (Fin 1) ℝ) (B ω)) /
          Matrix.wilksLambda (W ω : Matrix (Fin 1) (Fin 1) ℝ) (B ω)))
      (fisherSnedecorMeasure q ν) P :=
  (HasLaw.mk (by fun_prop) (map_wilksMeasure_one_left_eq_fisherSnedecorMeasure ν q)).fun_comp
    (hasLaw_wilksLambda_wilksMeasure hS hW hB hWB hν hq)

end MainTheorems

/-! ### Sharpness checks -/

section Sharpness

/-- Necessity of `1 ≤ q`: for `p = 1`, `ν = 1`, `q = 0`, `S = 1`, the pushforward of
`W(1, 1) ⊗ W(0, 1)` is a probability measure whereas `wilksMeasure 1 1 0 = 0`. -/
example :
    ((wishartGramMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (wishartGramMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 1) (Fin 1) ℝ) WB.snd) ≠
      wilksMeasure 1 1 0 := by
  intro h
  have hprob : IsProbabilityMeasure
      (((wishartGramMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (wishartGramMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 1) (Fin 1) ℝ) WB.snd)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_wilksLambda_selfAdjoint.aemeasurable).2
      inferInstance
  rw [h, wilksMeasure_zero_right Nat.zero_lt_one] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Necessity of `p ≤ ν`: for `p = 2`, `ν = 1`, `q = 1`, `S = 1`, the pushforward of
`W(1, 1) ⊗ W(1, 1)` is a probability measure whereas `wilksMeasure 2 1 1 = 0`. -/
example :
    ((wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 2) (Fin 2) ℝ) WB.snd) ≠
      wilksMeasure 2 1 1 := by
  intro h
  have hprob : IsProbabilityMeasure
      (((wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
        (wishartGramMeasure 1 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 2) (Fin 2) ℝ) WB.snd)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_wilksLambda_selfAdjoint.aemeasurable).2
      inferInstance
  rw [h, wilksMeasure_of_lt (by decide : 1 < 2)] at hprob
  exact not_isProbabilityMeasure_zero hprob

/-- Necessity of `S.PosDef`: for `p = 1`, `ν = 1`, `q = 1`, `S = 0`, both Wishart factors are
`Measure.dirac 0`, so Wilks' ratio is identically `0` (putting mass `1` on `{0}`), whereas
`wilksMeasure 1 1 1` is carried by `(0, 1)` and gives `{0}` mass `0`. -/
example :
    ((wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 1) (Fin 1) ℝ) WB.snd) ≠
      wilksMeasure 1 1 1 := by
  have hzero : wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac 0 := by
    rw [wishartGramMeasure_eq_map_pi]
    simp only [multivariateGaussian_zero_right, Measure.pi_dirac,
      Measure.map_dirac' measurable_wishartGram]
    exact congrArg _ (Subtype.ext (by simp))
  have hlhs : ((wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)).prod
        (wishartGramMeasure 1 (0 : Matrix (Fin 1) (Fin 1) ℝ))).map
        (fun WB ↦ Matrix.wilksLambda (WB.fst : Matrix (Fin 1) (Fin 1) ℝ) WB.snd) =
      Measure.dirac 0 := by
    rw [hzero, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_wilksLambda_selfAdjoint]
    simp [Matrix.wilksLambda_def]
  intro h
  rw [hlhs] at h
  have hmass := congrArg (fun μ : Measure ℝ ↦ μ {0}) h
  have hrhs : wilksMeasure 1 1 1 {0} = 0 := by
    have hae : ∀ᵐ x ∂wilksMeasure 1 1 1, x ≠ (0 : ℝ) :=
      (ae_mem_Ioo_wilksMeasure Nat.zero_lt_one 1 1).mono fun _ hx ↦ hx.left.ne'
    simpa [ae_iff] using hae
  rw [hrhs] at hmass
  simp at hmass

/-- Necessity of independence `IndepFun W B P`: taking `W = B = id` under `W(1, 1)` in dimension
`p = 1` gives `wilksLambda W W = 1 / 2` almost surely (mass `1` on `{1 / 2}`), whereas
`wilksMeasure 1 1 1 = Beta(1 / 2, 1 / 2)` has no atoms. -/
example :
    ¬ HasLaw
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
        Matrix.wilksLambda (A : Matrix (Fin 1) (Fin 1) ℝ) A)
      (wilksMeasure 1 1 1) (wishartGramMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro hlaw
  have hae : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
      Matrix.wilksLambda (A : Matrix (Fin 1) (Fin 1) ℝ) A) =ᵐ[
      wishartGramMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)] fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [ae_posDef_wishartGramMeasure (p := 1) Matrix.PosDef.one le_rfl] with A hA
    have hdet : (A : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := hA.det_pos.ne'
    have hadd : (A : Matrix (Fin 1) (Fin 1) ℝ) + (A : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 : ℝ) • (A : Matrix (Fin 1) (Fin 1) ℝ) := (two_smul ℝ _).symm
    rw [Matrix.wilksLambda_def, hadd, Matrix.det_smul, Fintype.card_fin, pow_one,
      mul_comm, div_mul_eq_div_div, div_self hdet]
  have hmap : (wishartGramMeasure 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin 1) (Fin 1) ℝ) ↦
        Matrix.wilksLambda (A : Matrix (Fin 1) (Fin 1) ℝ) A) = Measure.dirac (1 / 2) := by
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
  have heq : Measure.dirac (1 / 2 : ℝ) = betaMeasure ((1 : ℝ) / 2) ((1 : ℝ) / 2) := by
    rw [← hmap, hlaw.map_eq, wilksMeasure_one_left]
    simp
  have hmass := congrArg (fun μ : Measure ℝ ↦ μ {1 / 2}) heq
  have hatom : betaMeasure ((1 : ℝ) / 2) ((1 : ℝ) / 2) {1 / 2} = 0 := by
    rw [betaMeasure, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton]
    simp
  rw [hatom] at hmass
  simp at hmass

end Sharpness

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Scatter
public import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz

/-!
# Fisher's linear discriminant

For a labelled sample `z : κ → EuclideanSpace ℝ ι × Bool`, this file defines the size
`classCount z b` and the mean `classMean z b` of the class with label `b`, the within-class
scatter matrix `withinClassScatter z`, which is the sum of the scatter matrices
`TauCeti.scatterMatrix` of the two classes about their own means, and Fisher's criterion

  `fisherCriterion z w = ⟪w, δ⟫ ^ 2 / ⟪w, S_W w⟫`,  `δ = m₁ - m₀`,

the ratio of the squared separation of the projected class means to the projected
within-class scatter along the direction `w`.

Fisher's theorem `fisherCriterion_isGreatest` says that for a positive definite `S_W` the
largest value of the criterion over nonzero directions is `⟪δ, S_W⁻¹ δ⟫`, and that for `δ ≠ 0`
it is attained exactly on the nonzero multiples of `S_W⁻¹ δ`. The proof is the Cauchy–Schwarz
inequality in the inner product given by `S_W`, with its equality case
(`Matrix.PosDef.dotProduct_sq_le_mul_inv`, `Matrix.PosDef.dotProduct_sq_eq_mul_inv_iff`).

The within-class scatter matrix is positive semidefinite, and it is positive definite exactly
when the points centred at their class means span the space
(`posDef_withinClassScatter_iff`).

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning* (2006), §4.1.4, (4.26)–(4.30),
  pp. 187–189.
-/

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {ι κ : Type*} [Fintype κ]

/-- The number of sample points with label `b`. -/
def classCount (z : κ → EuclideanSpace ℝ ι × Bool) (b : Bool) : ℕ :=
  Fintype.card {i // (z i).2 = b}

/-- The mean of the sample points with label `b`, the finite mean of that class; it is `0`
when no point has label `b`. -/
def classMean (z : κ → EuclideanSpace ℝ ι × Bool) (b : Bool) : EuclideanSpace ℝ ι :=
  finiteMean ℝ fun i : {i // (z i).2 = b} ↦ (z i).1

/-- The within-class scatter matrix `S_W = ∑ᵢ (xᵢ - m_{yᵢ}) (xᵢ - m_{yᵢ})ᵀ` of a labelled
sample: the sum of the scatter matrices of the two classes, each about its own mean
(`withinClassScatter_eq_sum_vecMulVec`). -/
def withinClassScatter [Fintype ι] [DecidableEq ι] (z : κ → EuclideanSpace ℝ ι × Bool) :
    Matrix ι ι ℝ :=
  ∑ b, scatterMatrix fun i : {i // (z i).2 = b} ↦ (z i).1

/-- Fisher's criterion `⟪w, m₁ - m₀⟫ ^ 2 / ⟪w, S_W w⟫` of a direction `w`: the generalised
Rayleigh quotient of the between-class matrix `(m₁ - m₀) (m₁ - m₀)ᵀ` and the within-class
scatter matrix `S_W`. At `w = 0` it takes the junk value `0`. -/
def fisherCriterion [Fintype ι] [DecidableEq ι] (z : κ → EuclideanSpace ℝ ι × Bool)
    (w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪w, classMean z true - classMean z false⟫ ^ 2 / euclideanQuadForm (withinClassScatter z) w

section Classes

variable (z : κ → EuclideanSpace ℝ ι × Bool)

/-- The class size is the number of indices with label `b`. -/
theorem classCount_def (b : Bool) : classCount z b = Fintype.card {i // (z i).2 = b} :=
  (rfl)

/-- The class size counts the indices with label `b`. -/
theorem classCount_eq_card_filter (b : Bool) :
    classCount z b = (Finset.univ.filter fun i ↦ (z i).2 = b).card :=
  Fintype.card_subtype _

/-- The two class sizes add up to the sample size. -/
theorem classCount_true_add_classCount_false :
    classCount z true + classCount z false = Fintype.card κ := by
  simp only [classCount_def, Fintype.card_subtype, Bool.eq_false_iff]
  exact Finset.card_filter_add_card_filter_not _

/-- The class mean is the finite mean of the points with label `b`. -/
theorem classMean_def (b : Bool) :
    classMean z b = finiteMean ℝ fun i : {i // (z i).2 = b} ↦ (z i).1 :=
  (rfl)

/-- The class mean is the sum of the points with label `b` divided by their number. -/
theorem classMean_eq_inv_smul_sum (b : Bool) :
    classMean z b =
      (classCount z b : ℝ)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i ↦ (z i).2 = b), (z i).1 := by
  rw [classMean_def, finiteMean_eq_inv_smul_sum, classCount_def,
    Finset.sum_subtype (p := fun i ↦ (z i).2 = b) _ (fun i ↦ by simp)]

/-- Summing over the two classes and then over the points of each is summing over the sample,
with the label of each point in place of the class index. -/
private theorem sum_classes {M : Type*} [AddCommMonoid M] (F : κ → Bool → M) :
    ∑ b, ∑ i : {i // (z i).2 = b}, F i b = ∑ i, F i (z i).2 := by
  rw [← Fintype.sum_fiberwise (fun i ↦ (z i).2) (fun i ↦ F i (z i).2)]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [i.property]

/-- The points of one class, centred at their class mean, sum to zero. -/
theorem sum_sub_classMean (b : Bool) :
    ∑ i : {i // (z i).2 = b}, ((z i).1 - classMean z b) = 0 :=
  sum_sub_finiteMean _

variable [Fintype ι] [DecidableEq ι]

/-- The within-class scatter matrix is the sum of the scatter matrices of the two classes. -/
theorem withinClassScatter_def :
    withinClassScatter z = ∑ b, scatterMatrix fun i : {i // (z i).2 = b} ↦ (z i).1 :=
  (rfl)

/-- The within-class scatter matrix is the sum of the outer products of the points centred at
their class means. -/
theorem withinClassScatter_eq_sum_vecMulVec :
    withinClassScatter z = ∑ i, vecMulVec ((z i).1 - classMean z (z i).2).ofLp
      ((z i).1 - classMean z (z i).2).ofLp := by
  simp only [withinClassScatter_def, scatterMatrix_eq_sum_vecMulVec]
  exact sum_classes z fun i b ↦ vecMulVec ((z i).1 - classMean z b).ofLp
    ((z i).1 - classMean z b).ofLp

/-- The quadratic form of the within-class scatter matrix is the sum of the squared projections
of the points centred at their class means. -/
theorem euclideanQuadForm_withinClassScatter (w : EuclideanSpace ℝ ι) :
    euclideanQuadForm (withinClassScatter z) w = ∑ i, ⟪(z i).1 - classMean z (z i).2, w⟫ ^ 2 := by
  rw [euclideanQuadForm_def, withinClassScatter_def, map_sum, _root_.sum_apply,
    inner_sum]
  refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
    (sum_classes z fun i b ↦ ⟪(z i).1 - classMean z b, w⟫ ^ 2)
  rw [toEuclideanCLM_scatterMatrix, real_inner_comm, ← RCLike.re_to_real (x := ⟪_, w⟫),
    re_inner_centeredScatter_apply_self]
  simp [Real.norm_eq_abs, sq_abs, classMean_def]

/-- The within-class scatter matrix is positive semidefinite. -/
theorem posSemidef_withinClassScatter : (withinClassScatter z).PosSemidef :=
  posSemidef_sum _ fun _ _ ↦ posSemidef_scatterMatrix _

/-- The within-class scatter matrix is positive definite exactly when the points centred at
their class means span the feature space. -/
theorem posDef_withinClassScatter_iff :
    (withinClassScatter z).PosDef ↔
      Submodule.span ℝ (Set.range fun i ↦ (z i).1 - classMean z (z i).2) = ⊤ := by
  set c := fun i ↦ (z i).1 - classMean z (z i).2
  -- Both sides say that no nonzero `w` is orthogonal to every centred point `c i`.
  constructor
  · intro h
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have hc (i : κ) : ⟪c i, w⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨i, rfl⟩)
    by_contra hw0
    simpa [euclideanQuadForm_withinClassScatter, c, hc] using h.euclideanQuadForm_pos hw0
  · intro h
    refine posDef_iff_dotProduct_mulVec.2 ⟨(posSemidef_withinClassScatter z).isHermitian,
      fun x hx ↦ ?_⟩
    have hx' : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (by simpa using congrArg WithLp.ofLp h0)
    obtain ⟨i, hi⟩ : ∃ i, ⟪c i, WithLp.toLp 2 x⟫ ≠ 0 := by
      by_contra! H
      obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
        (h ▸ Submodule.mem_top : WithLp.toLp 2 x ∈ Submodule.span ℝ (Set.range c))
      refine hx' (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      calc ⟪WithLp.toLp 2 x, WithLp.toLp 2 x⟫ = ⟪∑ i, a i • c i, WithLp.toLp 2 x⟫ := by rw [ha]
        _ = 0 := by simp [sum_inner, real_inner_smul_left, H]
    have hpos : 0 < ∑ j, ⟪c j, WithLp.toLp 2 x⟫ ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
    rw [← euclideanQuadForm_withinClassScatter, euclideanQuadForm_eq_dotProduct] at hpos
    simpa using hpos

/-- With both classes nonempty, a positive definite within-class scatter matrix needs at least
`card ι + 2` sample points: the centred points of each class sum to zero, so one point per class
can be dropped without changing their span. -/
theorem card_add_two_le_of_posDef_withinClassScatter (h₀ : 0 < classCount z false)
    (h₁ : 0 < classCount z true) (hS : (withinClassScatter z).PosDef) :
    Fintype.card ι + 2 ≤ Fintype.card κ := by
  classical
  obtain ⟨⟨i₀, hi₀⟩⟩ := Fintype.card_pos_iff.1 h₀
  obtain ⟨⟨i₁, hi₁⟩⟩ := Fintype.card_pos_iff.1 h₁
  have hne : i₁ ≠ i₀ := fun h ↦ by simp [h, hi₀] at hi₁
  set c := fun i ↦ (z i).1 - classMean z (z i).2
  set s : Finset κ := {i₁, i₀}
  -- Each centred point lies in the span of the centred points outside `s`.
  have hmem (i : κ) : c i ∈ Submodule.span ℝ (Set.range fun j : {j // j ∉ s} ↦ c j) := by
    by_cases hi : i ∈ s
    · set t := Finset.univ.filter fun j ↦ (z j).2 = (z i).2
      have hsum : ∑ j ∈ t, c j = 0 := by
        rw [Finset.sum_subtype t (p := fun j ↦ (z j).2 = (z i).2) (fun j ↦ by simp [t]),
          ← sum_sub_classMean z (z i).2]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [c, j.property]
      rw [← Finset.add_sum_erase t c (a := i) (by simp [t])] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      refine neg_mem (Submodule.sum_mem _ fun j hj ↦ Submodule.subset_span ⟨⟨j, ?_⟩, rfl⟩)
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, t] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, s] at hi ⊢
      rcases hi with rfl | rfl <;> rintro (rfl | rfl) <;> simp_all
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have htop : Submodule.span ℝ (Set.range fun j : {j // j ∉ s} ↦ c j) = ⊤ := by
    rw [eq_top_iff, ← (posDef_withinClassScatter_iff z).1 hS]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 hmem)
  have hrank := finrank_range_le_card (R := ℝ) fun j : {j // j ∉ s} ↦ c j
  rw [Set.finrank, htop, finrank_top, finrank_euclideanSpace, Fintype.card_subtype_compl,
    Fintype.card_coe, Finset.card_pair hne] at hrank
  have : s.card ≤ Fintype.card κ := Finset.card_le_univ s
  rw [Finset.card_pair hne] at this
  omega

end Classes

section Criterion

variable [Fintype ι] [DecidableEq ι] (z : κ → EuclideanSpace ℝ ι × Bool)

/-- Fisher's criterion is the squared projection of the difference of the class means divided
by the quadratic form of the within-class scatter matrix. -/
theorem fisherCriterion_def (w : EuclideanSpace ℝ ι) :
    fisherCriterion z w =
      ⟪w, classMean z true - classMean z false⟫ ^ 2 /
        euclideanQuadForm (withinClassScatter z) w :=
  (rfl)

/-- Fisher's criterion takes the junk value `0` at the zero direction. -/
@[simp]
theorem fisherCriterion_zero : fisherCriterion z 0 = 0 := by
  simp [fisherCriterion_def]

/-- Fisher's criterion depends only on the line spanned by a nonzero direction. -/
theorem fisherCriterion_smul {c : ℝ} (hc : c ≠ 0) (w : EuclideanSpace ℝ ι) :
    fisherCriterion z (c • w) = fisherCriterion z w := by
  simp only [fisherCriterion_def, real_inner_smul_left, euclideanQuadForm_smul_right, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc)

/-- **Fisher's bound.** For a positive definite within-class scatter matrix `S_W`, Fisher's
criterion is at most `⟪δ, S_W⁻¹ δ⟫` in every direction, where `δ = m₁ - m₀`. -/
theorem fisherCriterion_le (hS : (withinClassScatter z).PosDef) (w : EuclideanSpace ℝ ι) :
    fisherCriterion z w ≤
      euclideanQuadForm (withinClassScatter z)⁻¹ (classMean z true - classMean z false) := by
  rw [fisherCriterion_def]
  generalize classMean z true - classMean z false = δ
  have hq := hS.inv.posSemidef.euclideanQuadForm_nonneg δ
  obtain rfl | hw := eq_or_ne w 0
  · simpa using hq
  rw [div_le_iff₀ (hS.euclideanQuadForm_pos hw), mul_comm]
  simpa [euclideanQuadForm_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm δ.ofLp] using hS.dotProduct_sq_le_mul_inv w.ofLp δ.ofLp

/-- **The maximizers of Fisher's criterion.** For a positive definite within-class scatter
matrix `S_W` and `δ = m₁ - m₀ ≠ 0`, a nonzero direction `w` attains the bound `⟪δ, S_W⁻¹ δ⟫`
exactly when it is a nonzero multiple of `S_W⁻¹ δ`. -/
theorem fisherCriterion_eq_iff (hS : (withinClassScatter z).PosDef)
    (hδ : classMean z true - classMean z false ≠ 0) {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    fisherCriterion z w =
        euclideanQuadForm (withinClassScatter z)⁻¹ (classMean z true - classMean z false) ↔
      ∃ c : ℝ, c ≠ 0 ∧ w = c • (withinClassScatter z)⁻¹.toEuclideanLin
        (classMean z true - classMean z false) := by
  rw [fisherCriterion_def, div_eq_iff (hS.euclideanQuadForm_pos hw).ne', mul_comm]
  generalize classMean z true - classMean z false = δ at hδ ⊢
  have hδ' : δ.ofLp ≠ 0 := fun h ↦ hδ (WithLp.ofLp_injective 2 h)
  have key := hS.dotProduct_sq_eq_mul_inv_iff w.ofLp hδ'
  simp only [euclideanQuadForm_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm δ.ofLp w.ofLp]
  rw [key]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_, WithLp.ofLp_injective 2 (by simpa using hc)⟩
    rintro rfl
    exact hw (WithLp.ofLp_injective 2 (by simpa using hc))
  · rintro ⟨c, -, rfl⟩
    exact ⟨c, by simp⟩

/-- **Fisher's theorem.** If the feature space is nonzero and the within-class scatter matrix
`S_W` is positive definite, the largest value of Fisher's criterion over nonzero directions is
`⟪δ, S_W⁻¹ δ⟫`, where `δ = m₁ - m₀` is the difference of the class means; if moreover `δ ≠ 0`,
a nonzero direction attains it exactly when it is a nonzero multiple of `S_W⁻¹ δ`. -/
theorem fisherCriterion_isGreatest [Nonempty ι] (hS : (withinClassScatter z).PosDef) :
    IsGreatest {r : ℝ | ∃ w : EuclideanSpace ℝ ι, w ≠ 0 ∧ fisherCriterion z w = r}
        (euclideanQuadForm (withinClassScatter z)⁻¹ (classMean z true - classMean z false)) ∧
      (classMean z true - classMean z false ≠ 0 → ∀ w : EuclideanSpace ℝ ι, w ≠ 0 →
        (fisherCriterion z w =
            euclideanQuadForm (withinClassScatter z)⁻¹ (classMean z true - classMean z false) ↔
          ∃ c : ℝ, c ≠ 0 ∧ w = c • (withinClassScatter z)⁻¹.toEuclideanLin
            (classMean z true - classMean z false))) := by
  refine ⟨⟨?_, fun r ⟨w, _, hw⟩ ↦ hw ▸ fisherCriterion_le z hS w⟩,
    fun hδ w hw ↦ fisherCriterion_eq_iff z hS hδ hw⟩
  by_cases hδ : classMean z true - classMean z false = 0
  · -- Equal class means: the bound is `0`, the value at every nonzero direction.
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨EuclideanSpace.single i 1, by simp, by simp [fisherCriterion_def, hδ]⟩
  · -- Otherwise `S_W⁻¹ δ` is nonzero, as its inner product with `δ` is positive, and attains it.
    have hu : (withinClassScatter z)⁻¹.toEuclideanLin
        (classMean z true - classMean z false) ≠ 0 := by
      generalize classMean z true - classMean z false = δ at hδ
      intro h0
      have h0' : (withinClassScatter z)⁻¹ *ᵥ δ.ofLp = 0 := by
        simpa using congrArg WithLp.ofLp h0
      have hq := hS.inv.euclideanQuadForm_pos hδ
      rw [euclideanQuadForm_eq_dotProduct, h0', dotProduct_zero] at hq
      exact hq.false
    exact ⟨_, hu, (fisherCriterion_eq_iff z hS hδ hu).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩

end Criterion

end TauCeti.Statistics.DiscriminantAnalysis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.NormCoeff
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.HasSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# The Cauchy identity as a convergent series

The Cauchy identity `∑_μ s_μ(x) s_μ(y) = ∏_{i, j} (1 - xᵢ yⱼ)⁻¹` of formal power series is an
identity of absolutely convergent series for elements `xᵢ` and `yⱼ` of a normed field with
`‖xᵢ yⱼ‖ < 1`. In each degree it is `TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly`; since the
coefficients of Schur polynomials are natural numbers, the series of the norms is bounded by the
same series for `‖xᵢ‖` and `‖yⱼ‖`.

## Main results

* `TauCeti.hasSum_aeval_schurPoly_mul_aeval_schurPoly`,
  `TauCeti.hasSum_eval_diagramSchurPoly_mul_eval_diagramSchurPoly`: the Cauchy identity, as a sum
  over partitions and over Young diagrams.
* `TauCeti.hasSum_of_forall_eq_eval_diagramSchurPoly`: the same for a function on `ℤ^N` supported on
  the weakly decreasing vectors with nonnegative entries.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, §I.4.
-/

public section

open Filter Finset MvPolynomial Topology

namespace TauCeti

variable {R 𝕜 σ τ : Type*} [CommSemiring R] [NormedField 𝕜] [Algebra R 𝕜] [Fintype σ] [Fintype τ]

/-- **The Cauchy identity** as a convergent series:
`∑_μ s_μ(x) s_μ(y) = ∏_{i, j} (1 - xᵢ yⱼ)⁻¹` if `‖xᵢ yⱼ‖ < 1` for all `i` and `j`, where `μ` runs
over the partitions of all natural numbers. -/
theorem hasSum_aeval_schurPoly_mul_aeval_schurPoly {x : σ → 𝕜} {y : τ → 𝕜}
    (h : ∀ i j, ‖x i * y j‖ < 1) :
    HasSum (fun μ : Σ n : ℕ, n.Partition ↦
        aeval x (schurPoly σ R μ.2) * aeval y (schurPoly τ R μ.2))
      (∏ i, ∏ j, (1 - x i * y j)⁻¹) := by
  classical
  -- The coefficients of Schur polynomials are natural numbers.
  simp only [← map_schurPoly _ (algebraMap ℕ R), aeval_map_algebraMap]
  -- Absolute convergence: the partial sums of the norms are bounded by the identity for `‖xᵢ‖`,
  -- `‖yⱼ‖`.
  have hnorm : Summable fun μ : Σ n : ℕ, n.Partition ↦
      ‖aeval x (schurPoly σ ℕ μ.2) * aeval y (schurPoly τ ℕ μ.2)‖ := by
    have hreal := hasSum_aeval_hsymm (R := ℕ) (x := fun p : σ × τ ↦ ‖x p.1‖ * ‖y p.2‖)
      fun p ↦ by simpa using h p.1 p.2
    have hx (μ : Σ n : ℕ, n.Partition) := norm_aeval_le_aeval_norm (schurPoly σ ℕ μ.2) x
    have hy (μ : Σ n : ℕ, n.Partition) := norm_aeval_le_aeval_norm (schurPoly τ ℕ μ.2) y
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun μ ↦ norm_mul_le_of_le (hx μ) (hy μ))
      ((summable_sigma_of_nonneg fun μ ↦ ?_).2 ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩)
    · exact mul_nonneg ((norm_nonneg _).trans (hx μ)) ((norm_nonneg _).trans (hy μ))
    · simpa only [tsum_fintype, sum_aeval_schurPoly_mul_aeval_schurPoly] using hreal.summable
  have hsum := (hasSum_aeval_hsymm (R := ℕ) (x := fun p : σ × τ ↦ x p.1 * y p.2)
    fun p ↦ h p.1 p.2).tendsto_sum_nat
  simp only [Fintype.prod_prod_type, ← sum_aeval_schurPoly_mul_aeval_schurPoly] at hsum
  refine hasSum_of_subseq_of_summable hnorm (s := fun N ↦ (range N).sigma fun _ ↦ univ)
    (p := atTop) ?_ (by simpa only [sum_sigma] using hsum)
  refine tendsto_atTop_finset_of_monotone (fun M N hMN ↦ sigma_mono (range_mono hMN) fun _ ↦ le_rfl)
    fun μ ↦ ⟨μ.1 + 1, by simp⟩

/-- **The Cauchy identity** as a convergent series over Young diagrams:
`∑_μ s_μ(x) s_μ(y) = ∏_{i, j} (1 - xᵢ yⱼ)⁻¹` if `‖xᵢ yⱼ‖ < 1` for all `i` and `j`. -/
theorem hasSum_eval_diagramSchurPoly_mul_eval_diagramSchurPoly {M N : ℕ} {x : Fin M → 𝕜}
    {y : Fin N → 𝕜} (h : ∀ i j, ‖x i * y j‖ < 1) :
    HasSum (fun μ : YoungDiagram ↦
        eval x (diagramSchurPoly M 𝕜 μ) * eval y (diagramSchurPoly N 𝕜 μ))
      (∏ i, ∏ j, (1 - x i * y j)⁻¹) := by
  -- A Young diagram is a partition of its number of cells.
  let e : (Σ n : ℕ, n.Partition) ≃ YoungDiagram :=
    (Equiv.sigmaCongrRight fun _ ↦ YoungDiagram.equivPartition.symm).trans
      (Equiv.sigmaFiberEquiv YoungDiagram.card)
  have he (p : Σ n : ℕ, n.Partition) : e p = YoungDiagram.ofPartition p.2 := by
    simp [e, YoungDiagram.equivPartition]
  refine e.hasSum_iff.1 ?_
  convert hasSum_aeval_schurPoly_mul_aeval_schurPoly (R := 𝕜) h using 2 with p
  simp [he, schurPoly_eq_rename, rename_diagramSchurPoly, aeval_eq_eval]

/-- **The Cauchy identity as a sum over `ℤ^N`.** If `g` is supported on the weakly decreasing
vectors with nonnegative entries, and `g(λ) = C s_λ(x) s_λ(y)` for these, then the sum of `g` is
`C ∏_{i, j} (1 - xᵢ yⱼ)⁻¹`, provided that `‖xᵢ yⱼ‖ < 1` for all `i` and `j`. -/
theorem hasSum_of_forall_eq_eval_diagramSchurPoly {M N : ℕ} {x : Fin M → 𝕜} {y : Fin N → 𝕜}
    (hxy : ∀ i j, ‖x i * y j‖ < 1) {g : (Fin N → ℤ) → 𝕜} {C : 𝕜}
    (h0 : ∀ a, g a ≠ 0 → Antitone a ∧ ∀ i, 0 ≤ a i)
    (hg : ∀ l : DominantWeight N, l.IsPolynomial → g l.val =
      C * (eval x (diagramSchurPoly M 𝕜 l.shape) * eval y (diagramSchurPoly N 𝕜 l.shape))) :
    HasSum g (C * ∏ i, ∏ j, (1 - x i * y j)⁻¹) := by
  have hinj : Function.Injective fun μ : {μ : YoungDiagram // μ.colLen 0 ≤ N} ↦
      (weightOfShape N μ.val).val := by
    simpa only [Function.comp_def, shapeEquivPolynomialWeight_apply_coe] using
      Subtype.val_injective.comp
        (Subtype.val_injective.comp (shapeEquivPolynomialWeight N).injective)
  refine (hinj.hasSum_iff fun a ha ↦ ?_).1 ?_
  · by_contra hne
    obtain ⟨hanti, hpos⟩ := h0 a hne
    exact ha ⟨⟨_, DominantWeight.colLen_zero_shape_le ⟨a, hanti⟩⟩,
      congrArg Subtype.val (weightOfShape_shape
        ((DominantWeight.isPolynomial_def ⟨a, hanti⟩).2 hpos))⟩
  · have hsum := (hasSum_eval_diagramSchurPoly_mul_eval_diagramSchurPoly hxy).mul_left C
    refine ((hasSum_subtype_iff_of_support_subset (s := {μ | μ.colLen 0 ≤ N}) fun μ hμ ↦ ?_).2
      hsum).congr_fun fun μ ↦ ?_
    · by_contra hlt
      exact hμ (by simp [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.1 hlt)])
    · simp [hg _ (isPolynomial_weightOfShape N μ.val), shape_weightOfShape μ.property]

end TauCeti

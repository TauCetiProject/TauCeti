/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.StableNullspace

/-!
# The robust null space property on a fixed support

The robust null space property on a coordinate set `S` bounds the restricted ℓ¹ norm by
`ρ` times the norm off `S` plus `τ` times the Euclidean norm of the measurements. Unlike
the stable null space property, it controls all vectors, including those outside the kernel.

`Matrix.hasRobustNullspaceAt_iff` characterizes this property by a comparison inequality for
arbitrary vectors with possibly different measurements. This yields
`Matrix.restrictedL1Norm_sub_le_of_hasRobustNullspaceAt`, the ℓ¹ error bound for a feasible
minimizer of quadratically constrained basis pursuit, with constants
`2 (1 + ρ) / (1 - ρ)` and `4 τ / (1 - ρ)`.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Definition 4.17 and Theorems 4.19–4.20, pp. 86–87.

The comparison argument follows the support splitting in
`Matrix.hasStableNullspace_iff` and reuses `EuclideanSpace.restrictedL1Norm_compl_sub_le`.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- The robust null space property on `S`, with the ℓ¹ norm on the signal and the Euclidean
norm on the measurements: `‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁ + τ ‖A v‖` for every `v`. -/
def HasRobustNullspaceAt (A : Matrix m ι ℝ) (S : Finset ι) (ρ τ : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ ι,
    v.restrictedL1Norm S ≤ ρ * v.restrictedL1Norm Sᶜ + τ * ‖toEuclideanLin A v‖

/-- The defining inequality of the robust null space property on a fixed support. -/
theorem hasRobustNullspaceAt_def (A : Matrix m ι ℝ) (S : Finset ι) (ρ τ : ℝ) :
    A.HasRobustNullspaceAt S ρ τ ↔ ∀ v : EuclideanSpace ℝ ι,
      v.restrictedL1Norm S ≤ ρ * v.restrictedL1Norm Sᶜ + τ * ‖toEuclideanLin A v‖ :=
  Iff.rfl

/-- The robust null space property passes to larger constants. -/
theorem HasRobustNullspaceAt.mono {A : Matrix m ι ℝ} {S : Finset ι} {ρ τ ρ' τ' : ℝ}
    (hA : A.HasRobustNullspaceAt S ρ τ) (hρ : ρ ≤ ρ') (hτ : τ ≤ τ') :
    A.HasRobustNullspaceAt S ρ' τ' := by
  intro v
  exact (hA v).trans (add_le_add
    (mul_le_mul_of_nonneg_right hρ (v.restrictedL1Norm_nonneg _))
    (mul_le_mul_of_nonneg_right hτ (norm_nonneg _)))

/-- For `ρ ≥ -1`, the robust null space property passes to smaller supports. -/
theorem HasRobustNullspaceAt.anti {A : Matrix m ι ℝ} {S T : Finset ι} {ρ τ : ℝ}
    (hA : A.HasRobustNullspaceAt S ρ τ) (hρ : -1 ≤ ρ) (hTS : T ⊆ S) :
    A.HasRobustNullspaceAt T ρ τ := by
  intro v
  have hS := hA v
  have hST := v.restrictedL1Norm_mono hTS
  nlinarith [v.restrictedL1Norm_add_restrictedL1Norm_compl S,
    v.restrictedL1Norm_add_restrictedL1Norm_compl T]

/-- On the kernel the measurement term vanishes, so the robust property implies the stable
null space property with the same constant `ρ`, without a sign condition on `τ`. -/
theorem HasRobustNullspaceAt.hasStableNullspace {A : Matrix m ι ℝ} {S : Finset ι} {ρ τ : ℝ}
    (hA : A.HasRobustNullspaceAt S ρ τ) : A.HasStableNullspace S ρ := by
  refine (hasStableNullspace_def A S ρ).2 ?_
  intro v hv
  simpa only [hv, norm_zero, mul_zero, add_zero] using hA v

/-- The robust null space property is equivalent to the comparison inequality of
Foucart–Rauhut, Theorem 4.20. The range `-1 ≤ ρ < 1` includes the usual `0 ≤ ρ < 1`,
and no sign condition on `τ` is needed. -/
theorem hasRobustNullspaceAt_iff {A : Matrix m ι ℝ} {S : Finset ι} {ρ τ : ℝ}
    (hρ1 : -1 ≤ ρ) (hρ : ρ < 1) :
    A.HasRobustNullspaceAt S ρ τ ↔
      ∀ x z : EuclideanSpace ℝ ι,
        (z - x).restrictedL1Norm univ ≤
          (1 + ρ) / (1 - ρ) *
              (z.restrictedL1Norm univ - x.restrictedL1Norm univ + 2 * x.restrictedL1Norm Sᶜ) +
            2 * τ / (1 - ρ) * ‖toEuclideanLin A (z - x)‖ := by
  have hden : 0 < 1 - ρ := sub_pos.2 hρ
  constructor
  · intro hA x z
    have hS := hA (z - x)
    have hc := restrictedL1Norm_compl_sub_le x z S
    have hu := (z - x).restrictedL1Norm_add_restrictedL1Norm_compl S
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden]
    nlinarith
  · intro h v
    set xS : EuclideanSpace ℝ ι := WithLp.toLp 2 ((S : Set ι).indicator (WithLp.ofLp v))
    set xSc : EuclideanSpace ℝ ι := WithLp.toLp 2
      (((Sᶜ : Finset ι) : Set ι).indicator (WithLp.ofLp v))
    have hsplit : xSc - -xS = v := by
      ext j
      by_cases hj : j ∈ S <;> simp [xS, xSc, hj]
    have hcmp := h (-xS) xSc
    rw [hsplit, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      le_div_iff₀ hden] at hcmp
    have hSS : Sᶜ ∩ S = ∅ := by ext; simp
    simp only [xS, xSc, restrictedL1Norm_neg, restrictedL1Norm_toLp_indicator, univ_inter,
      hSS, restrictedL1Norm_empty, mul_zero, add_zero,
      ← v.restrictedL1Norm_add_restrictedL1Norm_compl S] at hcmp
    linarith

/-- Robust recovery in ℓ¹ (Foucart–Rauhut, Theorem 4.19). If the robust null space property
holds on every support of size at most `s`, a feasible ℓ¹ minimizer for measurements with
noise at most `η` has error at most
`2 (1 + ρ) / (1 - ρ) σ_s(x)₁ + 4 τ / (1 - ρ) η`. This includes `s = 0`. -/
theorem restrictedL1Norm_sub_le_of_hasRobustNullspaceAt {A : Matrix m ι ℝ} {s : ℕ}
    {ρ τ : ℝ} (hρ1 : -1 ≤ ρ) (hρ : ρ < 1) (hτ : 0 ≤ τ)
    (hA : ∀ S : Finset ι, #S ≤ s → A.HasRobustNullspaceAt S ρ τ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ m) {η : ℝ}
    (hx : ‖toEuclideanLin A x - y‖ ≤ η) {xs : EuclideanSpace ℝ ι}
    (hxs : ‖toEuclideanLin A xs - y‖ ≤ η)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ z.restrictedL1Norm univ)
      {z | ‖toEuclideanLin A z - y‖ ≤ η} xs) :
    (x - xs).restrictedL1Norm univ ≤
      2 * (1 + ρ) / (1 - ρ) * x.bestSparseL1Error s + 4 * τ / (1 - ρ) * η := by
  obtain ⟨S, hS, hσ⟩ := x.exists_restrictedL1Norm_compl_eq_bestSparseL1Error s
  have hcmp := (hasRobustNullspaceAt_iff hρ1 hρ).1 (hA S hS) x xs
  have hmin' := isMinOn_iff.1 hmin x hx
  have hAv : ‖toEuclideanLin A (xs - x)‖ ≤ 2 * η := by
    rw [map_sub]
    have hdist := dist_triangle (toEuclideanLin A xs) y (toEuclideanLin A x)
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev y] at hdist
    linarith
  have hcoef : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  have hnoise : 0 ≤ 2 * τ / (1 - ρ) := div_nonneg (by positivity) (by linarith)
  rw [← neg_sub, restrictedL1Norm_neg]
  refine hcmp.trans ?_
  calc
    _ ≤ (1 + ρ) / (1 - ρ) * (2 * x.restrictedL1Norm Sᶜ) +
        2 * τ / (1 - ρ) * (2 * η) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hcoef)
        (mul_le_mul_of_nonneg_left hAv hnoise)
    _ = _ := by rw [hσ]; ring

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Shape.Procrustes.Basic
public import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Procrustes distances and generalized Procrustes analysis

Configurations of points in `ℝᵐ` are given by the rows of matrices, and
`‖Z‖ = (∑ᵢⱼ Zᵢⱼ²)^(1/2)` is the size of a configuration `Z`. The partial Procrustes distance of
`Z₁` and `Z₂` is the least size of `Z₂ - Z₁ R` over the rotations `R ∈ SO(m)`, and the full
Procrustes distance is the least size of `Z₂ - β Z₁ R` over the rotations and the scales `β ≥ 0`.
Both depend only on the sizes and `c = procrustesCos Z₁ Z₂`, which can exceed one for arbitrary
configurations. For pre-shapes, `c = cos ρ` with `ρ = arccos c`. When `m ≠ 1`, the partial and
full distances of pre-shapes are `2 sin (ρ/2)` and `sin ρ`, respectively.

In dimension `m ≠ 1`, generalized Procrustes analysis superimposes a nonempty family of
pre-shapes `Zᵢ`, `i ∈ ι`, by scales `βᵢ ≥ 0`
with `∑ᵢ βᵢ² = |ι|` and rotations `Rᵢ`, such that the fits `βᵢ Zᵢ Rᵢ` have the least sum of squared
distances to their mean `M`. Then `M / ‖M‖` minimizes the sum of the squared full Procrustes
distances to the `Zᵢ` over all pre-shapes, and `βᵢ` is proportional to the Procrustes cosine of
`Zᵢ` and `M / ‖M‖`.

## Main definitions

* `Matrix.partialProcrustesDist`, `Matrix.fullProcrustesDist`: the two distances.
* `TauCeti.Matrix.gpaMean`, `TauCeti.Matrix.gpaObjective`: the mean of the scaled and rotated
  configurations and the sum of their squared distances to it.

Each definition has an unfolding lemma: `Matrix.partialProcrustesDist_def`,
`Matrix.fullProcrustesDist_def`, `TauCeti.Matrix.gpaMean_def` and `TauCeti.Matrix.gpaObjective_def`.

## Main results

* `Matrix.partialProcrustesDist_eq_sqrt`, `Matrix.fullProcrustesDist_eq_sqrt`: the distances of
  arbitrary configurations.
* `Matrix.isLeast_partialProcrustesDist`, `Matrix.isLeast_fullProcrustesDist`: optimal fits exist.
* `Matrix.partialProcrustesDist_comm`: the partial distance is symmetric.
* `Matrix.fullProcrustesDist_eq_iInf_partialProcrustesDist`: the full distance as an infimum of
  partial distances.
* `Matrix.IsPreshape.procrustesDist_eq` and `Matrix.IsPreshape.fullProcrustesDist_sq`
  give the distances of pre-shapes. `Matrix.IsPreshape.fullProcrustesDist_eq_sin` and
  `Matrix.IsPreshape.partialProcrustesDist_eq_two_mul_sin` express them in terms of `ρ`.
* `TauCeti.Matrix.card_smul_gpaMean`, `TauCeti.Matrix.gpaObjective_eq`,
  `TauCeti.Matrix.isPreshape_inv_smul_gpaMean`: the mean and objective of GPA.
* `TauCeti.Matrix.generalizedProcrustes_spec`: generalized Procrustes analysis.

## Implementation notes

Throughout the GPA argument, assume a nonempty family of pre-shapes in dimension `m ≠ 1` and
admissible scales `βᵢ ≥ 0` with `∑ᵢ βᵢ² = n = |ι|`. Then `gpaObjective Z β R = n - ‖T‖² / n`,
where `T` is the sum of the fits. For a pre-shape `μ`, put `A = ∑ᵢ cᵢ(μ)²`, where `cᵢ(μ)` is
the Procrustes cosine of `Zᵢ` and `μ`. If `A > 0`, scales proportional to these cosines and optimal
rotations onto `μ` give `‖T‖² ≥ n A` by Cauchy–Schwarz. If `A = 0`, unit scales suffice.
Conversely `‖T‖² ≤ n ∑ᵢ cᵢ(T / ‖T‖)²` for every admissible fit. Taking `μ` to be a sample
pre-shape gives `A ≥ 1`, so a minimizer has `T ≠ 0` and its normalization maximizes
`∑ᵢ cᵢ(μ)² = n - ∑ᵢ d_F(Zᵢ, μ)²`.

## References

* I. L. Dryden and K. V. Mardia, *Statistical Shape Analysis*, Wiley, 1998, Result 4.1, p. 61,
  Definition 4.13 and Result 4.2, p. 63, p. 64, Definition 5.3, p. 88, Definition 5.5 and
  Result 5.2, p. 89.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace Matrix

variable {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]

/-! ### The distances -/

/-- The **partial Procrustes distance** of two configurations of points in `ℝᵐ`, given by the rows
of `Z₁` and `Z₂`: the least size of `Z₂ - Z₁ R` over the rotations `R`. -/
def partialProcrustesDist (Z₁ Z₂ : Matrix k m ℝ) : ℝ :=
  ⨅ R : specialOrthogonalGroup m ℝ, √(∑ i, ∑ j, (Z₂ - Z₁ * (R : Matrix m m ℝ)) i j ^ 2)

/-- The partial Procrustes distance as an infimum over the rotations. -/
theorem partialProcrustesDist_def (Z₁ Z₂ : Matrix k m ℝ) :
    partialProcrustesDist Z₁ Z₂ =
      ⨅ R : specialOrthogonalGroup m ℝ, √(∑ i, ∑ j, (Z₂ - Z₁ * (R : Matrix m m ℝ)) i j ^ 2) :=
  (rfl)

/-- The **full Procrustes distance** of two configurations of points in `ℝᵐ`, given by the rows of
`Z₁` and `Z₂`: the least size of `Z₂ - β Z₁ R` over the scales `β ≥ 0` and the rotations `R`. -/
def fullProcrustesDist (Z₁ Z₂ : Matrix k m ℝ) : ℝ :=
  ⨅ (β : {β : ℝ // 0 ≤ β}) (R : specialOrthogonalGroup m ℝ),
    √(∑ i, ∑ j, (Z₂ - (β : ℝ) • (Z₁ * (R : Matrix m m ℝ))) i j ^ 2)

/-- The full Procrustes distance as an infimum over the scales and the rotations. -/
theorem fullProcrustesDist_def (Z₁ Z₂ : Matrix k m ℝ) :
    fullProcrustesDist Z₁ Z₂ = ⨅ (β : {β : ℝ // 0 ≤ β}) (R : specialOrthogonalGroup m ℝ),
      √(∑ i, ∑ j, (Z₂ - (β : ℝ) • (Z₁ * (R : Matrix m m ℝ))) i j ^ 2) :=
  (rfl)

/-- The full Procrustes distance is the infimum of the partial Procrustes distances over
nonnegative rescalings of the first configuration. -/
theorem fullProcrustesDist_eq_iInf_partialProcrustesDist (Z₁ Z₂ : Matrix k m ℝ) :
    fullProcrustesDist Z₁ Z₂ =
      ⨅ β : {β : ℝ // 0 ≤ β}, partialProcrustesDist ((β : ℝ) • Z₁) Z₂ := by
  simp only [fullProcrustesDist_def, partialProcrustesDist_def, Matrix.smul_mul]

/-- The least size of `Z₂ - Z₁ R`, through the Procrustes cosine. -/
private theorem isLeast_sqrt_sub_two_mul_procrustesCos (Z₁ Z₂ : Matrix k m ℝ) :
    IsLeast (Set.range fun R : specialOrthogonalGroup m ℝ ↦
      √(∑ i, ∑ j, (Z₂ - Z₁ * (R : Matrix m m ℝ)) i j ^ 2))
      √(∑ i, ∑ j, Z₁ i j ^ 2 + ∑ i, ∑ j, Z₂ i j ^ 2 - 2 * procrustesCos Z₁ Z₂) := by
  obtain ⟨⟨R, hR⟩, hmax⟩ := isGreatest_procrustesCos Z₁ Z₂
  refine ⟨⟨R, ?_⟩, ?_⟩
  · simp only at hR ⊢
    rw [sum_sum_sq_sub_mul _ _ ((mem_orthogonalGroup_iff m ℝ).1 R.property.1), hR,
      add_comm (∑ i, ∑ j, Z₂ i j ^ 2)]
  · rintro _ ⟨Q, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    rw [sum_sum_sq_sub_mul _ _ ((mem_orthogonalGroup_iff m ℝ).1 Q.property.1)]
    linarith [hmax ⟨Q, rfl⟩]

/-- The partial Procrustes distance is `(‖Z₁‖² + ‖Z₂‖² - 2c)^(1/2)`, where
`c = procrustesCos Z₁ Z₂`. -/
theorem partialProcrustesDist_eq_sqrt (Z₁ Z₂ : Matrix k m ℝ) :
    partialProcrustesDist Z₁ Z₂ =
      √(∑ i, ∑ j, Z₁ i j ^ 2 + ∑ i, ∑ j, Z₂ i j ^ 2 - 2 * procrustesCos Z₁ Z₂) :=
  (isLeast_sqrt_sub_two_mul_procrustesCos Z₁ Z₂).csInf_eq

/-- The infimum in the definition of the partial Procrustes distance is attained. -/
theorem isLeast_partialProcrustesDist (Z₁ Z₂ : Matrix k m ℝ) :
    IsLeast (Set.range fun R : specialOrthogonalGroup m ℝ ↦
      √(∑ i, ∑ j, (Z₂ - Z₁ * (R : Matrix m m ℝ)) i j ^ 2)) (partialProcrustesDist Z₁ Z₂) := by
  rw [partialProcrustesDist_eq_sqrt]
  exact isLeast_sqrt_sub_two_mul_procrustesCos Z₁ Z₂

/-- The partial Procrustes distance is symmetric. -/
theorem partialProcrustesDist_comm (Z₁ Z₂ : Matrix k m ℝ) :
    partialProcrustesDist Z₁ Z₂ = partialProcrustesDist Z₂ Z₁ := by
  rw [partialProcrustesDist_eq_sqrt, partialProcrustesDist_eq_sqrt, procrustesCos_comm,
    add_comm (∑ i, ∑ j, Z₁ i j ^ 2)]

/-- Minimizing the partial distance over nonnegative scales gives the full-distance formula. -/
private theorem isLeast_partialProcrustesDist_smul (Z₁ Z₂ : Matrix k m ℝ) :
    IsLeast (Set.range fun β : {β : ℝ // 0 ≤ β} ↦ partialProcrustesDist ((β : ℝ) • Z₁) Z₂)
      √(∑ i, ∑ j, Z₂ i j ^ 2 - max (procrustesCos Z₁ Z₂) 0 ^ 2 / ∑ i, ∑ j, Z₁ i j ^ 2) := by
  set c := procrustesCos Z₁ Z₂ with hc
  set S := ∑ i, ∑ j, Z₁ i j ^ 2
  have hS₀ : 0 ≤ S := by positivity
  have hd {β : ℝ} (hβ : 0 ≤ β) : partialProcrustesDist (β • Z₁) Z₂ =
      √(β ^ 2 * S + ∑ i, ∑ j, Z₂ i j ^ 2 - 2 * (β * c)) := by
    rw [partialProcrustesDist_eq_sqrt, procrustesCos_smul_left hβ, sum_sum_smul_sq]
  have hSc (h : S = 0) : c = 0 := by
    have hZ : Z₁ = 0 := by_contra fun hZ ↦ (Z₁.sum_sum_sq_pos hZ).ne' h
    rw [hc, hZ, procrustesCos_zero_left]
  refine ⟨⟨⟨max c 0 / S, by positivity⟩, (hd (by positivity)).trans ?_⟩, ?_⟩
  · have hcc : c * max c 0 = max c 0 ^ 2 := by
      rcases le_total c 0 with h | h <;> simp [h, sq]
    have hdiv : max c 0 / S * c = max c 0 ^ 2 / S := by rw [div_mul_eq_mul_div, mul_comm, hcc]
    rw [hdiv]
    congr 1
    rcases eq_or_ne S 0 with h | h
    · simp [h]
    · field_simp
      ring
  · rintro _ ⟨β, rfl⟩
    refine (Real.sqrt_le_sqrt ?_).trans_eq (hd β.property).symm
    rcases hS₀.eq_or_lt' with h | h
    · simp [h, hSc h]
    · have h₁ : (β : ℝ) * c ≤ β * max c 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) β.property
      have h₂ := two_mul_le_add_mul_sq (a := (β : ℝ)) (b := max c 0) h
      rw [inv_mul_eq_div] at h₂
      linarith

/-- The full Procrustes distance is `(‖Z₂‖² - (max c 0)² / ‖Z₁‖²)^(1/2)`, where
`c = procrustesCos Z₁ Z₂`. Only in dimension one can `c` be negative, by
`Matrix.procrustesCos_nonneg`. For `Z₁ = 0` the quotient is `0 / 0 = 0`. -/
theorem fullProcrustesDist_eq_sqrt (Z₁ Z₂ : Matrix k m ℝ) :
    fullProcrustesDist Z₁ Z₂ =
      √(∑ i, ∑ j, Z₂ i j ^ 2 - max (procrustesCos Z₁ Z₂) 0 ^ 2 / ∑ i, ∑ j, Z₁ i j ^ 2) := by
  rw [fullProcrustesDist_eq_iInf_partialProcrustesDist]
  exact (isLeast_partialProcrustesDist_smul Z₁ Z₂).csInf_eq

/-- Some nonnegative scale and rotation attain the full Procrustes distance. -/
theorem isLeast_fullProcrustesDist (Z₁ Z₂ : Matrix k m ℝ) :
    IsLeast (Set.range fun p : {β : ℝ // 0 ≤ β} × specialOrthogonalGroup m ℝ ↦
      √(∑ i, ∑ j, (Z₂ - (p.1 : ℝ) • (Z₁ * (p.2 : Matrix m m ℝ))) i j ^ 2))
      (fullProcrustesDist Z₁ Z₂) := by
  rw [fullProcrustesDist_eq_sqrt]
  obtain ⟨⟨β, hβ⟩, hmin⟩ := isLeast_partialProcrustesDist_smul Z₁ Z₂
  constructor
  · obtain ⟨R, hR⟩ := (isLeast_partialProcrustesDist ((β : ℝ) • Z₁) Z₂).1
    exact ⟨(β, R), by simpa only [Matrix.smul_mul] using hR.trans hβ⟩
  · rintro _ ⟨⟨γ, Q⟩, rfl⟩
    refine (hmin ⟨γ, rfl⟩).trans ?_
    simpa only [Matrix.smul_mul] using (isLeast_partialProcrustesDist ((γ : ℝ) • Z₁) Z₂).2
      ⟨Q, rfl⟩

/-- The partial Procrustes distance is nonnegative. -/
theorem partialProcrustesDist_nonneg (Z₁ Z₂ : Matrix k m ℝ) :
    0 ≤ partialProcrustesDist Z₁ Z₂ := by
  rw [partialProcrustesDist_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- The full Procrustes distance is nonnegative. -/
theorem fullProcrustesDist_nonneg (Z₁ Z₂ : Matrix k m ℝ) :
    0 ≤ fullProcrustesDist Z₁ Z₂ := by
  rw [fullProcrustesDist_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- The squared partial distance is the sum of squared sizes minus twice the cosine. -/
theorem partialProcrustesDist_sq (Z₁ Z₂ : Matrix k m ℝ) :
    partialProcrustesDist Z₁ Z₂ ^ 2 =
      ∑ i, ∑ j, Z₁ i j ^ 2 + ∑ i, ∑ j, Z₂ i j ^ 2 - 2 * procrustesCos Z₁ Z₂ := by
  rw [partialProcrustesDist_eq_sqrt, Real.sq_sqrt (sub_nonneg.mpr (two_mul_procrustesCos_le _ _))]

/-- Joint nonnegative scaling scales the partial distance by the same factor. -/
theorem partialProcrustesDist_smul_smul {β : ℝ} (hβ : 0 ≤ β) (Z₁ Z₂ : Matrix k m ℝ) :
    partialProcrustesDist (β • Z₁) (β • Z₂) = β * partialProcrustesDist Z₁ Z₂ := by
  rw [partialProcrustesDist_eq_sqrt, partialProcrustesDist_eq_sqrt, sum_sum_smul_sq,
    sum_sum_smul_sq, procrustesCos_smul_left hβ, procrustesCos_smul_right hβ,
    ← mul_assoc β β, ← sq, mul_left_comm 2 (β ^ 2), ← mul_add, ← mul_sub,
    Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]

/-- Positive scaling of the fitted configuration preserves the full distance. -/
theorem fullProcrustesDist_smul_left {β : ℝ} (hβ : 0 < β) (Z₁ Z₂ : Matrix k m ℝ) :
    fullProcrustesDist (β • Z₁) Z₂ = fullProcrustesDist Z₁ Z₂ := by
  rw [fullProcrustesDist_eq_sqrt, sum_sum_smul_sq,
    procrustesCos_smul_left hβ.le, ← mul_zero β, ← mul_max_of_nonneg _ _ hβ.le, mul_pow,
    fullProcrustesDist_eq_sqrt,
    mul_div_mul_left _ _ (pow_ne_zero 2 hβ.ne')]

/-- Nonnegative scaling of the target scales the full distance by the same factor. -/
theorem fullProcrustesDist_smul_right {β : ℝ} (hβ : 0 ≤ β) (Z₁ Z₂ : Matrix k m ℝ) :
    fullProcrustesDist Z₁ (β • Z₂) = β * fullProcrustesDist Z₁ Z₂ := by
  rw [fullProcrustesDist_eq_sqrt, sum_sum_smul_sq,
    procrustesCos_smul_right hβ, ← mul_zero β, ← mul_max_of_nonneg _ _ hβ, mul_pow,
    fullProcrustesDist_eq_sqrt,
    mul_div_assoc, ← mul_sub, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ]

/-- The partial distance from zero is the target size. -/
@[simp]
theorem partialProcrustesDist_zero_left (Z : Matrix k m ℝ) :
    partialProcrustesDist 0 Z = √(∑ i, ∑ j, Z i j ^ 2) := by
  simp [partialProcrustesDist_eq_sqrt]

/-- The partial distance to zero is the size of the fitted configuration. -/
@[simp]
theorem partialProcrustesDist_zero_right (Z : Matrix k m ℝ) :
    partialProcrustesDist Z 0 = √(∑ i, ∑ j, Z i j ^ 2) := by
  rw [partialProcrustesDist_comm, partialProcrustesDist_zero_left]

/-- The full distance from zero is the target size. -/
@[simp]
theorem fullProcrustesDist_zero_left (Z : Matrix k m ℝ) :
    fullProcrustesDist 0 Z = √(∑ i, ∑ j, Z i j ^ 2) := by
  simp [fullProcrustesDist_eq_sqrt]

/-- A zero scale gives an exact fit to the zero target. -/
@[simp]
theorem fullProcrustesDist_zero_right (Z : Matrix k m ℝ) : fullProcrustesDist Z 0 = 0 := by
  simp [fullProcrustesDist_eq_sqrt]

/-- The partial distance from a configuration to itself is zero. -/
@[simp]
theorem partialProcrustesDist_self (Z : Matrix k m ℝ) : partialProcrustesDist Z Z = 0 := by
  rw [partialProcrustesDist_eq_sqrt, procrustesCos_self, ← two_mul, sub_self, Real.sqrt_zero]

/-- Rotating the first configuration preserves the partial distance. -/
@[simp]
theorem partialProcrustesDist_mul_left (Z₁ Z₂ : Matrix k m ℝ)
    (R : specialOrthogonalGroup m ℝ) :
    partialProcrustesDist (Z₁ * (R : Matrix m m ℝ)) Z₂ = partialProcrustesDist Z₁ Z₂ := by
  rw [partialProcrustesDist_eq_sqrt, partialProcrustesDist_eq_sqrt,
    ← procrustesCos_self (Z₁ * (R : Matrix m m ℝ)), procrustesCos_mul_left,
    procrustesCos_mul_right, procrustesCos_self, procrustesCos_mul_left]

/-- Rotating the second configuration preserves the partial distance. -/
@[simp]
theorem partialProcrustesDist_mul_right (Z₁ Z₂ : Matrix k m ℝ)
    (R : specialOrthogonalGroup m ℝ) :
    partialProcrustesDist Z₁ (Z₂ * (R : Matrix m m ℝ)) = partialProcrustesDist Z₁ Z₂ := by
  rw [partialProcrustesDist_comm, partialProcrustesDist_mul_left, partialProcrustesDist_comm]

/-- The full distance from a configuration to itself is zero. -/
@[simp]
theorem fullProcrustesDist_self (Z : Matrix k m ℝ) : fullProcrustesDist Z Z = 0 := by
  rw [fullProcrustesDist_eq_sqrt, procrustesCos_self, max_eq_left (by positivity),
    sq (∑ i, ∑ j, Z i j ^ 2), mul_self_div_self, sub_self, Real.sqrt_zero]

/-- Rotating the first configuration preserves the full distance. -/
@[simp]
theorem fullProcrustesDist_mul_left (Z₁ Z₂ : Matrix k m ℝ)
    (R : specialOrthogonalGroup m ℝ) :
    fullProcrustesDist (Z₁ * (R : Matrix m m ℝ)) Z₂ = fullProcrustesDist Z₁ Z₂ := by
  simp only [fullProcrustesDist_eq_iInf_partialProcrustesDist, ← Matrix.smul_mul,
    partialProcrustesDist_mul_left]

/-- Rotating the second configuration preserves the full distance. -/
@[simp]
theorem fullProcrustesDist_mul_right (Z₁ Z₂ : Matrix k m ℝ)
    (R : specialOrthogonalGroup m ℝ) :
    fullProcrustesDist Z₁ (Z₂ * (R : Matrix m m ℝ)) = fullProcrustesDist Z₁ Z₂ := by
  simp only [fullProcrustesDist_eq_iInf_partialProcrustesDist, partialProcrustesDist_mul_right]

/-! ### Pre-shapes -/

namespace IsPreshape

variable {Z₁ Z₂ : Matrix k m ℝ}

/-- The full distance is symmetric on pre-shapes in every dimension. -/
theorem fullProcrustesDist_comm (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂) :
    fullProcrustesDist Z₁ Z₂ = fullProcrustesDist Z₂ Z₁ := by
  rw [fullProcrustesDist_eq_sqrt, fullProcrustesDist_eq_sqrt, h₁.sum_sum_sq_eq_one,
    h₂.sum_sum_sq_eq_one, procrustesCos_comm]

/-- **Procrustes distances of pre-shapes.** For two pre-shapes with Procrustes cosine `cos ρ`, in
every dimension except one, `cos ρ ≤ 1`, the full Procrustes distance is `(1 - cos² ρ)^(1/2)` and
the partial Procrustes distance is `(2 - 2 cos ρ)^(1/2)`. -/
theorem procrustesDist_eq (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂) (hm : Fintype.card m ≠ 1) :
    procrustesCos Z₁ Z₂ ≤ 1 ∧
      fullProcrustesDist Z₁ Z₂ = √(1 - procrustesCos Z₁ Z₂ ^ 2) ∧
      partialProcrustesDist Z₁ Z₂ = √(2 - 2 * procrustesCos Z₁ Z₂) := by
  refine ⟨h₁.procrustesCos_le_one h₂, ?_, ?_⟩
  · rw [fullProcrustesDist_eq_sqrt, h₁.sum_sum_sq_eq_one, h₂.sum_sum_sq_eq_one,
      max_eq_left (procrustesCos_nonneg Z₁ Z₂ hm), div_one]
  · rw [partialProcrustesDist_eq_sqrt, h₁.sum_sum_sq_eq_one, h₂.sum_sum_sq_eq_one,
      one_add_one_eq_two]

/-- The squared full Procrustes distance of two pre-shapes is `1 - cos² ρ`, in every dimension
except one. -/
theorem fullProcrustesDist_sq (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂)
    (hm : Fintype.card m ≠ 1) :
    fullProcrustesDist Z₁ Z₂ ^ 2 = 1 - procrustesCos Z₁ Z₂ ^ 2 := by
  rw [(h₁.procrustesDist_eq h₂ hm).2.1, Real.sq_sqrt]
  exact sub_nonneg.2 (pow_le_one₀ (procrustesCos_nonneg _ _ hm) (h₁.procrustesCos_le_one h₂))

/-- The full Procrustes distance of two pre-shapes is `sin ρ`, for the angle `ρ ∈ [0, π/2]` whose
cosine is the Procrustes cosine. The dimension must not be one. -/
theorem fullProcrustesDist_eq_sin (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂)
    (hm : Fintype.card m ≠ 1) :
    fullProcrustesDist Z₁ Z₂ = Real.sin (Real.arccos (procrustesCos Z₁ Z₂)) := by
  rw [(h₁.procrustesDist_eq h₂ hm).2.1, Real.sin_arccos]

/-- The partial Procrustes distance of two pre-shapes is `2 sin (ρ/2)`, for the angle `ρ ∈ [0, π]`
whose cosine is the Procrustes cosine. -/
theorem partialProcrustesDist_eq_two_mul_sin (h₁ : IsPreshape Z₁) (h₂ : IsPreshape Z₂) :
    partialProcrustesDist Z₁ Z₂ = 2 * Real.sin (Real.arccos (procrustesCos Z₁ Z₂) / 2) := by
  have hle := h₁.procrustesCos_le_one h₂
  rw [Real.sin_half_eq_sqrt (Real.arccos_nonneg _)
      ((Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])),
    Real.cos_arccos (h₁.neg_one_le_procrustesCos h₂) hle,
    partialProcrustesDist_eq_sqrt, h₁.sum_sum_sq_eq_one, h₂.sum_sum_sq_eq_one,
    show (1 : ℝ) + 1 - 2 * procrustesCos Z₁ Z₂ = 2 ^ 2 * ((1 - procrustesCos Z₁ Z₂) / 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

end IsPreshape

/-! ### Generalized Procrustes analysis -/

end Matrix

open Matrix

namespace TauCeti.Matrix

variable {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m]

variable {ι : Type*} [Fintype ι]

section Mean

omit [Fintype k]

/-- The mean `|ι|⁻¹ ∑ᵢ βᵢ Zᵢ Rᵢ` of the configurations `Zᵢ`, `i ∈ ι`, scaled by `βᵢ` and rotated
by `Rᵢ`. -/
def gpaMean (Z : ι → Matrix k m ℝ) (β : ι → ℝ) (R : ι → specialOrthogonalGroup m ℝ) :
    Matrix k m ℝ :=
  finiteMean ℝ (fun i ↦ β i • (Z i * (R i : Matrix m m ℝ)))

/-- The defining formula of `TauCeti.Matrix.gpaMean`. -/
theorem gpaMean_def (Z : ι → Matrix k m ℝ) (β : ι → ℝ) (R : ι → specialOrthogonalGroup m ℝ) :
    gpaMean Z β R = (Fintype.card ι : ℝ)⁻¹ • ∑ i, β i • (Z i * (R i : Matrix m m ℝ)) :=
  finiteMean_eq_inv_smul_sum _

/-- `|ι|` times the mean is the sum of the scaled and rotated configurations. -/
theorem card_smul_gpaMean (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) :
    (Fintype.card ι : ℝ) • gpaMean Z β R = ∑ i, β i • (Z i * (R i : Matrix m m ℝ)) := by
  exact (sum_eq_card_smul_finiteMean (R := ℝ) (fun i ↦ β i • (Z i * (R i : Matrix m m ℝ)))).symm

/-- A common rotation of the fits rotates their mean by the same rotation. -/
theorem gpaMean_mul_right (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) (Q : specialOrthogonalGroup m ℝ) :
    gpaMean Z β (fun i ↦ R i * Q) = gpaMean Z β R * (Q : Matrix m m ℝ) := by
  simp [gpaMean_def, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_assoc]

end Mean

/-- The generalized Procrustes objective `∑ᵢ ‖βᵢ Zᵢ Rᵢ - M‖²`, the sum of the squared distances
of the scaled and rotated configurations to their mean `M = gpaMean Z β R`. -/
def gpaObjective (Z : ι → Matrix k m ℝ) (β : ι → ℝ) (R : ι → specialOrthogonalGroup m ℝ) : ℝ :=
  ∑ i, ∑ a, ∑ b, (β i • (Z i * (R i : Matrix m m ℝ)) - gpaMean Z β R) a b ^ 2

/-- The defining formula of `TauCeti.Matrix.gpaObjective`. -/
theorem gpaObjective_def (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) : gpaObjective Z β R =
      ∑ i, ∑ a, ∑ b, (β i • (Z i * (R i : Matrix m m ℝ)) - gpaMean Z β R) a b ^ 2 :=
  (rfl)

end TauCeti.Matrix

namespace Matrix

open TauCeti.Matrix

variable {k m ι : Type*} [Fintype k] [Fintype m] [DecidableEq m] [Fintype ι]

/-- The pairing of `|ι| M` with a configuration `μ`. -/
private theorem card_mul_trace_gpaMean (μ : Matrix k m ℝ) (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) :
    Fintype.card ι * (μᵀ * gpaMean Z β R).trace =
      ∑ i, β i * (μᵀ * Z i * (R i : Matrix m m ℝ)).trace := by
  rw [← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, card_smul_gpaMean, Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]

end Matrix

namespace TauCeti.Matrix

variable {k m ι : Type*} [Fintype k] [Fintype m] [DecidableEq m] [Fintype ι]

/-- The generalized Procrustes objective is the sum of the squared sizes `βᵢ² ‖Zᵢ‖²` minus `|ι|`
times the squared size of the mean. -/
theorem gpaObjective_eq (Z : ι → Matrix k m ℝ) (β : ι → ℝ) (R : ι → specialOrthogonalGroup m ℝ) :
    gpaObjective Z β R = ∑ i, β i ^ 2 * ∑ a, ∑ b, Z i a b ^ 2 -
      Fintype.card ι * ∑ a, ∑ b, gpaMean Z β R a b ^ 2 := by
  set M := gpaMean Z β R with hM
  have hi (i : ι) : ∑ a, ∑ b, (β i • (Z i * (R i : Matrix m m ℝ)) - M) a b ^ 2 =
      β i ^ 2 * ∑ a, ∑ b, Z i a b ^ 2 + ∑ a, ∑ b, M a b ^ 2 -
        2 * (β i * (Mᵀ * Z i * (R i : Matrix m m ℝ)).trace) := by
    have h := sum_sum_sq_sub_mul (β i • Z i) M ((mem_orthogonalGroup_iff m ℝ).1 (R i).property.1)
    rw [sum_sum_smul_sq] at h
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul] at h
    rw [add_comm (β i ^ 2 * _), ← h]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, sub_sq_comm]
  rw [gpaObjective_def, sum_congr rfl fun i _ ↦ hi i, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← card_mul_trace_gpaMean, ← hM, trace_transpose_mul_eq_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← sq]
  ring

/-- The generalized Procrustes objective is nonnegative. -/
theorem gpaObjective_nonneg (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) : 0 ≤ gpaObjective Z β R := by
  rw [gpaObjective_def]
  positivity

/-- A common rotation of the fits preserves the generalized Procrustes objective. -/
@[simp]
theorem gpaObjective_mul_right (Z : ι → Matrix k m ℝ) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) (Q : specialOrthogonalGroup m ℝ) :
    gpaObjective Z β (fun i ↦ R i * Q) = gpaObjective Z β R := by
  rw [gpaObjective_eq, gpaObjective_eq, gpaMean_mul_right,
    ← procrustesCos_self (gpaMean Z β R * (Q : Matrix m m ℝ)), procrustesCos_mul_left,
    procrustesCos_mul_right, procrustesCos_self]

/-- For a pre-shape `μ`, some admissible scales and rotations have a mean of squared size at least
`|ι|⁻¹ ∑ᵢ procrustesCos (Z i) μ ^ 2`. -/
private theorem exists_sum_procrustesCos_sq_le (hm : Fintype.card m ≠ 1)
    (Z : ι → Matrix k m ℝ) {μ : Matrix k m ℝ} (hμ : IsPreshape μ) :
    ∃ (β : ι → ℝ) (R : ι → specialOrthogonalGroup m ℝ), (∀ i, 0 ≤ β i) ∧
      ∑ i, β i ^ 2 = Fintype.card ι ∧ ∑ i, procrustesCos (Z i) μ ^ 2 ≤
        Fintype.card ι * ∑ a, ∑ b, gpaMean Z β R a b ^ 2 := by
  set A := ∑ i, procrustesCos (Z i) μ ^ 2 with hA
  rcases (by positivity : 0 ≤ A).eq_or_lt' with h | h
  · refine ⟨1, 1, fun _ ↦ zero_le_one, by simp, ?_⟩
    rw [h]
    positivity
  have hn : (0 : ℝ) < Fintype.card ι := by
    refine Nat.cast_pos.2 (Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun hι ↦ h.ne' ?_))
    rw [hA, univ_eq_empty, sum_empty]
  choose R hR using fun i ↦ (isGreatest_procrustesCos (Z i) μ).1
  have ht : √(Fintype.card ι / A) ^ 2 * A = Fintype.card ι := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']
  refine ⟨fun i ↦ √(Fintype.card ι / A) * procrustesCos (Z i) μ, R,
    fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (procrustesCos_nonneg _ _ hm), ?_, ?_⟩
  · simp only [mul_pow, ← mul_sum, ← hA, ht]
  set M := gpaMean Z _ R with hM
  have hT : Fintype.card ι * (μᵀ * M).trace = √(Fintype.card ι / A) * A := by
    rw [hM, card_mul_trace_gpaMean, hA, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only at hR
    rw [hR i]
    ring
  have hCS : (μᵀ * M).trace ^ 2 ≤ ∑ a, ∑ b, M a b ^ 2 := by
    rw [← one_mul (∑ a, _), ← hμ.sum_sum_sq_eq_one]
    simpa only [trace_transpose_mul_eq_sum, Fintype.sum_prod_type] using
      sum_mul_sq_le_sq_mul_sq univ (fun p : k × m ↦ μ p.1 p.2) fun p ↦ M p.1 p.2
  have h₁ : Fintype.card ι * A ≤ Fintype.card ι * (Fintype.card ι * ∑ a, ∑ b, M a b ^ 2) :=
    calc Fintype.card ι * A = √(Fintype.card ι / A) ^ 2 * A * A := by rw [ht]
      _ = (Fintype.card ι * (μᵀ * M).trace) ^ 2 := by rw [hT]; ring
      _ = Fintype.card ι * (Fintype.card ι * (μᵀ * M).trace ^ 2) := by ring
      _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_left h₁ hn

/-- The mean of scaled and rotated pre-shapes is centred, so it is a pre-shape after division by
its size, unless it is `0`. -/
theorem isPreshape_inv_smul_gpaMean {Z : ι → Matrix k m ℝ} (hZ : ∀ i, IsPreshape (Z i)) (β : ι → ℝ)
    (R : ι → specialOrthogonalGroup m ℝ) (h : gpaMean Z β R ≠ 0) :
    IsPreshape ((√(∑ a, ∑ b, gpaMean Z β R a b ^ 2))⁻¹ • gpaMean Z β R) where
  sum_apply_eq_zero j := by
    have h₀ (i : ι) : ∑ a, (Z i * (R i : Matrix m m ℝ)) a j = 0 :=
      ((hZ i).mul_of_mem_orthogonalGroup (R i).property.1).sum_apply_eq_zero j
    have h₁ : ∑ a, gpaMean Z β R a j = (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, β i * ∑ a, (Z i * (R i : Matrix m m ℝ)) a j := by
      simp only [gpaMean_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum]
      exact sum_comm
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum, h₁, h₀, mul_zero, sum_const_zero]
  sum_sum_sq_eq_one := by
    rw [sum_sum_smul_sq, inv_pow, Real.sq_sqrt (by positivity),
      inv_mul_cancel₀ ((gpaMean Z β R).sum_sum_sq_pos h).ne']

/-- For scales `βᵢ ≥ 0`, the size of the mean `M` is at most the mean of
`βᵢ * procrustesCos (Z i) (‖M‖⁻¹ • M)`. -/
private theorem card_mul_sqrt_le_sum_mul_procrustesCos (Z : ι → Matrix k m ℝ) {β : ι → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (R : ι → specialOrthogonalGroup m ℝ) :
    Fintype.card ι * √(∑ a, ∑ b, gpaMean Z β R a b ^ 2) ≤ ∑ i, β i * procrustesCos (Z i)
      ((√(∑ a, ∑ b, gpaMean Z β R a b ^ 2))⁻¹ • gpaMean Z β R) := by
  set M := gpaMean Z β R
  set s := √(∑ a, ∑ b, M a b ^ 2) with hs
  have hss : (Mᵀ * M).trace = s * s := by
    rw [hs, Real.mul_self_sqrt (by positivity), trace_transpose_mul_eq_sum]
    simp only [sq]
  have h : ((s⁻¹ • M)ᵀ * M).trace = s := by
    rw [transpose_smul, Matrix.smul_mul, trace_smul, hss, smul_eq_mul]
    rw [← mul_assoc, inv_mul_mul_self]
  calc Fintype.card ι * s = Fintype.card ι * ((s⁻¹ • M)ᵀ * M).trace := by rw [h]
    _ = ∑ i, β i * ((s⁻¹ • M)ᵀ * Z i * (R i : Matrix m m ℝ)).trace := card_mul_trace_gpaMean _ Z β R
    _ ≤ _ := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      ((isGreatest_procrustesCos (Z i) (s⁻¹ • M)).2 ⟨R i, rfl⟩) (hβ i)

/-- **Generalized Procrustes analysis.** For a nonempty family of pre-shapes, let `(β, R)`
minimize the objective for `Zᵢ`, `i ∈ ι`, over scales `βᵢ ≥ 0` with `∑ᵢ βᵢ² = |ι|` and rotations
`Rᵢ`, in a dimension other than one.
Then the mean `M` of the fits is not `0`, its normalization `M / ‖M‖` minimizes the sum
of the squared full Procrustes distances to the `Zᵢ` over all pre-shapes, and
`βᵢ = ‖M‖⁻¹ cos ρ(Zᵢ, M / ‖M‖)`. -/
theorem generalizedProcrustes_spec [Nonempty ι] (hm : Fintype.card m ≠ 1) {Z : ι → Matrix k m ℝ}
    (hZ : ∀ i, IsPreshape (Z i)) {β : ι → ℝ} {R : ι → specialOrthogonalGroup m ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hβn : ∑ i, β i ^ 2 = Fintype.card ι)
    (hmin : ∀ (β' : ι → ℝ) (R' : ι → specialOrthogonalGroup m ℝ), (∀ i, 0 ≤ β' i) →
      ∑ i, β' i ^ 2 = Fintype.card ι → gpaObjective Z β R ≤ gpaObjective Z β' R') :
    gpaMean Z β R ≠ 0 ∧
      IsMinOn (fun μ ↦ ∑ i, fullProcrustesDist (Z i) μ ^ 2) {μ | IsPreshape μ}
        ((√(∑ a, ∑ b, gpaMean Z β R a b ^ 2))⁻¹ • gpaMean Z β R) ∧
      ∀ i, β i = (√(∑ a, ∑ b, gpaMean Z β R a b ^ 2))⁻¹ * procrustesCos (Z i)
        ((√(∑ a, ∑ b, gpaMean Z β R a b ^ 2))⁻¹ • gpaMean Z β R) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- The mean of a minimizer has the largest size.
  have hle {μ : Matrix k m ℝ} (hμ : IsPreshape μ) : ∑ i, procrustesCos (Z i) μ ^ 2 ≤
      Fintype.card ι * ∑ a, ∑ b, gpaMean Z β R a b ^ 2 := by
    obtain ⟨β', R', hβ', hβn', h⟩ := exists_sum_procrustesCos_sq_le hm Z hμ
    have h' := hmin β' R' hβ' hβn'
    simp only [gpaObjective_eq, (hZ _).sum_sum_sq_eq_one, mul_one, hβn, hβn'] at h'
    linarith
  have hM : gpaMean Z β R ≠ 0 := fun h ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h₁ := (single_le_sum (fun j _ ↦ sq_nonneg (procrustesCos (Z j) (Z i))) (mem_univ i)).trans
      (hle (hZ i))
    rw [(hZ i).procrustesCos_self, h] at h₁
    norm_num at h₁
  have hμ := isPreshape_inv_smul_gpaMean hZ β R hM
  have hge := card_mul_sqrt_le_sum_mul_procrustesCos Z hβ R
  set s := √(∑ a, ∑ b, gpaMean Z β R a b ^ 2)
  set μ := s⁻¹ • gpaMean Z β R
  have hs₂ : s ^ 2 = ∑ a, ∑ b, gpaMean Z β R a b ^ 2 := Real.sq_sqrt (by positivity)
  have hs₀ : 0 < s := Real.sqrt_pos.2 ((gpaMean Z β R).sum_sum_sq_pos hM)
  set B := ∑ i, β i * procrustesCos (Z i) μ
  -- By the Cauchy–Schwarz inequality, `μ` maximizes the sum of the squared cosines.
  have hA : Fintype.card ι * s ^ 2 ≤ ∑ i, procrustesCos (Z i) μ ^ 2 := by
    have hCS : B ^ 2 ≤ Fintype.card ι * ∑ i, procrustesCos (Z i) μ ^ 2 := by
      simpa only [hβn] using sum_mul_sq_le_sq_mul_sq univ β fun i ↦ procrustesCos (Z i) μ
    have hsq : (Fintype.card ι * s) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
    exact le_of_mul_le_mul_left (by linarith) hn
  refine ⟨hM, fun ν hν ↦ ?_, fun i ↦ ?_⟩
  · have hd {ξ : Matrix k m ℝ} (hξ : IsPreshape ξ) : ∑ i, fullProcrustesDist (Z i) ξ ^ 2 =
        Fintype.card ι - ∑ i, procrustesCos (Z i) ξ ^ 2 := by
      simp only [(hZ _).fullProcrustesDist_sq hξ hm, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, mul_one]
    have hν' := hle hν
    rw [← hs₂] at hν'
    simp only [Set.mem_ofPred_eq, hd hμ, hd hν]
    linarith
  -- `βᵢ - s⁻¹ cos ρ(Zᵢ, μ)` has sum of squares at most `0`.
  have hsum : ∑ i, (β i - s⁻¹ * procrustesCos (Z i) μ) ^ 2 ≤ 0 :=
    calc ∑ i, (β i - s⁻¹ * procrustesCos (Z i) μ) ^ 2
        = Fintype.card ι - 2 * s⁻¹ * B + s⁻¹ ^ 2 * ∑ i, procrustesCos (Z i) μ ^ 2 := by
          rw [← hβn, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by ring
      _ ≤ Fintype.card ι - 2 * s⁻¹ * (Fintype.card ι * s) + s⁻¹ ^ 2 * (Fintype.card ι * s ^ 2) := by
          have hμ' := hle hμ
          rw [← hs₂] at hμ'
          gcongr
      _ = 0 := by field_simp; ring
  have hz := hsum.antisymm (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sub_eq_zero.1 ((Finset.sum_sq_eq_zero_iff univ
    (fun j ↦ β j - s⁻¹ * procrustesCos (Z j) μ)).1 hz i (mem_univ i))

end TauCeti.Matrix

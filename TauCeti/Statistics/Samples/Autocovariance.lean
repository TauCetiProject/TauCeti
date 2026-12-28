/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.FiniteMean
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Sample autocovariance

Using the same divisor at every lag makes the sample autocovariances a positive semidefinite
sequence. In particular they give valid covariance matrices even for windows longer than the
sample, with zero entries at lags beyond the data.

See Brockwell and Davis, *Time Series: Theory and Methods*, 2nd ed., §7.2, pp. 220–221.
-/

public section

namespace TauCeti

variable {n : ℕ}

/-- Sample autocovariance at lag `h`, with divisor `n` and mean taken over the entire sample.
An empty sample or a lag with no overlapping observations gives zero. -/
noncomputable def sampleAutocovariance (x : Fin n → ℝ) (h : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin (n - h),
    (x ⟨i.val + h, by omega⟩ - finiteMean ℝ x) * (x ⟨i.val, by omega⟩ - finiteMean ℝ x)

/-- The overlapping pairs contributing to the sample autocovariance. -/
theorem sampleAutocovariance_def (x : Fin n → ℝ) (h : ℕ) :
    sampleAutocovariance x h = (n : ℝ)⁻¹ * ∑ i : Fin (n - h),
      (x ⟨i.val + h, by omega⟩ - finiteMean ℝ x) * (x ⟨i.val, by omega⟩ - finiteMean ℝ x) :=
  (rfl)

/-- At lag zero the sample autocovariance is the mean squared deviation. -/
@[simp]
theorem sampleAutocovariance_zero (x : Fin n → ℝ) :
    sampleAutocovariance x 0 = (n : ℝ)⁻¹ * ∑ i, (x i - finiteMean ℝ x) ^ 2 := by
  simp [sampleAutocovariance_def, sq]

/-- At lags at least the sample size there are no pairs. -/
@[simp]
theorem sampleAutocovariance_eq_zero_of_le (x : Fin n → ℝ) {h : ℕ} (hh : n ≤ h) :
    sampleAutocovariance x h = 0 := by
  have : IsEmpty (Fin (n - h)) := by simp [Nat.sub_eq_zero_of_le hh]
  simp [sampleAutocovariance_def]

/-- The Toeplitz matrix of sample autocovariances is positive semidefinite for every order
`k`, including `k > n`. -/
theorem posSemidef_sampleAutocovariance (x : Fin n → ℝ) (k : ℕ) :
    (Matrix.of fun i j : Fin k ↦ sampleAutocovariance x (Nat.dist i.val j.val)).PosSemidef := by
  -- Row i is the centered sample starting in column i, padded with zeros on both sides.
  let A : Matrix (Fin k) (Fin (n + k)) ℝ := Matrix.of fun i t ↦
    if ht : i.val ≤ t.val ∧ t.val - i.val < n then
      x ⟨t.val - i.val, ht.2⟩ - finiteMean ℝ x
    else 0
  have entry (i j : Fin k) (hij : i ≤ j) :
      sampleAutocovariance x (Nat.dist i.val j.val) =
        (n : ℝ)⁻¹ * ∑ t, A i t * A j t := by
    rw [Nat.dist_eq_sub_of_le hij, sampleAutocovariance_def]
    congr 1
    -- The common support starts at j and ends just before i + n.
    let e : Fin (n - (j.val - i.val)) → Fin (n + k) := fun r ↦ ⟨r.val + j.val, by omega⟩
    refine Fintype.sum_of_injective e (by intro a b hab; simp [e] at hab; omega) _ _ ?_ ?_
    · intro t ht
      simp only [A, Matrix.of_apply]
      split_ifs with hi hj
      · exact (ht ⟨⟨t.val - j.val, by omega⟩, Fin.ext (by simp only [e]; omega)⟩).elim
      all_goals simp
    · intro r
      simp only [A, Matrix.of_apply, e]
      split_ifs <;> try omega
      congr 4 <;> omega
  suffices (Matrix.of fun i j : Fin k ↦ sampleAutocovariance x (Nat.dist i.val j.val)) =
      (n : ℝ)⁻¹ • (A * A.conjTranspose) by
    rw [this]
    exact (Matrix.posSemidef_self_mul_conjTranspose A).smul (by positivity)
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_trivial]
  rcases le_total i j with hij | hji
  · exact entry i j hij
  · rw [Nat.dist_comm, entry j i hji]
    simp only [mul_comm]

end TauCeti

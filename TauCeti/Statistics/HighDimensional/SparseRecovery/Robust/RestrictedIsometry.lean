/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.SparseRecovery.Robust.Basic

/-!
# Recovery below the restricted isometry threshold

When the restricted isometry constant of order `2s` is below `4/√41`, the error of noisy
basis pursuit is controlled by the best `s`-term error and the noise radius. The constants
in `Matrix.stable_recovery_of_restrictedIsometryConstant_lt` use the actual Gram deviation
bound, giving `C = 2` and `D = 6` at zero deviation. For noiseless data,
`Matrix.isBasisPursuitSolution_iff_of_restrictedIsometryConstant_lt` gives uniqueness for
every `s`-sparse signal.

See S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing* (2013),
Theorems 6.12 and 6.13, with the error constants from Theorem 4.25.
-/

public section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] {A : Matrix m ι ℝ} {s : ℕ}

/-- Explicit ℓ¹ and Euclidean error bounds for every feasible ℓ¹ minimizer at noise radius
`η`, in terms of the restricted isometry constant of order `2s`. -/
theorem stable_recovery_of_restrictedIsometryConstant_lt (hs : 0 < s)
    (hδ : A.restrictedIsometryConstant (2 * s) < 4 / √41)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ m) {η : ℝ} (hx : ‖toEuclideanLin A x - y‖ ≤ η)
    {b : EuclideanSpace ℝ ι} (hb : ‖toEuclideanLin A b - y‖ ≤ η)
    (hmin : IsMinOn (fun z : EuclideanSpace ℝ ι ↦ z.restrictedL1Norm univ)
      {z | ‖toEuclideanLin A z - y‖ ≤ η} b) :
    let δ := A.restrictedIsometryConstant (2 * s)
    let ρ := δ / (√(1 - δ ^ 2) - δ / 4)
    let τ := √(1 + δ) / (√(1 - δ ^ 2) - δ / 4)
    let C := 2 * (1 + ρ) ^ 2 / (1 - ρ)
    let D := 2 * (3 + ρ) * τ / (1 - ρ)
    (b - x).restrictedL1Norm univ ≤ C * x.bestSparseL1Error s + D * √(s : ℝ) * η ∧
      ‖b - x‖ ≤ C * x.bestSparseL1Error s / √(s : ℝ) + D * η := by
  obtain ⟨hρ0, hρ, hτ, hA⟩ := hasRobustNullspace_of_restrictedIsometryConstant_lt hδ
  exact stable_recovery hs hρ0 hρ hτ.le hA x y hx hb hmin

/-- Below the restricted isometry threshold, an `s`-sparse vector is the unique basis
pursuit solution for its measurements. This includes order zero. -/
theorem isBasisPursuitSolution_iff_of_restrictedIsometryConstant_lt
    (hδ : A.restrictedIsometryConstant (2 * s) < 4 / √41)
    (x : EuclideanSpace ℝ ι) (hx : hammingNorm (WithLp.ofLp x) ≤ s) (b : EuclideanSpace ℝ ι) :
    A.IsBasisPursuitSolution (toEuclideanLin A x) b ↔ b = x := by
  -- The cardinality of this support is the definition of the Hamming norm.
  have hS : #{j | x j ≠ 0} ≤ s := hx
  refine (A.hasRestrictedNullspace_iff_basisPursuit {j | x j ≠ 0}).1 ?_
    x (fun j hj ↦ by simpa using hj) b
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)]
    exact A.hasRestrictedNullspace_empty
  obtain ⟨_, hρ, _, hA⟩ := hasRobustNullspace_of_restrictedIsometryConstant_lt hδ
  exact (hA.hasRobustNullspaceAt hs hS).hasStableNullspace.hasRestrictedNullspace hρ

end Matrix

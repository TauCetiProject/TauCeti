/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Supremum valuation on finite-dimensional coordinate spaces

Given a valuation `v : Valuation R Γ₀` on a ring `R` and a finite index type `ι`, the supremum
valuation of a vector `x : ι → R` is `v.supVec x := Finset.univ.sup fun i => v (x i)`.

## Main definitions

* `Valuation.supVec`: the supremum valuation `Finset.univ.sup (v ∘ x)` on `ι → R`.

## Main results

* `Valuation.supVec_add_le`: the ultrametric inequality for `Valuation.supVec`.
* `Valuation.supVec_smul`: `v.supVec (c • x) = v c * v.supVec x`.
* `Valuation.supVec_mulVec_le_of_le_one`: matrices with entries of valuation `≤ 1` do not increase
  `Valuation.supVec`.
* `Valuation.supVec_map_valuationSubring_mulVec`: left multiplication by `GL_ι(v.valuationSubring)`
  preserves `Valuation.supVec`.
* `Valuation.map_det_le_prod_supVec`: Hadamard-type bound `v A.det ≤ ∏ j, v.supVec (A · j)`.
-/

public section

open Matrix

namespace Valuation

section Ring

variable {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [Fintype ι]
  (v : Valuation R Γ₀)

/-- The supremum of the valuations of the coordinates of `x : ι → R`. -/
def supVec (x : ι → R) : Γ₀ :=
  Finset.univ.sup fun i => v (x i)

/-- Unfolding lemma for `Valuation.supVec`. -/
theorem supVec_def (x : ι → R) : v.supVec x = Finset.univ.sup fun i => v (x i) := by
  rfl

/-- The supremum valuation of the zero vector is `0`. -/
@[simp]
theorem supVec_zero : v.supVec (0 : ι → R) = 0 := by
  simp [supVec]

/-- Every coordinate's valuation is at most the supremum valuation of the vector. -/
theorem le_supVec (x : ι → R) (i : ι) : v (x i) ≤ v.supVec x :=
  Finset.le_sup (f := fun j => v (x j)) (Finset.mem_univ i)

/-- `v.supVec x ≤ r` holds iff every coordinate of `x` has valuation at most `r`. -/
theorem supVec_le_iff {x : ι → R} {r : Γ₀} : v.supVec x ≤ r ↔ ∀ i, v (x i) ≤ r := by
  simp [supVec, Finset.sup_le_iff]

/-- For positive `r`, `v.supVec x < r` holds iff every coordinate of `x` has valuation less than
`r`. -/
theorem supVec_lt_iff {x : ι → R} {r : Γ₀} (hr : 0 < r) :
    v.supVec x < r ↔ ∀ i, v (x i) < r := by
  simpa [supVec] using Finset.sup_lt_iff (α := Γ₀) (s := Finset.univ)
    (f := fun i => v (x i)) (bot_eq_zero (α := Γ₀) ▸ hr)

/-- Ultrametric inequality for `Valuation.supVec`. -/
theorem supVec_add_le (x y : ι → R) :
    v.supVec (x + y) ≤ max (v.supVec x) (v.supVec y) :=
  v.supVec_le_iff.mpr fun i =>
    (v.map_add _ _).trans (max_le_max (v.le_supVec x i) (v.le_supVec y i))

/-- Negating a vector preserves `Valuation.supVec`. -/
@[simp]
theorem supVec_neg (x : ι → R) : v.supVec (-x) = v.supVec x := by
  simp [supVec]

/-- Scalar multiplication scales `Valuation.supVec` by `v c`. -/
theorem supVec_smul (c : R) (x : ι → R) : v.supVec (c • x) = v c * v.supVec x := by
  have h := Finset.apply_sup_eq_sup_comp_of_linearOrder (s := Finset.univ) (f := fun i => v (x i))
    (fun y : Γ₀ => v c * y) (fun _ _ h => mul_le_mul_right h (v c)) (by simp [bot_eq_zero])
  dsimp only [Function.comp_def] at h
  simpa only [supVec, Pi.smul_apply, smul_eq_mul, map_mul] using h.symm

/-- Left multiplication by a matrix with entries of valuation at most `1` does not increase
`Valuation.supVec`. -/
theorem supVec_mulVec_le_of_le_one {κ : Type*} [Fintype κ] {A : Matrix ι κ R}
    (hA : ∀ i j, v (A i j) ≤ 1) (x : κ → R) : v.supVec (A *ᵥ x) ≤ v.supVec x := by
  rw [v.supVec_le_iff]
  intro i
  rw [Matrix.mulVec, dotProduct]
  refine v.map_sum_le fun j _ => ?_
  rw [map_mul]
  calc v (A i j) * v (x j) ≤ 1 * v.supVec x :=
        mul_le_mul' (hA i j) (v.le_supVec x j)
    _ = v.supVec x := one_mul _

end Ring

/-- Over a division ring with nontrivial value monoid, `v.supVec x = 0` iff `x = 0`. -/
@[simp]
theorem supVec_eq_zero_iff {K Γ₀ ι : Type*} [DivisionRing K] [LinearOrderedCommMonoidWithZero Γ₀]
    [Nontrivial Γ₀] [Fintype ι] (v : Valuation K Γ₀) {x : ι → K} :
    v.supVec x = 0 ↔ x = 0 := by
  rw [← nonpos_iff_eq_zero, v.supVec_le_iff]
  simp [funext_iff, v.zero_iff]

/-- The valuation of the determinant of a matrix is at most the product of the supremum valuations
of its columns. -/
theorem map_det_le_prod_supVec {R Γ₀ ι : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation R Γ₀) (A : Matrix ι ι R) :
    v A.det ≤ ∏ j : ι, v.supVec (fun i => A i j) := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  have hsign : v ((Equiv.Perm.sign σ : ℤ) : R) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc v ((Equiv.Perm.sign σ : ℤ) : R) * ∏ j : ι, v (A (σ j) j)
      ≤ 1 * ∏ j : ι, v.supVec (fun i => A i j) :=
        mul_le_mul' hsign (Finset.prod_le_prod fun j _ => v.le_supVec (fun i => A i j) (σ j))
    _ = ∏ j : ι, v.supVec (fun i => A i j) := one_mul _

/-- Left multiplication by an invertible matrix mapped along a ring homomorphism into the unit ball
of `v` preserves `Valuation.supVec`. -/
theorem supVec_map_mulVec {R S Γ₀ ι : Type*} [CommRing R] [CommRing S]
    [LinearOrderedCommMonoidWithZero Γ₀] [Fintype ι] [DecidableEq ι] (v : Valuation S Γ₀)
    {f : R →+* S} (hf : ∀ r, v (f r) ≤ 1) (U : GL ι R) (x : ι → S) :
    v.supVec ((Matrix.GeneralLinearGroup.map f U : Matrix ι ι S) *ᵥ x) = v.supVec x := by
  have hle (V : GL ι R) (w : ι → S) :
      v.supVec ((Matrix.GeneralLinearGroup.map f V : Matrix ι ι S) *ᵥ w) ≤ v.supVec w :=
    v.supVec_mulVec_le_of_le_one (fun i j => by
      rw [Matrix.GeneralLinearGroup.map_apply]
      exact hf _) w
  refine le_antisymm (hle U x) ?_
  have hinv : x = (Matrix.GeneralLinearGroup.map f U⁻¹ : Matrix ι ι S) *ᵥ
      ((Matrix.GeneralLinearGroup.map f U : Matrix ι ι S) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, Matrix.one_mulVec]
  conv_lhs => rw [hinv]
  exact hle U⁻¹ _

/-- Left multiplication by an invertible matrix over `v.valuationSubring` preserves
`Valuation.supVec`. -/
theorem supVec_map_valuationSubring_mulVec {K Γ₀ ι : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] [DecidableEq ι] (v : Valuation K Γ₀)
    (U : GL ι v.valuationSubring) (x : ι → K) :
    v.supVec ((Matrix.GeneralLinearGroup.map (algebraMap v.valuationSubring K) U :
      Matrix ι ι K) *ᵥ x) = v.supVec x :=
  v.supVec_map_mulVec (fun r => r.property) U x

end Valuation

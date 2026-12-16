/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Wronskian.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Wronskians of monic differential iterates

Replacing the iterates of a derivation by iterates of monic first-order perturbations does not
change their Wronskian determinant.
-/

public section
noncomputable section

open scoped BigOperators

namespace Derivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Iteration of a derivation with a varying zeroth-order coefficient. -/
public def monicDifferentialIter (δ : Derivation R A A) (a : ℕ → A) : ℕ → A → A
  | 0, x => x
  | n + 1, x => δ (monicDifferentialIter δ a n x) + a n * monicDifferentialIter δ a n x

@[simp] theorem monicDifferentialIter_zero (δ : Derivation R A A) (a : ℕ → A) (x : A) :
    monicDifferentialIter δ a 0 x = x := (rfl)

@[simp] theorem monicDifferentialIter_succ (δ : Derivation R A A) (a : ℕ → A) (n : ℕ)
    (x : A) :
    monicDifferentialIter δ a (n + 1) x =
      δ (monicDifferentialIter δ a n x) + a n * monicDifferentialIter δ a n x := (rfl)

/-- Coefficients expressing monic differential iterates in plain derivative iterates. -/
public def monicDifferentialCoeff (δ : Derivation R A A) (a : ℕ → A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => δ (monicDifferentialCoeff δ a n 0) +
      a n * monicDifferentialCoeff δ a n 0
  | n + 1, i + 1 => δ (monicDifferentialCoeff δ a n (i + 1)) +
      a n * monicDifferentialCoeff δ a n (i + 1) + monicDifferentialCoeff δ a n i

theorem monicDifferentialCoeff_zero_zero (δ : Derivation R A A) (a : ℕ → A) :
    monicDifferentialCoeff δ a 0 0 = 1 := (rfl)

@[simp] theorem monicDifferentialCoeff_zero_succ (δ : Derivation R A A) (a : ℕ → A)
    (i : ℕ) : monicDifferentialCoeff δ a 0 (i + 1) = 0 := (rfl)

@[simp] theorem monicDifferentialCoeff_succ_zero (δ : Derivation R A A) (a : ℕ → A)
    (n : ℕ) :
    monicDifferentialCoeff δ a (n + 1) 0 =
      δ (monicDifferentialCoeff δ a n 0) + a n * monicDifferentialCoeff δ a n 0 := (rfl)

theorem monicDifferentialCoeff_succ_succ (δ : Derivation R A A) (a : ℕ → A)
    (n i : ℕ) :
    monicDifferentialCoeff δ a (n + 1) (i + 1) =
      δ (monicDifferentialCoeff δ a n (i + 1)) +
        a n * monicDifferentialCoeff δ a n (i + 1) +
          monicDifferentialCoeff δ a n i := (rfl)

theorem monicDifferentialCoeff_of_lt (δ : Derivation R A A) (a : ℕ → A)
    {n i : ℕ} (h : n < i) : monicDifferentialCoeff δ a n i = 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp_all [monicDifferentialCoeff]
  | succ n ih =>
      cases i with
      | zero => omega
      | succ i =>
          simp only [monicDifferentialCoeff]
          rw [ih (by omega), map_zero, mul_zero, zero_add, ih (by omega), add_zero]
@[simp] theorem monicDifferentialCoeff_diag (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) :
    monicDifferentialCoeff δ a n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [monicDifferentialCoeff]
      rw [monicDifferentialCoeff_of_lt δ a (Nat.lt_succ_self n), map_zero, mul_zero]
      simpa using ih
private lemma sum_shift_identity (c d y : ℕ → A) (n : ℕ) (hd : d (n + 1) = 0) :
    (∑ i ∈ Finset.range (n + 1), d i * y i) +
        ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) =
      d 0 * y 0 + ∑ i ∈ Finset.range (n + 1), (d (i + 1) + c i) * y (i + 1) := by
  rw [Finset.sum_range_succ' (f := fun i => d i * y i)]
  rw [Finset.sum_range_succ (f := fun i => c i * y (i + 1))]
  rw [Finset.sum_range_succ (f := fun i => (d (i + 1) + c i) * y (i + 1))]
  simp only [hd, zero_add, add_mul, Finset.sum_add_distrib]
  ring
/-- Expansion of a monic differential iterate in plain derivative iterates. -/
theorem monicDifferentialIter_eq_sum (δ : Derivation R A A) (a : ℕ → A) (n : ℕ) (x : A) :
    monicDifferentialIter δ a n x =
      ∑ i ∈ Finset.range (n + 1), monicDifferentialCoeff δ a n i * (δ^[i]) x := by
  induction n with
  | zero => simp [monicDifferentialIter, monicDifferentialCoeff]
  | succ n ih =>
      rw [monicDifferentialIter, ih]
      let c : ℕ → A := fun i => monicDifferentialCoeff δ a n i
      let d : ℕ → A := fun i => δ (c i) + a n * c i
      let y : ℕ → A := fun i => (δ^[i]) x
      calc
        δ (∑ i ∈ Finset.range (n + 1), c i * y i) +
            a n * (∑ i ∈ Finset.range (n + 1), c i * y i) =
          (∑ i ∈ Finset.range (n + 1), d i * y i) +
            ∑ i ∈ Finset.range (n + 1), c i * y (i + 1) := by
              simp only [map_sum, Derivation.leibniz, Finset.sum_add_distrib,
                Finset.mul_sum, c, d, y, Function.iterate_succ_apply']
              simp only [smul_eq_mul, add_mul, Finset.sum_add_distrib]
              have hcomm :
                  (∑ i ∈ Finset.range (n + 1), (δ^[i]) x *
                    δ (monicDifferentialCoeff δ a n i)) =
                    ∑ i ∈ Finset.range (n + 1),
                      δ (monicDifferentialCoeff δ a n i) * (δ^[i]) x := by
                exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
              have hassoc :
                  (∑ i ∈ Finset.range (n + 1),
                    a n * (monicDifferentialCoeff δ a n i * (δ^[i]) x)) =
                    ∑ i ∈ Finset.range (n + 1),
                      (a n * monicDifferentialCoeff δ a n i) * (δ^[i]) x := by
                exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
              rw [hcomm, hassoc]
              abel
        _ = d 0 * y 0 + ∑ i ∈ Finset.range (n + 1),
              (d (i + 1) + c i) * y (i + 1) := by
              apply sum_shift_identity c d y n
              simp [d, c, monicDifferentialCoeff_of_lt]
        _ = ∑ i ∈ Finset.range (n + 2),
              monicDifferentialCoeff δ a (n + 1) i * (δ^[i]) x := by
              rw [Finset.sum_range_succ' (n := n + 1)]
              simp only [monicDifferentialCoeff, c, d, y,
                Function.iterate_zero_apply, Function.iterate_succ_apply']
              rw [add_comm]
private lemma monicDifferentialCoeff_upper (δ : Derivation R A A) (a : ℕ → A) (s : ℕ) :
    Matrix.IsUpperTriangular
      (fun i j : Fin s => monicDifferentialCoeff δ a j.val i.val) := by
  intro i j hij
  exact monicDifferentialCoeff_of_lt δ a hij
private lemma monicDifferentialCoeff_det (δ : Derivation R A A) (a : ℕ → A) (s : ℕ) :
    Matrix.det (fun i j : Fin s => monicDifferentialCoeff δ a j.val i.val) = 1 := by
  rw [Matrix.det_of_isUpperTriangular (monicDifferentialCoeff_upper δ a s)]
  simp [monicDifferentialCoeff_diag]
/-- Monic differential iterates have the same Wronskian determinant as plain iterates. -/
theorem monicDifferentialIter_det (δ : Derivation R A A) (a : ℕ → A)
    (s : ℕ) (x : Fin s → A) :
    Matrix.det (fun i j : Fin s => monicDifferentialIter δ a i.val (x j)) =
      δ.wronskian x := by
  let B : Matrix (Fin s) (Fin s) A := fun i j => (δ^[i.val]) (x j)
  let U : Matrix (Fin s) (Fin s) A :=
    fun i j => monicDifferentialCoeff δ a j.val i.val
  have hmatrix : (fun i j : Fin s => monicDifferentialIter δ a i.val (x j)) = U.transpose * B := by
    ext i j
    rw [monicDifferentialIter_eq_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    change (∑ q ∈ Finset.range (i.val + 1),
      monicDifferentialCoeff δ a i.val q * (δ^[q]) (x j)) =
        ∑ k : Fin s, monicDifferentialCoeff δ a i.val k.val * (δ^[k.val]) (x j)
    rw [Fin.sum_univ_eq_sum_range
      (fun q : ℕ => monicDifferentialCoeff δ a i.val q * (δ^[q]) (x j)) s]
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_iff.mpr i.isLt))]
    intro q hqs hq
    rw [Finset.mem_range] at hqs
    simp only [Finset.mem_range] at hq
    rw [monicDifferentialCoeff_of_lt δ a (by omega), zero_mul]
  rw [hmatrix, Matrix.det_mul, Matrix.det_transpose, monicDifferentialCoeff_det, one_mul,
    wronskian_def]
  rfl

end Derivation

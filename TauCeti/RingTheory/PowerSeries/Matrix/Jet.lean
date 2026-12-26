/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.Matrix.Basic
public import TauCeti.RingTheory.PowerSeries.Jet.Rescale
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# Jets of power series matrices

For a commutative ring `R`, an invertible matrix over `R⟦X⟧` has an `N`-jet in
`GL n (R[X]/(X ^ N))` for every `N`, by `Matrix.GeneralLinearGroup.map (PowerSeries.jet R N)`.
This file proves that a jet-compatible sequence in `GL n R⟦X⟧` has an `X`-adic limit, the form
used to build an invertible matrix as a convergent infinite product: a sequence of invertible
matrices, each congruent to the next modulo `X ^ (k + 1)`, has a limit.

Rectangular matrices can also be reconstructed from compatible jets. For semilinear
operators `Aσ` and `Bσ` with `σ(X) = a X`, a map `F` from the second module to the first
satisfies `A σ(F) = F B`. Here `A` and `B` are operator matrices (inverse system matrices
when invertible).

A single jet of length `N > d` detects whether a right multiple of a rectangular
matrix is `X ^ d` times the identity. A lift keeps the coefficients in degrees below
`N - d`, including when the base has nilpotents.

## Main results

* `matrix_map_jet_eq_iff` characterizes congruence by a scalar factor of the difference.
* `exists_mul_eq_X_pow_smul_one_of_map_jet_eq` corrects an approximate solution.
* `exists_mul_eq_X_pow_smul_one_iff_jet` tests solvability at a single level.

* `existsUnique_forall_map_jet_eq` reconstructs a matrix from its jets.
* `mul_map_rescale_eq_mul_iff_forall_jet` detects the intertwining equation on jets.
* `existsUnique_mul_map_rescale_eq_mul_and_forall_map_jet_eq` lifts compatible solutions.

* `PowerSeries.map_constantCoeff_eq_one_of_map_jet_eq_one`: an invertible matrix of power series
  that is the identity modulo `X ^ (k + 1)` is the identity modulo `X`.
* `PowerSeries.exists_forall_map_jet_eq`: a sequence of invertible matrices of power series, each
  congruent to the next modulo `X ^ (k + 1)`, converges `X`-adically.
-/

public section

open Matrix
open scoped Polynomial

namespace PowerSeries

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- An invertible matrix of power series that is the identity modulo `X ^ (k + 1)` is the
identity modulo `X`. -/
theorem map_constantCoeff_eq_one_of_map_jet_eq_one {k : ℕ} {U : GL n R⟦X⟧}
    (hU : GeneralLinearGroup.map (jet R (k + 1)).toRingHom U = 1) :
    GeneralLinearGroup.map (constantCoeff (R := R)) U = 1 := by
  ext i j
  have := congrArg (jetConstantCoeff R k) ((GeneralLinearGroup.ext_iff _ _).1 hU i j)
  simpa [Matrix.one_apply, apply_ite] using this

/-- **The `X`-adic limit of invertible matrices of power series.** A sequence of invertible
matrices of power series, each congruent to the next modulo `X ^ (k + 1)`, converges: some
invertible matrix is congruent to the `k`-th term modulo `X ^ (k + 1)` for every `k`. -/
theorem exists_forall_map_jet_eq (P : ℕ → GL n R⟦X⟧)
    (hP : ∀ k, GeneralLinearGroup.map (jet R (k + 1)).toRingHom (P (k + 1)) =
      GeneralLinearGroup.map (jet R (k + 1)).toRingHom (P k)) :
    ∃ L : GL n R⟦X⟧, ∀ k, GeneralLinearGroup.map (jet R (k + 1)).toRingHom L =
      GeneralLinearGroup.map (jet R (k + 1)).toRingHom (P k) := by
  have hcompat (i j : n) (k : ℕ) : AdjoinRoot.algHomOfDvd R (Polynomial.X ^ (k + 1) : R[X])
      (Polynomial.X ^ k) (pow_dvd_pow Polynomial.X k.le_succ)
        (jet R (k + 1) ((P (k + 1) : Matrix n n R⟦X⟧) i j)) =
      jet R k ((P k : Matrix n n R⟦X⟧) i j) := by
    have h := (GeneralLinearGroup.ext_iff _ _).1 (hP k) i j
    simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      jet_eq_jet_iff] at h
    rw [algHomOfDvd_jet k.le_succ, jet_eq_jet_iff]
    exact fun d hd ↦ h d (by omega)
  choose L hL using fun i j ↦ exists_forall_jet_eq (R := R)
    (fun k ↦ jet R k ((P k : Matrix n n R⟦X⟧) i j)) (hcompat i j)
  have hLP (k : ℕ) (i j : n) :
      jet R (k + 1) (L i j) = jet R (k + 1) ((P k : Matrix n n R⟦X⟧) i j) := by
    rw [hL]
    simpa using (GeneralLinearGroup.ext_iff _ _).1 (hP k) i j
  -- The limit has the same constant coefficients as the invertible matrix `P 0`.
  have hL0 : (Matrix.of L).map constantCoeff = (P 0 : Matrix n n R⟦X⟧).map constantCoeff := by
    ext i j
    simpa using congrArg (jetConstantCoeff R 0) (hLP 0 i j)
  have hunit : IsUnit ((Matrix.of L).map constantCoeff) := by
    rw [hL0, ← RingHom.mapMatrix_apply]
    exact (P 0).isUnit.map _
  refine ⟨glOfMapConstantCoeff _ hunit, fun k ↦ ?_⟩
  ext i j
  simpa using hLP k i j

end PowerSeries

namespace PowerSeries
variable {R : Type*} [CommRing R]
section CompatibleJets

variable {m n : Type*}

/-- Jets jointly detect equality of power series matrices. -/
theorem matrix_eq_iff_forall_map_jet_eq {F G : Matrix m n R⟦X⟧} :
    F = G ↔ ∀ N, F.map (jet R N) = G.map (jet R N) := by
  refine ⟨by rintro rfl N; rfl, fun h ↦ ?_⟩
  exact Matrix.ext_of_map_injective_family (fun N ↦ ⇑(jet R N))
    (fun _ _ he ↦ eq_of_forall_jet_eq fun N ↦ congrFun he N) h

/-- A family of rectangular matrices over the jet rings, compatible under truncation,
lifts to a unique power series matrix. -/
theorem existsUnique_forall_map_jet_eq
    (Y : ∀ N, Matrix m n (AdjoinRoot (Polynomial.X ^ N : R[X])))
    (hY : ∀ N, (Y (N + 1)).map (AdjoinRoot.algHomOfDvd R _ _
      (pow_dvd_pow Polynomial.X N.le_succ)) = Y N) :
    ∃! F : Matrix m n R⟦X⟧, ∀ N, F.map (jet R N) = Y N := by
  choose f hf using fun i j ↦ exists_forall_jet_eq (fun N ↦ Y N i j)
    (fun N ↦ congrArg (fun Z ↦ Z i j) (hY N))
  have hm (N : ℕ) : (Matrix.of f).map (jet R N) = Y N := Matrix.ext fun i j ↦ hf i j N
  exact ⟨Matrix.of f, hm, fun F hF ↦ matrix_eq_iff_forall_map_jet_eq.mpr
    fun N ↦ (hF N).trans (hm N).symm⟩

variable [Fintype m] [Fintype n]

/-- Test `A σ(F) = F B` on jets for a map from the module with operator `Bσ` to that
with operator `Aσ`. -/
theorem mul_map_rescale_eq_mul_iff_forall_jet (a : R) (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (F : Matrix m n R⟦X⟧) :
    A * F.map (rescale a) = F * B ↔ ∀ N,
      A.map (jet R N) * (F.map (jet R N)).map (jetRescale N a) =
        F.map (jet R N) * B.map (jet R N) := by
  rw [matrix_eq_iff_forall_map_jet_eq]
  apply forall_congr'
  intro N
  rw [Matrix.map_mul, Matrix.map_mul, show (F.map (rescale a)).map (jet R N) =
    (F.map (jet R N)).map (jetRescale N a) from
      Matrix.map_comm F (fun x ↦ (jetRescale_jet a x).symm)]

/-- Compatible jets of maps from the module with operator `Bσ` to that with operator
`Aσ` lift uniquely to a solution of `A σ(F) = F B`. -/
theorem existsUnique_mul_map_rescale_eq_mul_and_forall_map_jet_eq
    (a : R) (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y : ∀ N, Matrix m n (AdjoinRoot (Polynomial.X ^ N : R[X])))
    (hY : ∀ N, (Y (N + 1)).map (AdjoinRoot.algHomOfDvd R _ _
      (pow_dvd_pow Polynomial.X N.le_succ)) = Y N)
    (h : ∀ N, A.map (jet R N) * (Y N).map (jetRescale N a) = Y N * B.map (jet R N)) :
    ∃! F : Matrix m n R⟦X⟧, A * F.map (rescale a) = F * B ∧ ∀ N, F.map (jet R N) = Y N := by
  obtain ⟨F, hF, hu⟩ := existsUnique_forall_map_jet_eq Y hY
  refine ⟨F, ⟨?_, hF⟩, fun G hG ↦ hu G hG.2⟩
  rw [mul_map_rescale_eq_mul_iff_forall_jet]
  intro N
  rw [hF, h]

end CompatibleJets

section RightInverse

variable {m n : Type*}

/-- Two matrices have the same jet of length `N` precisely when their difference
is `X ^ N` times a matrix of power series. -/
theorem matrix_map_jet_eq_iff {A B : Matrix m n R⟦X⟧} {N : ℕ} :
    A.map (jet R N) = B.map (jet R N) ↔ ∃ C, A - B = (X ^ N : R⟦X⟧) • C := by
  have h (i : m) (j : n) :
      jet R N (A i j) = jet R N (B i j) ↔ X ^ N ∣ (A - B) i j := by
    rw [← jet_eq_zero_iff, Matrix.sub_apply, map_sub, sub_eq_zero]
  constructor
  · intro he
    choose C hC using fun i j ↦ (h i j).mp (congrArg (fun M ↦ M i j) he)
    exact ⟨Matrix.of C, Matrix.ext hC⟩
  · rintro ⟨C, hC⟩
    exact Matrix.ext fun i j ↦ (h i j).mpr ⟨C i j, congrArg (fun M ↦ M i j) hC⟩

variable [DecidableEq m] [Fintype n]

/-- If `A * B = X ^ d • 1` modulo `X ^ N` and `d < N`, then there is an exact solution
agreeing with `B` modulo `X ^ (N - d)`. The normalized error is divisible by `X`,
so the correction factor is invertible over the power series ring. -/
theorem exists_mul_eq_X_pow_smul_one_of_map_jet_eq
    {A : Matrix m n R⟦X⟧} {B : Matrix n m R⟦X⟧} {d N : ℕ} (hd : d < N)
    (h : (A * B).map (jet R N) = ((X ^ d : R⟦X⟧) • (1 : Matrix m m R⟦X⟧)).map (jet R N)) :
    ∃ D : Matrix n m R⟦X⟧, A * D = (X ^ d : R⟦X⟧) • (1 : Matrix m m R⟦X⟧) ∧
      D.map (jet R (N - d)) = B.map (jet R (N - d)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨B, Subsingleton.elim _ _, rfl⟩
  have hm : Finite m := finite_of_map_coeff_mul_eq_one (A := A) (B := B) (d := d) (by
    ext i j
    have hij := jet_eq_jet_iff.mp (congrArg (fun M ↦ M i j) h) d hd
    rw [Matrix.map_apply, hij]
    by_cases he : i = j <;> simp [Matrix.one_apply, he, smul_eq_mul])
  let := Fintype.ofFinite m
  obtain ⟨C, hC⟩ := matrix_map_jet_eq_iff.mp h
  have hu : IsUnit (1 + (X ^ (N - d) : R⟦X⟧) • C) := by
    rw [isUnit_matrix_iff_isUnit_map_constantCoeff, ← RingHom.mapMatrix_apply, map_add,
      map_one, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul constantCoeff)]
    simp [zero_pow (Nat.sub_pos_of_lt hd).ne']
  obtain ⟨U, hU⟩ := hu
  let D := B * (↑U⁻¹ : Matrix m m R⟦X⟧)
  refine ⟨D, ?_, matrix_map_jet_eq_iff.mpr ⟨-(D * C), ?_⟩⟩
  · have hN : (X ^ N : R⟦X⟧) = X ^ d * X ^ (N - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd.le]
    dsimp only [D]
    rw [← Matrix.mul_assoc, sub_eq_iff_eq_add.mp hC, hN, mul_smul,
      add_comm, ← smul_add, ← hU, Matrix.smul_mul, Units.mul_inv]
  · have he : D * (1 + (X ^ (N - d) : R⟦X⟧) • C) = B := by
      dsimp only [D]
      rw [← hU, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [he.symm, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, sub_add_cancel_left, smul_neg]

/-- The equation `A * B = X ^ d • 1` has a solution if and only if it has one
modulo `X ^ N`, for any single `N > d`. -/
theorem exists_mul_eq_X_pow_smul_one_iff_jet (A : Matrix m n R⟦X⟧) {d N : ℕ} (hd : d < N) :
    (∃ B : Matrix n m R⟦X⟧, A * B = (X ^ d : R⟦X⟧) • (1 : Matrix m m R⟦X⟧)) ↔
      ∃ B, A.map (jet R N) * B = jet R N (X ^ d) • (1 : Matrix m m _) := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B.map (jet R N), by rw [← Matrix.map_mul, h, Matrix.map_smul_one]⟩
  · rintro ⟨Y, hY⟩
    choose b hb using fun i j ↦ jet_surjective (R := R) (N := N) (Y i j)
    have hB : (Matrix.of b).map (jet R N) = Y := Matrix.ext hb
    rw [← hB, ← Matrix.map_mul, ← Matrix.map_smul_one] at hY
    obtain ⟨D, hD, -⟩ := exists_mul_eq_X_pow_smul_one_of_map_jet_eq hd hY
    exact ⟨D, hD⟩

end RightInverse

end PowerSeries

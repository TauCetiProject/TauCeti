/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Jet
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# Jets of invertible matrices of power series

For a commutative ring `R`, an invertible matrix over `R⟦X⟧` has an `N`-jet in
`GL n (R[X]/(X ^ N))` for every `N`, by `Matrix.GeneralLinearGroup.map (PowerSeries.jet R N)`.
This file proves that a jet-compatible sequence in `GL n R⟦X⟧` has an `X`-adic limit, the form
used to build an invertible matrix as a convergent infinite product: a sequence of invertible
matrices, each congruent to the next modulo `X ^ (k + 1)`, has a limit.

## Main results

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

theorem existsUnique_matrix_of_compatible_jets
    (Y : ∀ N, Matrix m n (AdjoinRoot (Polynomial.X ^ N : R[X])))
    (hY : ∀ N, (Y (N + 1)).map (AdjoinRoot.algHomOfDvd R _ _
      (pow_dvd_pow Polynomial.X N.le_succ)) = Y N) :
    ∃! F : Matrix m n R⟦X⟧, ∀ N, F.map (jet R N) = Y N := by
  choose f hf using fun i j ↦ exists_forall_jet_eq (fun N ↦ Y N i j)
    (fun N ↦ congrArg (fun Z ↦ Z i j) (hY N))
  refine ⟨Matrix.of f, fun N ↦ Matrix.ext fun i j ↦ hf i j N, ?_⟩
  intro F hF
  ext i j : 1
  apply eq_of_forall_jet_eq
  intro N
  exact (congrArg (fun Z ↦ Z i j) (hF N)).trans (hf i j N).symm

/-- Jets jointly detect equality of power series matrices. -/
theorem matrix_eq_iff_forall_map_jet_eq {F G : Matrix m n R⟦X⟧} :
    F = G ↔ ∀ N, F.map (jet R N) = G.map (jet R N) := by
  refine ⟨by rintro rfl N; rfl, fun h ↦ ?_⟩
  exact Matrix.ext fun i j ↦ eq_of_forall_jet_eq fun N ↦ congrArg (fun Z ↦ Z i j) (h N)

variable [Fintype m] [Fintype n]

/-- Test a rectangular semilinear intertwining equation at every jet level. -/
theorem rescale_mul_eq_iff_forall_jet (a : R) (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (F : Matrix m n R⟦X⟧) :
    A * F.map (rescale a) = F * B ↔ ∀ N,
      A.map (jet R N) * (F.map (jet R N)).map (jetRescale N a) =
        F.map (jet R N) * B.map (jet R N) := by
  rw [matrix_eq_iff_forall_map_jet_eq]
  apply forall_congr'
  intro N
  rw [Matrix.map_mul, Matrix.map_mul, show (F.map (rescale a)).map (jet R N) =
    (F.map (jet R N)).map (jetRescale N a) from Matrix.ext fun _ _ ↦ (jetRescale_jet _ _).symm]

/-- A compatible family of horizontal jets lifts uniquely to a horizontal matrix. -/
theorem existsUnique_horizontal_of_jets (a : R) (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y : ∀ N, Matrix m n (AdjoinRoot (Polynomial.X ^ N : R[X])))
    (hY : ∀ N, (Y (N + 1)).map (AdjoinRoot.algHomOfDvd R _ _
      (pow_dvd_pow Polynomial.X N.le_succ)) = Y N)
    (h : ∀ N, A.map (jet R N) * (Y N).map (jetRescale N a) = Y N * B.map (jet R N)) :
    ∃! F : Matrix m n R⟦X⟧, A * F.map (rescale a) = F * B ∧ ∀ N, F.map (jet R N) = Y N := by
  obtain ⟨F, hF, hu⟩ := existsUnique_matrix_of_compatible_jets Y hY
  refine ⟨F, ⟨?_, hF⟩, fun G hG ↦ hu G hG.2⟩
  rw [rescale_mul_eq_iff_forall_jet]
  intro N
  rw [hF, h]

omit [Fintype m] in
/-- A single jet of positive length detects invertibility. -/
theorem isUnit_matrix_iff_isUnit_map_jet [DecidableEq n] (F : Matrix n n R⟦X⟧) (N : ℕ) :
    IsUnit F ↔ IsUnit (F.map (jet R (N + 1))) := by
  refine ⟨fun h ↦ h.map (jet R (N + 1)).toRingHom.mapMatrix, fun h ↦ ?_⟩
  rw [isUnit_matrix_iff_isUnit_map_constantCoeff]
  have he : F.map constantCoeff = (F.map (jet R (N + 1))).map (jetConstantCoeff R N) :=
    Matrix.ext fun _ _ ↦ (jetConstantCoeff_jet _ _).symm
  rw [he]
  exact h.map (jetConstantCoeff R N).mapMatrix

end CompatibleJets

end PowerSeries

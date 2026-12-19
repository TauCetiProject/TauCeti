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

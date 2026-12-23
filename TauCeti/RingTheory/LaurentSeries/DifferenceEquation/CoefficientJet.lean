/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.CoefficientJet
public import TauCeti.RingTheory.LaurentSeries.Rescale
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lifting horizontal gauges from jets of the coefficient ring

The jets here truncate the **base parameter**, leaving the Laurent variable unchanged.
A compatible sequence of horizontal matrices comes from a unique invertible horizontal
matrix precisely when both the matrices and their inverses have entrywise lower bounds
on Laurent degrees independent of the jet level. Compatibility of the inverses follows
from the equations. The dilation may vary with the base parameter.
-/

public section

open scoped PowerSeries LaurentSeries Polynomial
open PowerSeries HahnSeries Matrix
open TauCeti.LaurentSeries

namespace LaurentSeries.CoefficientJet
variable {R : Type*} [CommRing R] {m n : Type*}

/-- Coefficient ring after truncating the base parameter at degree `N`. -/
abbrev Base (R : Type*) [CommRing R] (N : ℕ) := AdjoinRoot (Polynomial.X ^ N : R[X])

/-- Reduce every coefficient modulo the indicated power of the base parameter. -/
noncomputable abbrev change (R : Type*) [CommRing R] (N : ℕ) :
    R⟦X⟧⸨X⸩ →+* (Base R N)⸨X⸩ := mapRingHom (jet R N).toRingHom

/-- The transition to the preceding coefficient jet. -/
noncomputable abbrev step (R : Type*) [CommRing R] (N : ℕ) :
    (Base R (N + 1))⸨X⸩ →+* (Base R N)⸨X⸩ :=
  mapRingHom (AdjoinRoot.algHomOfDvd R (Polynomial.X ^ (N + 1) : R[X])
    (Polynomial.X ^ N) (pow_dvd_pow Polynomial.X N.le_succ)).toRingHom

theorem matrix_eq_of_forall_map_eq {F G : Matrix m n R⟦X⟧⸨X⸩}
    (h : ∀ N, F.map (change R N) = G.map (change R N)) : F = G := by
  ext i j : 1
  exact LaurentSeries.eq_of_forall_map_jet_eq fun N ↦ congrArg (fun Z ↦ Z i j) (h N)

/-- Each entry has a lower exponent bound independent of the base jet. -/
def Bounded (Y : ∀ N, Matrix m n (Base R N)⸨X⸩) : Prop :=
  ∀ i j, ∃ b : ℤ, ∀ N k, k < b → (Y N i j).coeff k = 0

/-- Compatible rectangular matrices lift exactly under the entrywise bound. -/
theorem existsUnique_matrix_iff (Y : ∀ N, Matrix m n (Base R N)⸨X⸩)
    (hY : ∀ N, (Y (N + 1)).map (step R N) = Y N) :
    (∃! F : Matrix m n R⟦X⟧⸨X⸩, ∀ N, F.map (change R N) = Y N) ↔ Bounded Y := by
  have he (i : m) (j : n) := LaurentSeries.existsUnique_map_jet_iff
    (fun N ↦ Y N i j) (fun N ↦ congrArg (fun Z ↦ Z i j) (hY N))
  constructor
  · rintro ⟨F, hF, _⟩ i j
    apply (he i j).mp
    refine ⟨F i j, fun N ↦ congrArg (fun Z ↦ Z i j) (hF N), ?_⟩
    exact fun z hz ↦ LaurentSeries.eq_of_forall_map_jet_eq fun N ↦
      (hz N).trans (congrArg (fun Z ↦ Z i j) (hF N)).symm
  · intro h
    choose f hf using fun i j ↦ ((he i j).mpr (h i j)).exists
    have hh (N) : (Matrix.of f).map (change R N) = Y N := by
      ext i j : 1
      exact hf i j N
    exact ⟨_, hh, fun Z hz ↦ matrix_eq_of_forall_map_eq fun N ↦ (hz N).trans (hh N).symm⟩


variable [Fintype m] [Fintype n]

/-- Horizontality can be checked on the coefficient jets. -/
theorem horizontal_iff (A : Matrix m m R⟦X⟧⸨X⸩) (B : Matrix n n R⟦X⟧⸨X⸩)
    (q : R⟦X⟧ˣ) (G : Matrix m n R⟦X⟧⸨X⸩) :
    A * G.map (rescale q) = G * B ↔ ∀ N,
      A.map (change R N) * (G.map (change R N)).map
        (rescale (Units.map (jet R N).toRingHom.toMonoidHom q)) =
      G.map (change R N) * B.map (change R N) := by
  have he (N) : (G.map (rescale q)).map (change R N) =
      (G.map (change R N)).map (rescale (Units.map (jet R N).toRingHom.toMonoidHom q)) := by
    ext i j : 1
    exact mapRingHom_rescale _ _ _
  constructor
  · intro h N
    rw [← he, ← Matrix.map_mul, ← Matrix.map_mul, h]
  · intro h
    apply matrix_eq_of_forall_map_eq
    intro N
    rw [Matrix.map_mul, Matrix.map_mul, he, h]

/-- Invertibility requires uniform control on the pole orders of the inverses. -/
theorem isUnit_iff [DecidableEq n] (G : Matrix n n R⟦X⟧⸨X⸩) :
    IsUnit G ↔ ∃ Z : ∀ N, Matrix n n (Base R N)⸨X⸩,
      (∀ N, G.map (change R N) * Z N = 1) ∧ Bounded Z := by
  constructor
  · intro h
    obtain ⟨H, hh⟩ := isUnit_iff_exists_inv.mp h
    refine ⟨fun N ↦ H.map (change R N), fun N ↦ ?_, fun i j ↦ ?_⟩
    · rw [← Matrix.map_mul, hh, Matrix.map_one] <;> simp
    · refine ⟨(H i j).order, fun N k hk ↦ ?_⟩
      simp [change, coeff_eq_zero_of_lt_order hk]
  · rintro ⟨Z, hz, hm⟩
    have hc (N) : (Z (N + 1)).map (step R N) = Z N := by
      have hh : (G.map (change R (N + 1))).map (step R N) = G.map (change R N) := by
        ext i j : 1
        exact LaurentSeries.map_algHomOfDvd_map_jet N.le_succ (G i j)
      apply (isUnit_iff_exists_inv.mpr ⟨_, hz N⟩).mul_left_cancel
      rw [hz, ← hh, ← Matrix.map_mul, hz, Matrix.map_one] <;> simp
    obtain ⟨H, hh, _⟩ := (existsUnique_matrix_iff Z hc).mpr hm
    refine isUnit_iff_exists_inv.mpr ⟨H, matrix_eq_of_forall_map_eq fun N ↦ ?_⟩
    rw [Matrix.map_mul, hh, hz, Matrix.map_one] <;> simp

/-- Exact lifting criterion for a compatible family of invertible horizontal maps. -/
theorem existsUnique_gauge_iff [DecidableEq n] (A B : Matrix n n R⟦X⟧⸨X⸩) (q : R⟦X⟧ˣ)
    (Y : ∀ N, Matrix n n (Base R N)⸨X⸩)
    (hY : ∀ N, (Y (N + 1)).map (step R N) = Y N)
    (hh : ∀ N, A.map (change R N) *
        (Y N).map (rescale (Units.map (jet R N).toRingHom.toMonoidHom q)) =
      Y N * B.map (change R N)) :
    (∃! G : Matrix n n R⟦X⟧⸨X⸩, IsUnit G ∧ A * G.map (rescale q) = G * B ∧
        ∀ N, G.map (change R N) = Y N) ↔
      Bounded Y ∧ ∃ Z : ∀ N, Matrix n n (Base R N)⸨X⸩,
        (∀ N, Y N * Z N = 1) ∧ Bounded Z := by
  constructor
  · rintro ⟨G, ⟨hu, _, he⟩, _⟩
    refine ⟨(existsUnique_matrix_iff Y hY).mp ⟨G, he,
      fun F hF ↦ matrix_eq_of_forall_map_eq fun N ↦ (hF N).trans (he N).symm⟩, ?_⟩
    simpa only [he] using (isUnit_iff G).mp hu
  · rintro ⟨hb, hz⟩
    obtain ⟨G, hg, hgu⟩ := (existsUnique_matrix_iff Y hY).mpr hb
    refine ⟨G, ⟨(isUnit_iff G).mpr ?_, (horizontal_iff A B q G).mpr ?_, hg⟩, fun H h ↦ hgu H h.2.2⟩
    · simpa only [hg] using hz
    · simpa only [hg] using hh

end LaurentSeries.CoefficientJet

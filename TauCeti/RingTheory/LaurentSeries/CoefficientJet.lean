/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Jet
public import TauCeti.RingTheory.HahnSeries.Map
public import Mathlib.RingTheory.LaurentSeries

/-!
# Laurent series over a power series base from coefficient jets

Write `s` for the base variable and `X` for the Laurent variable. A compatible family
over the rings `R[s]/(s^N)` comes from a Laurent series over `R⟦s⟧` exactly when the
powers of `X` have a common lower bound across the entire tower. This also detects
units by a uniform bound on the inverses. Their compatibility follows from uniqueness.
-/

public section

open scoped PowerSeries LaurentSeries Polynomial
open PowerSeries HahnSeries

namespace LaurentSeries
variable {R : Type*} [CommRing R]

local notation "Jet" R:max N:max => AdjoinRoot (Polynomial.X ^ N : R[X])

/-- Truncating a coefficient jet to a shorter length gives the shorter jet. -/
@[simp] theorem map_algHomOfDvd_map_jet {N M : ℕ} (h : N ≤ M) (x : R⟦X⟧⸨X⸩) :
    mapRingHom ((AdjoinRoot.algHomOfDvd R (Polynomial.X ^ M : R[X])
      (Polynomial.X ^ N) (pow_dvd_pow Polynomial.X h)) : _ →+* _)
        (mapRingHom (jet R M : R⟦X⟧ →+* Jet R M) x) =
          mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) x := by
  ext i
  rw [coeff_mapRingHom, coeff_mapRingHom, coeff_mapRingHom]
  exact algHomOfDvd_jet h (x.coeff i)

/-- All base jets together detect equality of Laurent series. -/
theorem eq_of_forall_map_jet_eq {x y : R⟦X⟧⸨X⸩}
    (h : ∀ N, mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) x =
          mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) y) :
    x = y := by
  ext i : 2
  exact eq_of_forall_jet_eq fun N ↦ by
    simpa only [coeff_mapRingHom, AlgHom.coe_toRingHom] using
      congrArg (fun z ↦ z.coeff i) (h N)

/-- The only obstruction to lifting compatible Laurent series is an unbounded pole order. -/
theorem existsUnique_map_jet_iff
    (y : ∀ N : ℕ, (Jet R N)⸨X⸩)
    (hy : ∀ N, mapRingHom ((AdjoinRoot.algHomOfDvd R (Polynomial.X ^ (N + 1) : R[X])
      (Polynomial.X ^ N) (pow_dvd_pow Polynomial.X N.le_succ)) : _ →+* _) (y (N + 1)) = y N) :
    (∃! x : R⟦X⟧⸨X⸩, ∀ N, mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) x = y N) ↔
      ∃ b : ℤ, ∀ N i, i < b → (y N).coeff i = 0 := by
  constructor
  · rintro ⟨x, hx, _⟩
    refine ⟨x.order, fun N i hi ↦ ?_⟩
    rw [← hx, coeff_mapRingHom, coeff_eq_zero_of_lt_order hi, map_zero]
  · rintro ⟨b, hb⟩
    choose f hf using fun i : ℤ ↦ exists_forall_jet_eq (fun N ↦ (y N).coeff i)
      (fun N ↦ by
        simpa only [coeff_mapRingHom, AlgHom.coe_toRingHom] using
          congrArg (fun z ↦ z.coeff i) (hy N))
    have h : BddBelow (Function.support f) := by
      refine ⟨b, fun i hi ↦ le_of_not_gt fun h ↦ hi ?_⟩
      exact eq_of_forall_jet_eq fun N ↦ by rw [hf, hb N i h, map_zero]
    have he (N : ℕ) : mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) (ofSuppBddBelow f h) = y N := by
      ext i
      rw [coeff_mapRingHom, coeff_ofSuppBddBelow]
      exact hf i N
    exact ⟨_, he, fun z hz ↦ eq_of_forall_map_jet_eq fun N ↦ (hz N).trans (he N).symm⟩

/-- A series is invertible exactly when inverses over all base jets admit a common
lower bound on their exponents. -/
theorem isUnit_iff_exists_uniform_inv (x : R⟦X⟧⸨X⸩) :
    IsUnit x ↔ ∃ b : ℤ, ∀ N : ℕ, ∃ y : (Jet R N)⸨X⸩,
      mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) x * y = 1 ∧ ∀ i, i < b → y.coeff i = 0 := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hx
    refine ⟨z.order, fun N ↦ ⟨mapRingHom (jet R N : R⟦X⟧ →+* Jet R N) z, ?_, ?_⟩⟩
    · rw [← map_mul, hz, map_one]
    · intro i hi
      rw [coeff_mapRingHom, coeff_eq_zero_of_lt_order hi, map_zero]
  · rintro ⟨b, hb⟩
    choose y hy hm using hb
    have hc (N : ℕ) : mapRingHom ((AdjoinRoot.algHomOfDvd R (Polynomial.X ^ (N + 1) : R[X])
        (Polynomial.X ^ N) (pow_dvd_pow Polynomial.X N.le_succ)) : _ →+* _) (y (N + 1)) = y N := by
      apply (isUnit_iff_exists_inv.mpr ⟨_, hy N⟩).mul_left_cancel
      rw [hy, ← map_algHomOfDvd_map_jet N.le_succ, ← map_mul, hy, map_one]
    obtain ⟨z, hz, _⟩ := (existsUnique_map_jet_iff y hc).mpr ⟨b, hm⟩
    refine isUnit_iff_exists_inv.mpr ⟨z, eq_of_forall_map_jet_eq fun N ↦ ?_⟩
    rw [map_mul, hz, hy, map_one]

end LaurentSeries

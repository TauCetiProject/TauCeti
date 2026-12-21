/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Norms of negatives, congruences and shifted power-basis generators

Elementary properties of the algebra norm `Algebra.norm R` of a finite free `R`-algebra `S`.

* `Algebra.norm_neg`: `N(-x) = (-1) ^ [S : R] * N(x)`. It converts between the two sign
  conventions `ζ - 1` and `1 - ζ` for norms of cyclotomic elements. Its special case
  `Algebra.norm_neg_one` is `N(-1) = (-1) ^ [S : R]`.
* `Algebra.dvd_norm_sub_norm_of_algebraMap_dvd_sub`: if `r` divides `x - y`, then `r` divides
  `N(x) - N(y)`; the norm preserves congruences modulo scalars.
* `PowerBasis.norm_algebraMap_sub_gen`: for a power basis with generator `x`,
  `N(r - x) = f(r)`, where `f` is the minimal polynomial of `x` over `R`. This is the
  characteristic-polynomial form of Mathlib's `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly`,
  which is the case `r = 0` up to the sign `(-1) ^ deg f`.

For a finite extension of fields `L / K`, `Algebra.mem_map_unitsMap_norm_of_norm_eq` says that a
unit of `K` which is the norm of an element of `L` lying in a subgroup `H` of `Lˣ` lies in the image
of `H` under the norm on units.
-/

public section

open Polynomial

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

/-- The norm of `-x` is `(-1) ^ [S : R]` times the norm of `x`. -/
theorem Algebra.norm_neg [Module.Free R S] (x : S) :
    Algebra.norm R (-x) = (-1) ^ Module.finrank R S * Algebra.norm R x := by
  rw [← neg_one_mul, ← map_one (algebraMap R S), ← map_neg, map_mul, Algebra.norm_algebraMap]

/-- The norm of `-1` is `(-1) ^ [S : R]`. -/
theorem Algebra.norm_neg_one [Module.Free R S] :
    Algebra.norm R (-1 : S) = (-1) ^ Module.finrank R S := by
  rw [Algebra.norm_neg, map_one, mul_one]

/-- **The norm preserves congruences modulo a scalar.** If `r` divides `x - y` in `S`, then `r`
divides `N(x) - N(y)` in `R`, although the norm is not additive. -/
theorem Algebra.dvd_norm_sub_norm_of_algebraMap_dvd_sub {r : R} {x y : S}
    (h : algebraMap R S r ∣ x - y) : r ∣ Algebra.norm R x - Algebra.norm R y := by
  classical
  by_cases hb : ∃ s : Finset S, Nonempty (Module.Basis s R S)
  swap
  · simp [Algebra.norm_eq_one_of_not_exists_basis R hb]
  obtain ⟨s, ⟨b⟩⟩ := hb
  obtain ⟨z, hz⟩ := h
  -- The matrices of `x = r • z + y` and of `y` agree modulo `r`, hence so do their determinants.
  rw [sub_eq_iff_eq_add.mp hz, ← Algebra.smul_def, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq, Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b,
    RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r)]

/-- For a power basis with generator `x`, the norm of `r - x` is the value at `r` of the minimal
polynomial of `x`: the matrix of multiplication by `x` has the minimal polynomial as its
characteristic polynomial. -/
theorem PowerBasis.norm_algebraMap_sub_gen (pb : PowerBasis R S) (r : R) :
    Algebra.norm R (algebraMap R S r - pb.gen) = (minpoly R pb.gen).eval r := by
  rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes, ← charpoly_leftMulMatrix,
    Matrix.eval_charpoly]
  simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

/-- Let `L / K` be a finite extension of fields and `H` a subgroup of `Lˣ`. If `x ∈ L` has norm a
unit `u` of `K` and every unit of `L` with value `x` lies in `H`, then `u` lies in the image of `H`
under the norm on units. -/
theorem Algebra.mem_map_unitsMap_norm_of_norm_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {H : Subgroup Lˣ} {x : L} (hx : ∀ v : Lˣ, (v : L) = x → v ∈ H)
    {u : Kˣ} (hu : Algebra.norm K x = u) :
    u ∈ H.map (Units.map (Algebra.norm K : L →* K)) := by
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.1 (hu ▸ u.ne_zero)
  exact ⟨Units.mk0 x hx0, hx _ rfl, Units.ext (by simp [hu])⟩

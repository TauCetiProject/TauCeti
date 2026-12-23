/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Norms of negatives and of shifted power-basis generators

Elementary evaluations of the algebra norm `Algebra.norm R` of a finite free `R`-algebra `S`.

* `Algebra.norm_neg`: `N(-x) = (-1) ^ [S : R] * N(x)`. It converts between the two sign
  conventions `ζ - 1` and `1 - ζ` for norms of cyclotomic elements. Its special case
  `Algebra.norm_neg_one` is `N(-1) = (-1) ^ [S : R]`.
* `PowerBasis.norm_algebraMap_sub_gen`: for a power basis with generator `x`,
  `N(r - x) = f(r)`, where `f` is the minimal polynomial of `x` over `R`. This is the
  characteristic-polynomial form of Mathlib's `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly`,
  which is the case `r = 0` up to the sign `(-1) ^ deg f`.
* `PowerBasis.norm_one_sub_gen_mul_algebraMap`: in the same situation `N(1 - x u) = u ^ d f(u⁻¹)`
  for a unit `u` of `R`, where `d = deg f`.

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

/-- For a power basis with generator `x`, the norm of `r - x` is the value at `r` of the minimal
polynomial of `x`: the matrix of multiplication by `x` has the minimal polynomial as its
characteristic polynomial. -/
theorem PowerBasis.norm_algebraMap_sub_gen (pb : PowerBasis R S) (r : R) :
    Algebra.norm R (algebraMap R S r - pb.gen) = (minpoly R pb.gen).eval r := by
  rw [Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes, ← charpoly_leftMulMatrix,
    Matrix.eval_charpoly]
  simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

/-- For a power basis with generator `x` and a unit `u` of `R`, the norm of `1 - x u` is
`u ^ d f(u⁻¹)`, where `f` is the minimal polynomial of `x` and `d` is its degree. -/
theorem PowerBasis.norm_one_sub_gen_mul_algebraMap (pb : PowerBasis R S) (u : Rˣ) :
    Algebra.norm R (1 - pb.gen * algebraMap R S u) =
      u ^ (minpoly R pb.gen).natDegree * (minpoly R pb.gen).eval ((u⁻¹ : Rˣ) : R) := by
  nontriviality R
  have := Module.Free.of_basis pb.basis
  rw [← pb.norm_algebraMap_sub_gen, pb.natDegree_minpoly, ← pb.finrank,
    ← Algebra.norm_algebraMap (S := S), ← map_mul, mul_sub, ← map_mul, Units.mul_inv, map_one,
    Algebra.commutes]

/-- Let `L / K` be a finite extension of fields and `H` a subgroup of `Lˣ`. If `x ∈ L` has norm a
unit `u` of `K` and every unit of `L` with value `x` lies in `H`, then `u` lies in the image of `H`
under the norm on units. -/
theorem Algebra.mem_map_unitsMap_norm_of_norm_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {H : Subgroup Lˣ} {x : L} (hx : ∀ v : Lˣ, (v : L) = x → v ∈ H)
    {u : Kˣ} (hu : Algebra.norm K x = u) :
    u ∈ H.map (Units.map (Algebra.norm K : L →* K)) := by
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.1 (hu ▸ u.ne_zero)
  exact ⟨Units.mk0 x hx0, hx _ rfl, Units.ext (by simp [hu])⟩

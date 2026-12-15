/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.PowerSeries.Frobenius.Basis

import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Coleman's norm on power series

Write `Y = 1 + X` and let `φ` substitute `Y ^ p - 1` for `X`. Through `φ` the power series ring
`R⟦X⟧` is an algebra over itself, `PowerSeries.frobeniusAlgebra`. Coleman's norm `N` is the
native determinant norm `Algebra.norm` of this algebra; its values lie in the base copy of
`R⟦X⟧`. Over a `p`-adically complete ring in which `p` is a nonzerodivisor, for instance over
`ℤ_[p]` or the integers of a finite unramified extension of `ℚ_[p]`, the algebra is free of rank
`p` with basis `1, Y, …, Y ^ (p - 1)`, and `N f` is the determinant of multiplication by `f` in
this basis (`Algebra.norm_eq_matrix_det` applied to `PowerSeries.frobeniusBasis`).

Since `N` is a monoid homomorphism, `N 1 = 1` and `N (f * g) = N f * N g`. On Frobenius scalars
`N (φ a) = a ^ p`, and in particular `N (C c) = C (c ^ p)`. The generator `Y` has minimal
polynomial `Z ^ p - Y` over the Frobenius scalars, so the characteristic polynomial of
multiplication by `Y` gives `N (φ a - Y) = a ^ p - Y`. This yields `N Y = s * Y` and `N X = s * X`
with `s = (-1) ^ (p - 1)`: the sign is trivial for odd `p` and is `-1` at `p = 2`.

The units of `R⟦X⟧` fixed by `N` form the subgroup `PowerSeries.frobeniusNormFixedUnits`, the
domain of Coleman's interpolation of norm-compatible systems of local units. A constant unit
`C c` is norm-fixed exactly when `c ^ (p - 1) = 1`.

## Main definitions

* `PowerSeries.frobeniusNormFixedUnits R p`: the subgroup of units `u` of `R⟦X⟧` with `N u = u`.

## Main results

* `PowerSeries.norm_frobeniusAlgebra_frobeniusSubst`: `N (φ a) = a ^ p`.
* `PowerSeries.norm_frobeniusAlgebra_C`: `N (C c) = C (c ^ p)`.
* `PowerSeries.norm_frobeniusAlgebra_frobeniusSubst_sub_one_add_X`: `N (φ a - Y) = a ^ p - Y`.
* `PowerSeries.norm_frobeniusAlgebra_one_add_X`: `N Y = (-1) ^ (p - 1) * Y`.
* `PowerSeries.norm_frobeniusAlgebra_X`: `N X = (-1) ^ (p - 1) * X`.
* `PowerSeries.units_map_C_mem_frobeniusNormFixedUnits_iff`: the constant unit `C c` is
  norm-fixed if and only if `c ^ (p - 1) = 1`.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), Lemma 10.8 and Proposition 10.10.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Lemma 2.2.5.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

/-! ### Norm-fixed units -/

variable (R) in
/-- The units of `R⟦X⟧` fixed by Coleman's norm, the determinant norm of `R⟦X⟧` as an algebra
over itself through the Frobenius substitution `f ↦ f ((1 + X) ^ p - 1)`. -/
noncomputable def frobeniusNormFixedUnits : Subgroup R⟦X⟧ˣ :=
  (Units.map N).eqLocus (MonoidHom.id _)

/-- A unit is norm-fixed exactly when its underlying series is fixed by Coleman's norm. -/
@[simp]
theorem mem_frobeniusNormFixedUnits {u : R⟦X⟧ˣ} :
    u ∈ frobeniusNormFixedUnits R p ↔ N u = u :=
  Units.ext_iff

/-! ### Values of the norm -/

section Basis

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R))

include hp

/-- **Norm of a Frobenius scalar.** Coleman's norm sends `φ a` to `a ^ p`. -/
@[simp]
theorem norm_frobeniusAlgebra_frobeniusSubst (a : R⟦X⟧) :
    N (frobeniusSubst R p a) = a ^ p := by
  rw [← algebraMap_frobeniusAlgebra_apply]
  exact (letI := frobeniusAlgebra R p
    Algebra.norm_algebraMap_of_basis (frobeniusBasis R p hp) a).trans (by rw [Fintype.card_fin])

/-- **Norm of a constant.** Coleman's norm sends the constant `C c` to `C (c ^ p)`. -/
@[simp]
theorem norm_frobeniusAlgebra_C (c : R) : N (C c) = C (c ^ p) := by
  rw [← frobeniusSubst_C p c, norm_frobeniusAlgebra_frobeniusSubst p hp, map_pow]

/-- Coleman's norm of `-f` is `(-1) ^ p` times the norm of `f`. -/
theorem norm_frobeniusAlgebra_neg (f : R⟦X⟧) : N (-f) = (-1) ^ p * N f := by
  have h : N (-1) = (-1) ^ p := by simpa using norm_frobeniusAlgebra_frobeniusSubst p hp (-1)
  rw [neg_eq_neg_one_mul, map_mul, h]

/-- **The characteristic polynomial of `1 + X`.** For every scalar `a`, Coleman's norm of
`φ a - (1 + X)` is `a ^ p - (1 + X)`. Equivalently, multiplication by `1 + X` has characteristic
polynomial `Z ^ p - (1 + X)` over the Frobenius scalars. -/
theorem norm_frobeniusAlgebra_frobeniusSubst_sub_one_add_X (a : R⟦X⟧) :
    N (frobeniusSubst R p a - (1 + X)) = a ^ p - (1 + X) := by
  -- The Frobenius algebra is supplied term by term rather than as a local instance of the whole
  -- proof: the scalar matrices over the base copy of `R⟦X⟧` use the ordinary self-algebra, which
  -- such an instance would shadow.
  let pb := frobeniusPowerBasis R p hp
  have hchar := Matrix.eval_charpoly
    (letI := frobeniusAlgebra R p; Algebra.leftMulMatrix pb.basis pb.gen) a
  rw [(letI := frobeniusAlgebra R p; charpoly_leftMulMatrix pb), frobeniusPowerBasis_gen,
    minpoly_frobeniusAlgebra_one_add_X p hp] at hchar
  have hcomm := @AlgHom.commutes _ _ _ _ _ _ (frobeniusAlgebra R p) _
    (@Algebra.leftMulMatrix _ _ _ _ (frobeniusAlgebra R p) _ _ _
      (@PowerBasis.basis _ _ _ _ (frobeniusAlgebra R p) pb)) a
  rw [(letI := frobeniusAlgebra R p; Algebra.norm_eq_matrix_det pb.basis),
    ← algebraMap_frobeniusAlgebra_apply, map_sub, hcomm, Matrix.algebraMap_eq_diagonal]
  simpa [Pi.algebraMap_def] using hchar.symm

/-- Coleman's norm of `(1 + X) - φ a` is `(-1) ^ (p - 1) * ((1 + X) - a ^ p)`. -/
theorem norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst (a : R⟦X⟧) :
    N (1 + X - frobeniusSubst R p a) = (-1) ^ (p - 1) * (1 + X - a ^ p) := by
  rw [← neg_sub, norm_frobeniusAlgebra_neg p hp,
    norm_frobeniusAlgebra_frobeniusSubst_sub_one_add_X p hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fact.out : p.Prime).ne_zero
  rw [Nat.add_sub_cancel]
  ring

/-- **Norm of one plus the variable.** `N (1 + X) = (-1) ^ (p - 1) * (1 + X)`; the sign is
trivial for odd `p`, and `N (1 + X) = -(1 + X)` at `p = 2`. -/
theorem norm_frobeniusAlgebra_one_add_X : N (1 + X) = (-1) ^ (p - 1) * (1 + X) := by
  simpa [(Fact.out : p.Prime).ne_zero] using
    norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst p hp 0

/-- **Norm of the variable.** `N X = (-1) ^ (p - 1) * X`; the sign is trivial for odd `p`, and
`N X = -X` at `p = 2`. -/
theorem norm_frobeniusAlgebra_X : N X = (-1) ^ (p - 1) * X := by
  simpa using norm_frobeniusAlgebra_one_add_X_sub_frobeniusSubst p hp 1

/-- **Norm-fixed constant units.** The constant unit `C c` is fixed by Coleman's norm if and
only if `c ^ (p - 1) = 1`. At `p = 2` only `1` is fixed, while `-1` is fixed for odd `p`. -/
theorem units_map_C_mem_frobeniusNormFixedUnits_iff (c : Rˣ) :
    Units.map ((C : R →+* R⟦X⟧) : R →* R⟦X⟧) c ∈ frobeniusNormFixedUnits R p ↔
      c ^ (p - 1) = 1 := by
  rw [mem_frobeniusNormFixedUnits, Units.coe_map, MonoidHom.coe_ofClass,
    norm_frobeniusAlgebra_C p hp, C_injective.eq_iff, ← Units.val_pow_eq_pow_val, Units.val_inj,
    ← mul_eq_right (a := c ^ (p - 1)) (b := c), ← pow_succ,
    Nat.sub_add_cancel (Fact.out : p.Prime).one_le]

end Basis

end PowerSeries

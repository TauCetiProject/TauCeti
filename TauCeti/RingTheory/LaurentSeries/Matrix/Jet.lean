/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.PowerSeries.Matrix.Jet
import TauCeti.Data.Matrix.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Detecting poles of right inverses on finite jets

`TauCeti.LaurentSeries.exists_mul_eq_one_and_le_orderTop_iff_jet` tests a bound on a
right inverse of a rectangular Laurent matrix over any commutative ring. For pole
bounds `a` on the matrix and `b` on its inverse, the test needs only the coefficients
of the regularized matrix through degree `a + b`.

After any change of coefficients, `map_mapRingHom_eq_iff_forall_jet` compares the
localized map with the map obtained from the tower of scalar extensions, and
`exists_mul_eq_one_and_le_orderTop_map_iff_jet` tests the bound over the new ring.
The latter only requires a right multiple over the new ring.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial

namespace TauCeti.LaurentSeries
open _root_.HahnSeries

variable {m n : Type*}
section
variable {R : Type*} [CommRing R] [DecidableEq m] [Fintype n]

/-- Suppose `P = X ^ a • A` is regular. A Laurent right inverse of `A` with orders at
least `a - d` exists exactly when the equation `P * Y = X ^ d • 1` has a solution
modulo `X ^ N`, for any `N > d`. Both the shift `a` and the order bound may be negative. -/
theorem exists_mul_eq_one_and_le_orderTop_iff_jet
    {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ} {d N : ℕ}
    (hP : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A) (hN : d < N) :
    (∃ B : Matrix n m R⸨X⸩, A * B = 1 ∧ ∀ i j, ((a - d : ℤ) : WithTop ℤ) ≤ (B i j).orderTop) ↔
      ∃ Y, P.map (PowerSeries.jet R N) * Y =
        PowerSeries.jet R N (PowerSeries.X ^ d) • (1 : Matrix m m _) := by
  rw [← PowerSeries.exists_mul_eq_X_pow_smul_one_iff_jet P hN]
  have h (B : Matrix n m R⸨X⸩) (Q : Matrix n m R⟦X⟧)
      (hQ : Q.map (ofPowerSeries ℤ R) = single (d - a) (1 : R) • B) :
      P * Q = (PowerSeries.X ^ d : R⟦X⟧) • (1 : Matrix m m R⟦X⟧) ↔ A * B = 1 := by
    rw [← (Matrix.map_injective (m := m) (n := m)
      (ofPowerSeries_injective (Γ := ℤ) (R := R))).eq_iff, Matrix.map_mul, hP, hQ,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, single_mul_single, add_sub_cancel, one_mul,
      Matrix.map_smul_one, ofPowerSeries_X_pow]
    exact (show IsUnit (single (d : ℤ) (1 : R)) from
      ⟨unitX ^ (d : ℤ), val_unitX_zpow _⟩).isRegular.left.isSMulRegular.matrix.eq_iff
  constructor
  · rintro ⟨B, he, hb⟩
    obtain ⟨Q, hQ⟩ := exists_map_ofPowerSeries_eq_single_smul B (d - a)
      (by simpa only [neg_sub] using hb)
    exact ⟨Q, (h B Q hQ).mpr he⟩
  · rintro ⟨Q, hQ⟩
    let B := single (a - d) (1 : R) • Q.map (ofPowerSeries ℤ R)
    refine ⟨B, (h B Q ?_).mp hQ, fun i j ↦ ?_⟩
    · simp [B, smul_smul, sub_add_sub_cancel]
    · refine le_orderTop_iff_forall.mpr fun k hk ↦ ?_
      have hk' : k < a - d := by exact_mod_cast hk
      simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, coeff_single_mul]
      rw [PowerSeries.coeff_coe, ite_eq_left (sub_neg.mpr hk'), mul_zero]
end

/-- A regularization by a power of the variable remains one after any coefficient map. -/
theorem map_ofPowerSeries_map_eq_single_smul {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S)
    {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ}
    (hP : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A) :
    (P.map (PowerSeries.map φ)).map (ofPowerSeries ℤ S) =
      single a (1 : S) • A.map (mapRingHom φ) := by
  have he := congrArg (fun M ↦ M.map (mapRingHom (Γ := ℤ) φ)) hP
  rw [Matrix.map_smul' _ _ _ (map_mul (mapRingHom φ)), mapRingHom_single, map_one] at he
  refine Eq.trans ?_ he
  ext i j : 1
  simp only [Matrix.map_apply, mapRingHom_apply, map_ofPowerSeries]

variable {R S : Type*} [CommRing R] [CommRing S]

/-- After clearing poles by the same power, a Laurent matrix is the image of another
under a coefficient map exactly when its jets are the images of the original jets. -/
theorem map_mapRingHom_eq_iff_forall_jet (φ : R →+* S)
    {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ}
    (hP : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A)
    {B : Matrix m n S⸨X⸩} {Q : Matrix m n S⟦X⟧}
    (hQ : Q.map (ofPowerSeries ℤ S) = single a (1 : S) • B) :
    A.map (mapRingHom φ) = B ↔ ∀ N,
      (P.map (PowerSeries.jet R N)).map (AdjoinRoot.map φ (Polynomial.X ^ N : R[X])
        (Polynomial.X ^ N : S[X]) (by simp)) = Q.map (PowerSeries.jet S N) := by
  have hu : IsUnit (single a (1 : S)) := ⟨unitX ^ a, val_unitX_zpow _⟩
  rw [← hu.isRegular.left.isSMulRegular.matrix.eq_iff, ← map_ofPowerSeries_map_eq_single_smul φ hP,
    ← hQ, (Matrix.map_injective (ofPowerSeries_injective (Γ := ℤ) (R := S))).eq_iff,
    PowerSeries.matrix_eq_iff_forall_map_jet_eq]
  exact forall_congr' fun N ↦ iff_of_eq (congrArg (· = Q.map (PowerSeries.jet S N))
    (Matrix.ext fun i j ↦ (PowerSeries.map_jet φ (P i j)).symm))

/-- A Laurent matrix acquires a right inverse with orders at least `a - d` over `S`
exactly when the jet of its regularization by `X ^ a`, extended to `S`, admits a
right multiple equal to `X ^ d • 1` at a single level `N > d`. -/
theorem exists_mul_eq_one_and_le_orderTop_map_iff_jet [DecidableEq m] [Fintype n]
    (φ : R →+* S) {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ} {d N : ℕ}
    (hP : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A) (hN : d < N) :
    (∃ B : Matrix n m S⸨X⸩, A.map (mapRingHom φ) * B = 1 ∧
      ∀ i j, ((a - d : ℤ) : WithTop ℤ) ≤ (B i j).orderTop) ↔
      ∃ Y, (P.map (PowerSeries.jet R N)).map (AdjoinRoot.map φ (Polynomial.X ^ N : R[X])
        (Polynomial.X ^ N : S[X]) (by simp)) * Y =
        PowerSeries.jet S N (PowerSeries.X ^ d) • (1 : Matrix m m _) := by
  have h := map_ofPowerSeries_map_eq_single_smul φ hP
  rw [exists_mul_eq_one_and_le_orderTop_iff_jet h hN,
    (map_mapRingHom_eq_iff_forall_jet φ hP h).mp rfl N]
end TauCeti.LaurentSeries

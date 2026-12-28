/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
public import TauCeti.RingTheory.LaurentSeries.Jet

/-!
# Determinant and tensor comparisons on the punctured formal disc

In local frames let `P = X ^ a • A` and `Q = X ^ b • B` be regular matrices.
To compare entries in degrees below `k` after a change of coefficients, one can
first change coefficients on a finite jet of each regular matrix.

* For the determinant of an `n` by `n` matrix the jet length is `max 0 (k + n * a)`.
* For a tensor product the jet length is `max 0 (k + a + b)` for each factor.

The comparison series on the new base are regularized by the corresponding
exponents `n * a` and `a + b`. The coefficient rings can have zero divisors.
-/

public section

open scoped PowerSeries LaurentSeries Kronecker

namespace TauCeti.LaurentSeries

open _root_.HahnSeries Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
variable {m n l t : Type*}

/-- Test the determinant of the extended matrix against a Laurent series to any
integer precision by extending the jet of the regular matrix and taking its determinant. -/
theorem le_orderTop_det_map_sub_iff_jet [Fintype n] [DecidableEq n] (φ : R →+* S)
    {A : Matrix n n R⸨X⸩} {P : Matrix n n R⟦X⟧} {a : ℤ}
    (h : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A)
    {g : S⸨X⸩} {q : S⟦X⟧}
    (hg : ofPowerSeries ℤ S q = single (Fintype.card n • a) (1 : S) * g) (k : ℤ) :
    (k : WithTop ℤ) ≤ ((A.map (mapRingHom φ)).det - g).orderTop ↔
      let N := (k + Fintype.card n • a).toNat
      ((P.map (PowerSeries.jet R N)).map (PowerSeries.jetMap φ N)).det = PowerSeries.jet S N q := by
  have hd : ofPowerSeries ℤ R P.det = single (Fintype.card n • a) (1 : R) * A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, det_smul, single_pow, one_pow]
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
    le_orderTop_mapRingHom_sub_iff_jet φ hd hg]
  dsimp only
  rw [AlgHom.map_det, RingHom.map_det, AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply]

/-- The tensor product of the extended matrices agrees with `C` in degrees below
`k` exactly when the Kronecker product of the extended jets agrees with the jet of
the regularization of `C`. The matrices may be rectangular. -/
theorem forall_le_orderTop_kronecker_sub_iff_jet (φ : R →+* S)
    {A : Matrix m n R⸨X⸩} {P : Matrix m n R⟦X⟧} {a : ℤ}
    (ha : P.map (ofPowerSeries ℤ R) = single a (1 : R) • A)
    {B : Matrix l t R⸨X⸩} {Q : Matrix l t R⟦X⟧} {b : ℤ}
    (hb : Q.map (ofPowerSeries ℤ R) = single b (1 : R) • B)
    {C : Matrix (m × l) (n × t) S⸨X⸩} {T : Matrix (m × l) (n × t) S⟦X⟧}
    (hc : T.map (ofPowerSeries ℤ S) = single (a + b) (1 : S) • C) (k : ℤ) :
    (∀ i j, (k : WithTop ℤ) ≤
      (((A.map (mapRingHom φ) ⊗ₖ B.map (mapRingHom φ)) - C) i j).orderTop) ↔
      let N := (k + (a + b)).toNat
      let ψ := PowerSeries.jetMap φ N
      ((P.map (PowerSeries.jet R N)).map ψ ⊗ₖ (Q.map (PowerSeries.jet R N)).map ψ) =
        T.map (PowerSeries.jet S N) := by
  have he : (P ⊗ₖ Q).map (ofPowerSeries ℤ R) = single (a + b) (1 : R) • (A ⊗ₖ B) := by
    rw [map_kronecker, ha, hb, smul_kronecker, kronecker_smul, smul_smul,
      single_mul_single, one_mul]
  dsimp only
  rw [← map_kronecker, ← map_kronecker, ← map_kronecker, ← Matrix.ext_iff]
  simp only [Matrix.sub_apply, Matrix.map_apply]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  apply le_orderTop_mapRingHom_sub_iff_jet φ (a := a + b)
  · simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using congr($he i j)
  · simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using congr($hc i j)

end TauCeti.LaurentSeries

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Algebra.Ring.Idempotent.UnitCorrection
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair

/-!
# Square matrices over the integral finite adeles, place by place

Let `R` be a Dedekind domain with fraction field `K` and `Ô = ∏_v O_v` its integral finite
adeles. This file proves that a square matrix over `Ô` is invertible as soon as its reduction
modulo every finite place `v` is invertible over the residue field of `O_v`, and uses this to
correct any square matrix `a` over `Ô` to an invertible one of the form
`a + (1 - a * x) * c * (1 - y * a)`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.coe_algebraMap_integralAdeles`: the image of `y ∈ R` in `Ô`,
  as a finite adele, is the image of `y` through `K`.
* `IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_isUnit_mapMatrix_residue`: a square matrix
  over `Ô` is invertible if its reduction at every finite place is invertible.
* `IsDedekindDomain.FiniteAdeleRing.exists_isUnit_add_mul_mul`: for square matrices `a`, `x`, `y`
  over `Ô`, some `a + (1 - a * x) * c * (1 - y * a)` is invertible.

## Method

For the second result, diagonalize `a = P * D * Q` over the valuation pair `Ô`
(`Subring.IsValuationPair.exists_eq_mul_diagonal_mul`) and take `c = P * e * Q` for the diagonal
idempotent `e` that is `1` exactly where the diagonal entry of `D` vanishes modulo the place.
Modulo each place, `D` and `e` then satisfy the hypotheses of
`TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul`.

## References

* Ported from `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0; it
  descends from `lsernau/grh-lean`), file `src/Lib/Adelic/Witt/WittTheorem.lean`
  (`New.isUnit_of_forall_isUnit_reduceAt`, `New.exists_isUnit_add_Ô`). The statements are recast
  on Tau Ceti's `integralAdeles` of a general Dedekind domain, with `integralAdelesEquivPi` and
  `IsLocalRing.residue` in place of the source's `reduceAt` and `idem`.
-/

public section

open Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The image of `y ∈ R` in the integral finite adeles `Ô`, viewed as a finite adele, is the
image of `y` in `K` viewed as a principal finite adele. -/
theorem coe_algebraMap_integralAdeles (y : R) :
    (algebraMap R (integralAdeles R K) y : FiniteAdeleRing R K) =
      algebraMap K (FiniteAdeleRing R K) (algebraMap R K y) := by
  rw [Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix over the integral finite adeles `Ô` is invertible if, at every finite place
`v`, its reduction to the residue field of the local integers `O_v` is invertible. -/
theorem isUnit_of_forall_isUnit_mapMatrix_residue {M : Matrix ι ι (integralAdeles R K)}
    (hM : ∀ v : HeightOneSpectrum R, IsUnit
      (((IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)).mapMatrix M)) :
    IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← isUnit_map_iff (integralAdelesEquivPi K), Pi.isUnit_iff]
  intro v
  rw [integralAdelesEquivPi_apply, ← IsLocalRing.residue_ne_zero_iff_isUnit, ← RingHom.comp_apply,
    RingHom.map_det]
  exact ((isUnit_iff_isUnit_det _).1 (hM v)).ne_zero

/-- For square matrices `a`, `x`, `y` over the integral finite adeles `Ô`, there is a matrix `c`
over `Ô` such that `a + (1 - a * x) * c * (1 - y * a)` is invertible. -/
theorem exists_isUnit_add_mul_mul (a x y : Matrix ι ι (integralAdeles R K)) :
    ∃ c : Matrix ι ι (integralAdeles R K), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  classical
  -- Write `a = P * D * Q` with `D` diagonal and `P`, `Q` invertible, and take `c = P * e * Q`,
  -- where the diagonal idempotent `e` is `1` at the places where the entry of `D` vanishes
  -- modulo the place, and `0` at the others.
  obtain ⟨p, q, d, ha⟩ :=
    (isValuationPair_integralAdeles (R := R) (K := K)).top_subring.exists_eq_mul_diagonal_mul a
  set P : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype p).val
  set Q : Matrix ι ι (integralAdeles R K) := (GeneralLinearGroup.map (⊤ : Subring _).subtype q).val
  set D : Matrix ι ι (integralAdeles R K) := diagonal d
  let e : Matrix ι ι (integralAdeles R K) := diagonal fun i ↦ (integralAdelesEquivPi K).symm
    fun v ↦ if IsLocalRing.residue _ (integralProj K v (d i)) = 0 then 1 else 0
  refine ⟨P * e * Q, isUnit_of_forall_isUnit_mapMatrix_residue fun v ↦ ?_⟩
  set f := (IsLocalRing.residue (v.adicCompletionIntegers K)).comp (integralProj K v)
  -- modulo `v`, in each diagonal position exactly one of `D` and `e` is nonzero
  have hD : f.mapMatrix D = diagonal fun i ↦ f (d i) := by
    simp [D, RingHom.mapMatrix_apply, diagonal_map (map_zero f)]
  have he : f.mapMatrix e = diagonal fun i ↦ if f (d i) = 0 then 1 else 0 := by
    simp [e, f, RingHom.mapMatrix_apply, apply_ite]
  have hDe : f.mapMatrix D * f.mapMatrix e = 0 := by
    rw [hD, he, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    ext i
    split_ifs with h <;> simp [h]
  have heD : f.mapMatrix e * f.mapMatrix D = 0 := by
    rw [hD, he, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1
    ext i
    split_ifs with h <;> simp [h]
  have hee : f.mapMatrix e * f.mapMatrix e = f.mapMatrix e := by
    rw [he, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> simp
  have hDe_unit : IsUnit (f.mapMatrix D + f.mapMatrix e) := by
    rw [hD, he, diagonal_add, isUnit_diagonal, Pi.isUnit_iff]
    intro i
    refine isUnit_iff_ne_zero.2 ?_
    split_ifs with h <;> simp [h]
  rw [ha]
  simp only [map_add, map_mul, map_sub, map_one]
  exact TauCeti.isUnit_add_one_sub_mul_mul_mul_one_sub_mul ((Units.isUnit _).map _)
    ((Units.isUnit _).map _) hDe heD hee hDe_unit _ _

end IsDedekindDomain.FiniteAdeleRing

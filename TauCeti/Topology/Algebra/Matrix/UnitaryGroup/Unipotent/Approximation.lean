/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Cayley
import TauCeti.LinearAlgebra.Matrix.Triangular.Cayley
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.UniformSpace.Matrix

/-!
# Approximation in graded unitary unipotent groups

The Cayley transform parametrizes the entire unipotent group of the grades. Its denominator
is block unitriangular and has determinant one, so the parametrization is polynomial, even
over a topological ring whose units are not open. This gives density of the rational group over
the finite adeles, where approximation inside an open level is needed for Bessel periods.

The density statement corresponds to `New.besselU_dense` in
`New/Spanning/Unfolding/BesselLevelStructure.lean` of [lsernau/grh-lean at `72fead1`][short-proof].
The proof here uses Cayley coordinates instead of generation by Eichler transformations.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean
-/

public noncomputable section

open Matrix Set Topology

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {s : ℕ}
  {R S : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S]

/-- Keep the entries that can occur in the Gram product of a strictly degree-raising matrix. -/
private def gradedCayleyMask {T : Type*} [Zero T] (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) T) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) T :=
  Matrix.of fun i j ↦ if gradedGrade X s i + gradedGrade X s j < 0 then Z i j else 0

/-- From unconstrained coordinates, first select the relevant entries and antisymmetrize in
the ordinary conjugate transpose; then read the result in coordinates of the graded form. -/
private def gradedCayleyInput (N' : R) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) R :=
  gradedGram X s N' * (gradedCayleyMask Z - star (gradedCayleyMask Z))

private theorem raisesDegree_gradedCayleyInput (N' : R)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    RaisesDegree (gradedGrade X s) 1 (gradedCayleyInput N' Z) := by
  unfold gradedCayleyInput
  apply raisesDegree_gradedGram_mul_of_apply_eq_zero
  intro i j hij
  simp only [Matrix.sub_apply, star_eq_conjTranspose, conjTranspose_apply, gradedCayleyMask,
    Matrix.of_apply, ite_eq_right (by omega : ¬ gradedGrade X s i + gradedGrade X s j < 0),
    ite_eq_right (by omega : ¬ gradedGrade X s j + gradedGrade X s i < 0), star_zero, sub_zero]

private theorem star_gradedCayleyInput_mul_add_mul_eq_zero {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    star (gradedCayleyInput N' Z) * gradedGram X s N +
      gradedGram X s N * gradedCayleyInput N' Z = 0 := by
  rw [star_mul_add_mul_eq_zero_iff (isHermitian_gradedGram hNstar), gradedCayleyInput,
    ← Matrix.mul_assoc, gradedGram_mul_gradedGram hN, Matrix.one_mul]
  simp [star_sub, neg_sub]

private theorem gradedCayleyInput_surj {N N' : R} (hN : N' * N = 1) (h2 : IsUnit (2 : R))
    (hNstar : star N = N)
    {A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R} (hA : RaisesDegree (gradedGrade X s) 1 A)
    (hskew : star A * gradedGram X s N + gradedGram X s N * A = 0) :
    ∃ Z, gradedCayleyInput N' Z = A := by
  let c : R := Ring.inverse 2
  have hc : c + c = 1 := by rw [← two_mul, Ring.mul_inverse_cancel _ h2]
  have hcstar : star c = c := by rw [← Ring.inverse_star, star_ofNat]
  let B := gradedGram X s N * A
  have hB := (star_mul_add_mul_eq_zero_iff (isHermitian_gradedGram hNstar)).1 hskew
  refine ⟨c • B, ?_⟩
  have hmask : gradedCayleyMask (c • B) = c • B := by
    ext i j
    by_cases hij : gradedGrade X s i + gradedGrade X s j < 0
    · simp [gradedCayleyMask, hij]
    · have hBij := (raisesDegree_iff_gradedGram_mul_apply_eq_zero hN A).1 hA i j (by omega)
      simp [gradedCayleyMask, hij, B, hBij]
  have hcB : c • B - star (c • B) = B := by
    rw [star_smul, hcstar, hB, smul_neg, sub_neg_eq_add, ← add_smul, hc, one_smul]
  rw [gradedCayleyInput, hmask, hcB, ← Matrix.mul_assoc, gradedGram_mul_gradedGram hN,
    Matrix.one_mul]

private theorem gradedCayleyInput_map {N' : R} (f : R →+* S)
    (hf : ∀ a, f (star a) = star (f a)) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    (gradedCayleyInput N' Z).map f = gradedCayleyInput (f N') (Z.map f) := by
  have hmask : (gradedCayleyMask Z).map f = gradedCayleyMask (Z.map f) := by
    ext i j
    by_cases hij : gradedGrade X s i + gradedGrade X s j < 0 <;> simp [gradedCayleyMask, hij]
  simp only [gradedCayleyInput, Matrix.map_mul, gradedGram_map, Matrix.map_sub f f.map_sub,
    star_eq_conjTranspose, conjTranspose_map f hf, hmask]

private theorem cayleyCoord_gradedCayleyInput_mem {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    star (cayleyCoord 1 (gradedCayleyInput N' Z)) * gradedGram X s N *
      cayleyCoord 1 (gradedCayleyInput N' Z) = gradedGram X s N :=
  star_cayleyCoord_one_mul_mul_cayleyCoord_one
    (star_gradedCayleyInput_mul_add_mul_eq_zero hN hNstar Z)
    ((raisesDegree_gradedCayleyInput N' Z).isNilpotent zero_lt_one).isUnit_one_add

/-- The Cayley image of any input matrix lies in the graded unipotent group. -/
private def gradedCayleyParam {N N' : R} (hN : N * N' = 1) (hNstar : star N = N)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) : gradedUnipotent X s N :=
  ⟨unitaryGroupOf.ofMatrix (isUnit_gradedGram (IsUnit.of_mul_eq_one _ hN)) _
      (cayleyCoord_gradedCayleyInput_mem hN hNstar Z),
    mem_gradedUnipotent_iff_raisesDegree.2 <| by
      rw [unitaryGroupOf.val_ofMatrix]
      exact (raisesDegree_gradedCayleyInput N' Z).cayleyCoord_one_sub_one zero_le_one⟩

private theorem gradedCayleyParam_val {N N' : R} (hN : N * N' = 1) (hNstar : star N = N)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    ((gradedCayleyParam hN hNstar Z).val.val : Matrix _ _ R) =
      cayleyCoord 1 (gradedCayleyInput N' Z) :=
  unitaryGroupOf.val_ofMatrix _ _ _

private theorem gradedCayleyParam_surjective {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (h2 : IsUnit (2 : R)) :
    Function.Surjective (gradedCayleyParam (X := X) (s := s) hN hNstar) := by
  intro g
  let B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R := g.val.val.val
  have hB := mem_gradedUnipotent_iff_raisesDegree.1 g.property
  have h2mat : IsUnit (2 : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) := by
    simpa only [map_ofNat] using h2.map (Matrix.scalar (X ⊕ Fin s))
  have hu : IsUnit (1 + B) := hB.isUnit_one_add_of_sub_one zero_lt_one h2mat
  have hskew := star_cayleyCoord_one_mul_add_mul_cayleyCoord_one
    (mem_unitaryGroupOf_iff.1 g.val.property)
  obtain ⟨Z, hZ⟩ := gradedCayleyInput_surj (mul_comm N' N ▸ hN) h2 hNstar
    (hB.cayleyCoord_one zero_le_one) hskew
  refine ⟨Z, Subtype.ext (unitaryGroupOf.ext ?_)⟩
  rw [gradedCayleyParam_val, hZ, cayleyCoord_one_cayleyCoord_one h2mat hu]

private theorem gradedCayleyParam_val_eq_adjugate {N N' : R}
    (hN : N * N' = 1) (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    ((gradedCayleyParam hN hNstar Z).val.val : Matrix _ _ R) =
      (1 - gradedCayleyInput N' Z) * (1 + gradedCayleyInput N' Z).adjugate := by
  have hdet : (1 + gradedCayleyInput N' Z).det = 1 := by
    simpa using (raisesDegree_gradedCayleyInput N' Z).det_smul_one_add zero_lt_one (1 : R)
  rw [gradedCayleyParam_val, cayleyCoord_def, ← nonsing_inv_eq_ringInverse,
    inv_eq_right_inv (by rw [mul_adjugate, hdet, one_smul])]

variable [TopologicalSpace S] [IsTopologicalRing S] [ContinuousStar S]

private theorem continuous_gradedCayleyParam {N N' : S} (hN : N * N' = 1) (hNstar : star N = N) :
    Continuous (gradedCayleyParam (X := X) (s := s) hN hNstar) := by
  apply ((unitaryGroupOf.isInducing_val (isUnit_gradedGram (IsUnit.of_mul_eq_one _ hN))).comp
    IsInducing.subtypeVal).continuous_iff.2
  have hm : Continuous (gradedCayleyMask : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S → _) := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : gradedGrade X s i + gradedGrade X s j < 0
    · simpa only [gradedCayleyMask, Matrix.of_apply, ite_eq_left hij, Function.comp_def] using
        (continuous_apply j).comp (continuous_apply i)
    · simp only [gradedCayleyMask, Matrix.of_apply, ite_eq_right hij, continuous_const]
  have hI : Continuous (gradedCayleyInput (X := X) (s := s) N') :=
    continuous_const.matrix_mul (hm.sub hm.star)
  simpa only [Function.comp_def, gradedCayleyParam_val_eq_adjugate, Pi.sub_apply, Pi.add_apply]
    using (continuous_const.sub hI).matrix_mul ((continuous_const.add hI).matrix_adjugate)

/-- A dense involution-preserving map is dense on the unipotent groups of a nondegenerate
graded Hermitian form (`N` a self-adjoint unit) if `2` is invertible in the target. The target
need not have open units, and `2` need not be invertible in the source. -/
theorem denseRange_gradedUnipotent_map {N : R}
    (f : R →+* S) (hf : DenseRange f) (hfstar : ∀ a, f (star a) = star (f a))
    (h2 : IsUnit (2 : S)) (hN : IsUnit N) (hNstar : star N = N) :
    DenseRange (gradedUnipotent.map (X := X) (s := s) (N := N) f hfstar) := by
  let N' : R := ↑hN.unit⁻¹
  have hsrc : N * N' = 1 := hN.unit_spec ▸ hN.unit.mul_inv
  have htgt : f N * f N' = 1 := by rw [← map_mul, hsrc, map_one]
  have htstar : star (f N) = f N := by rw [← hfstar, hNstar]
  have hsurj := gradedCayleyParam_surjective (X := X) (s := s) htgt htstar h2
  have hcont := continuous_gradedCayleyParam (X := X) (s := s) htgt htstar
  have hdense : DenseRange (fun Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R ↦ Z.map f) :=
    hf.matrix_map
  have h := hsurj.denseRange.comp hdense hcont
  refine h.mono ?_
  rintro _ ⟨Z, rfl⟩
  refine ⟨gradedCayleyParam hsrc hNstar Z, Subtype.ext (unitaryGroupOf.ext ?_)⟩
  have hadj (A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
      A.adjugate.map f = (A.map f).adjugate := f.map_adjugate A
  simp only [Function.comp_apply, gradedUnipotent.val_map_apply, gradedCayleyParam_val_eq_adjugate,
    Matrix.map_mul, hadj, Matrix.map_sub f f.map_sub, Matrix.map_add f f.map_add,
    Matrix.map_one f f.map_zero f.map_one, gradedCayleyInput_map f hfstar]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Cayley
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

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
private def gradedCayleyMask (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) R :=
  Matrix.of fun i j ↦ if gradedGrade X s i + gradedGrade X s j < 0 then Z i j else 0

/-- From unconstrained coordinates, first select the relevant entries and antisymmetrize in
the ordinary conjugate transpose; then read the result in coordinates of the graded form. -/
private def gradedCayleyInput (N' : R) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    Matrix (X ⊕ Fin s) (X ⊕ Fin s) R :=
  gradedGram X s N' * (gradedCayleyMask Z - star (gradedCayleyMask Z))

private theorem gradedCayleyInput_spec {N N' : R} (hN : N * N' = 1) (hNstar : star N = N)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    RaisesDegree (gradedGrade X s) 1 (gradedCayleyInput N' Z) ∧
      star (gradedCayleyInput N' Z) * gradedGram X s N +
        gradedGram X s N * gradedCayleyInput N' Z = 0 := by
  have h : gradedGram X s N * gradedCayleyInput N' Z =
      gradedCayleyMask Z - star (gradedCayleyMask Z) := by
    rw [gradedCayleyInput, ← Matrix.mul_assoc, gradedGram_mul_gradedGram hN, Matrix.one_mul]
  constructor
  · rw [raisesDegree_iff_gradedGram_mul_apply_eq_zero (mul_comm N' N ▸ hN), h]
    intro i j hij
    simp only [Matrix.sub_apply, star_eq_conjTranspose, conjTranspose_apply, gradedCayleyMask,
      Matrix.of_apply, ite_eq_right (by omega : ¬ gradedGrade X s i + gradedGrade X s j < 0),
      ite_eq_right (by omega : ¬ gradedGrade X s j + gradedGrade X s i < 0), star_zero, sub_zero]
  · rw [star_mul_add_mul_eq_zero_iff (isHermitian_gradedGram hNstar), h]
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

omit [StarRing R] in
private theorem isUnit_gradedGram_of_mul_eq_one {N N' : R} (hN : N * N' = 1) :
    IsUnit (gradedGram X s N) :=
  (isUnit_iff_isUnit_det _).2 (isUnit_det_gradedGram (IsUnit.of_mul_eq_one _ hN))

private theorem det_one_add_gradedCayleyInput {N N' : R} (hN : N * N' = 1) (hNstar : star N = N)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    (1 + gradedCayleyInput N' Z).det = 1 := by
  simpa using (gradedCayleyInput_spec hN hNstar Z).1.det_smul_one_add (by decide) (1 : R)

private theorem isUnit_one_add_gradedCayleyInput {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    IsUnit (1 + gradedCayleyInput N' Z) :=
  (isUnit_iff_isUnit_det _).2 (det_one_add_gradedCayleyInput hN hNstar Z ▸ isUnit_one)

private theorem cayleyCoord_gradedCayleyInput_mem {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    star (cayleyCoord 1 (gradedCayleyInput N' Z)) * gradedGram X s N *
      cayleyCoord 1 (gradedCayleyInput N' Z) = gradedGram X s N :=
  star_cayleyCoord_one_mul_mul_cayleyCoord_one (gradedCayleyInput_spec hN hNstar Z).2
    (isUnit_one_add_gradedCayleyInput hN hNstar Z)

/-- Subtracting the identity from the Cayley image leaves a strictly raising numerator over the
same denominator, so the Cayley image is unipotent. -/
private theorem raisesDegree_cayleyCoord_gradedCayleyInput_sub_one {N N' : R} (hN : N * N' = 1)
    (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    RaisesDegree (gradedGrade X s) 1 (cayleyCoord 1 (gradedCayleyInput N' Z) - 1) := by
  set A := gradedCayleyInput N' Z
  have hA := (gradedCayleyInput_spec hN hNstar Z).1
  have hsub : cayleyCoord 1 A - 1 = (-A - A) * (1 + A)⁻¹ := by
    calc
      _ = (1 - A) * (1 + A)⁻¹ - (1 + A) * (1 + A)⁻¹ := by
        rw [mul_nonsing_inv _ (det_one_add_gradedCayleyInput hN hNstar Z ▸ isUnit_one),
          cayleyCoord_def, nonsing_inv_eq_ringInverse]
      _ = _ := by rw [← Matrix.sub_mul]; congr 1; abel
  rw [hsub]
  simpa only [add_zero] using (hA.neg.sub hA).mul
    (((raisesDegree_one (gradedGrade X s) le_rfl).add (hA.mono (by decide))).inv)

/-- The Cayley image of any input matrix lies in the graded unipotent group. -/
private def gradedCayleyParam {N N' : R} (hN : N * N' = 1) (hNstar : star N = N)
    (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) : gradedUnipotent X s N :=
  ⟨unitaryGroupOf.ofMatrix (isUnit_gradedGram_of_mul_eq_one hN) _
      (cayleyCoord_gradedCayleyInput_mem hN hNstar Z),
    mem_gradedUnipotent_iff_raisesDegree.2 <| by
      rw [unitaryGroupOf.val_ofMatrix]
      exact raisesDegree_cayleyCoord_gradedCayleyInput_sub_one hN hNstar Z⟩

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
  have hdet : (1 + B).det = (2 : R) ^ Fintype.card (X ⊕ Fin s) := by
    simpa [two_smul, add_assoc, add_sub_cancel_right] using
      hB.det_smul_one_add (by decide) (2 : R)
  have hu : IsUnit (1 + B) := (isUnit_iff_isUnit_det _).2 (hdet ▸ h2.pow _)
  have hskew := star_cayleyCoord_one_mul_add_mul_cayleyCoord_one
    (mem_unitaryGroupOf_iff.1 g.val.property)
  have hA : RaisesDegree (gradedGrade X s) 1 (cayleyCoord 1 B) := by
    rw [cayleyCoord_def, ← nonsing_inv_eq_ringInverse, ← neg_sub]
    exact (hB.neg.mul (((raisesDegree_one (gradedGrade X s) le_rfl).add
      (RaisesDegree.of_sub_one (hB.mono (by decide)))).inv)).mono (by decide)
  obtain ⟨Z, hZ⟩ := gradedCayleyInput_surj (mul_comm N' N ▸ hN) h2 hNstar hA hskew
  refine ⟨Z, Subtype.ext (unitaryGroupOf.ext ?_)⟩
  rw [gradedCayleyParam_val, hZ, cayleyCoord_one_cayleyCoord_one _ hu]
  simpa only [map_ofNat] using h2.map (algebraMap R (Matrix (X ⊕ Fin s) (X ⊕ Fin s) R))

private theorem gradedCayleyParam_val_eq_adjugate {N N' : R}
    (hN : N * N' = 1) (hNstar : star N = N) (Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) R) :
    ((gradedCayleyParam hN hNstar Z).val.val : Matrix _ _ R) =
      (1 - gradedCayleyInput N' Z) * (1 + gradedCayleyInput N' Z).adjugate := by
  rw [gradedCayleyParam_val, cayleyCoord_def, ← nonsing_inv_eq_ringInverse,
    inv_eq_right_inv (by rw [mul_adjugate, det_one_add_gradedCayleyInput hN hNstar, one_smul])]

variable [TopologicalSpace S] [IsTopologicalRing S] [ContinuousStar S]

private theorem continuous_gradedCayleyParam {N N' : S} (hN : N * N' = 1) (hNstar : star N = N) :
    Continuous (gradedCayleyParam (X := X) (s := s) hN hNstar) := by
  apply ((unitaryGroupOf.isInducing_val (isUnit_gradedGram_of_mul_eq_one hN)).comp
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
    DenseRange.piMap fun _ ↦ DenseRange.piMap fun _ ↦ hf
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

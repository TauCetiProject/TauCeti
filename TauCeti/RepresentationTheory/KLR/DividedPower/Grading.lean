/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.DividedPower.Basic
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.Algebra.Category.GradedModuleCat.Ideal

/-!
# Graded divided-power projectives of quiver Hecke algebras

The divided-power idempotent at a constant colour sequence has degree zero: its staircase
of dots cancels the degree of the longest crossing. Its left ideal therefore inherits the
algebra grading. Shifting this ideal up by `d_c * choose n 2` gives the normalized
projective `P(c^(n))`. This normalization uses the symmetrizer of the chosen colour, so it
also applies to nonsimply laced data.

The degree-zero statement holds for all parameters as membership in the coloured-word
span. The graded module constructions require homogeneous parameters. No nonzero-ring or
positive-strand hypothesis is imposed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for divided-power projectives and their shifts.
* R. Rouquier, *2-Kac–Moody algebras*, §4.1.1.
* The module and shift API follows `TauCeti.NilHeckeAlgebra.dividedPowerModule` in
  `TauCeti.Algebra.NilHecke.Polynomial.DividedPower`.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open _root_.MvPolynomial CategoryTheory

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (n : ℕ) (c : I)

/-- The divided-power idempotent has degree zero: the staircase has degree
`2d_c * choose n 2` and the longest crossing has the opposite degree. -/
theorem dividedPowerIdempotent_mem_gradedPiece :
    dividedPowerIdempotent P n c ∈ gradedPiece P n 0 := by
  obtain ⟨ω, hω, hw⟩ := (permCoxeterSystem n).exists_isReduced Fin.revPerm
  have hp := orderedProdEval_mem_of_isWeightedHomogeneous (𝒜 := gradedPiece P n)
    (AddMonoidHom.id ℤ) (x := fun r => y r * e (P := P) (fun _ => c))
    (fun r => by simpa using y_mul_e_mem_gradedPiece P r (fun _ => c))
    (isWeightedHomogeneous_staircase k (2 * (A.symmetrizer c : ℤ)) n)
  have hψ := psi_prod_mul_e_mem_gradedPiece P ω (fun _ => c)
  rw [A.wordDegree_eq_permutationDegree ω hω, ← hw, A.permutationDegree_const,
    permCoxeterSystem_length_revPerm] at hψ
  have hp' : orderedProdEval y
        (∏ r : Fin n, X r ^ (n - (r.val + 1)) : MvPolynomial (Fin n) k) *
        e (P := P) (fun _ => c) ∈
      gradedPiece P n (n.choose 2 • (2 * (A.symmetrizer c : ℤ))) := by
    rw [orderedProdEval_mul_eq_of_mul_eq
      (x' := fun r => y r * e (P := P) (fun _ => c))
      (fun r => by rw [mul_assoc, (isIdempotentElem_e P n (fun _ => c)).eq])
      (fun r => (commute_y_e r (fun _ => c)).mul_left (Commute.refl _))]
    simpa using SetLike.mul_mem_graded hp (e_mem_gradedPiece P (fun _ => c))
  have he : e (P := P) (fun _ : Fin n => c) *
      ((ω.map psi).prod * e (fun _ => c)) = (ω.map psi).prod * e (fun _ => c) := by
    rw [← mul_assoc, e_mul_psi_prod, mul_assoc]
    simp [Function.comp_def]
  have h := SetLike.mul_mem_graded hp' hψ
  rw [mul_assoc (orderedProdEval y _) (e _) _, he, ← mul_assoc] at h
  have hd : (n.choose 2 : ℕ) • (2 * (A.symmetrizer c : ℤ)) +
      -2 * (A.symmetrizer c : ℤ) * n.choose 2 = 0 := by simp; ring
  rw [hd] at h
  rw [dividedPowerIdempotent_eq P n c ω hω hw.symm]
  simpa only [smul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one] using
    (gradedPiece P n 0).smul_mem ((-1 : k) ^ n.choose 2) h

variable [Fact P.IsHomogeneous]

/-- The left ideal `Rₙ e(c^(n))`, with the inherited grading. -/
abbrev dividedPowerIdealModule : GradedModuleCat (gradedPiece P n) :=
  GradedModuleCat.ofIdeal (gradedPiece P n) (Ideal.span {dividedPowerIdempotent P n c})
    (Ideal.isHomogeneous_span_singleton _ ⟨0, dividedPowerIdempotent_mem_gradedPiece P n c⟩)

/-- Degree in the divided-power ideal is degree in the quiver Hecke algebra. -/
theorem mem_dividedPowerIdealModule_piece_iff
    {z : dividedPowerIdealModule P n c} {p : ℤ} :
    z ∈ (dividedPowerIdealModule P n c).grading.piece p ↔
      (z : QuiverHeckeAlgebra P n) ∈ gradedPiece P n p :=
  GradedModuleCat.mem_ofIdeal_piece_iff _

/-- The divided-power ideal is a projective object in the graded module category. -/
instance : Projective (dividedPowerIdealModule P n c) :=
  GradedModuleCat.projective_ofIdeal_span_singleton
    (isIdempotentElem_dividedPowerIdempotent P n c) _

/-- The normalized divided-power projective `P(c^(n))`, shifted up by `d_c * choose n 2`. -/
abbrev dividedPowerModule : GradedModuleCat (gradedPiece P n) :=
  (dividedPowerIdealModule P n c).shiftObj ((A.symmetrizer c : ℤ) * n.choose 2)

/-- The normalized degree differs from the algebra degree by `d_c * choose n 2`. -/
@[simp]
theorem mem_dividedPowerModule_piece_iff {z : dividedPowerModule P n c} {p : ℤ} :
    z ∈ (dividedPowerModule P n c).grading.piece p ↔
      (z : QuiverHeckeAlgebra P n) ∈
        gradedPiece P n (p - (A.symmetrizer c : ℤ) * n.choose 2) := by
  rw [GradedModuleCat.mem_shiftObj_piece_iff, mem_dividedPowerIdealModule_piece_iff]

/-- Normalization preserves projectivity of the divided-power module. -/
instance : Projective (dividedPowerModule P n c) :=
  GradedModuleCat.projective_shiftObj (dividedPowerIdealModule P n c) _

end TauCeti.KLR.QuiverHeckeAlgebra

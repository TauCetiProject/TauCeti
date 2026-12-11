/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.LinearAlgebra.Graded.Nilpotent

/-!
# Nilpotence of cyclotomic dots

For homogeneous parameters, a cyclotomic quiver Hecke algebra has only finitely many
nonzero homogeneous pieces. Every dot is a sum of coloured dots of strictly positive
degree, even when the symmetrizer is not constant. Consequently every dot is nilpotent,
and one exponent annihilates the dots on all strands of a fixed algebra.

More generally, every element in the sum of the strictly positive homogeneous pieces is
nilpotent. This includes polynomial expressions in the dots with zero constant term.
These nilpotence statements allow finite geometric inverses in cyclotomic module
constructions. The coefficient ring is arbitrary; no field or domain assumption is used.
Homogeneity is essential: integrality alone does not imply nilpotence.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.3 and Corollary 4.4, for finiteness of
  cyclotomic quotients. The nilpotence here follows from that finiteness and the grading.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- A homogeneous cyclotomic algebra has only finitely many nonzero graded pieces. -/
theorem finite_support_gradedPiece (hP : P.IsHomogeneous) :
    {d | gradedPiece P n Λ d ≠ ⊥}.Finite := by
  let : Fact P.IsHomogeneous := ⟨hP⟩
  simpa only [InternalGrading.ofDecomposition_piece] using
    (InternalGrading.ofDecomposition (gradedPiece P n Λ)).finite_piece_ne_bot

/-- Every element of strictly positive degree, or a sum of such elements, is nilpotent
in a homogeneous cyclotomic algebra. -/
theorem isNilpotent_of_mem_iSup_pos (hP : P.IsHomogeneous)
    {a : CyclotomicQuiverHeckeAlgebra P n Λ}
    (ha : a ∈ ⨆ (d : ℤ) (_ : 0 < d), gradedPiece P n Λ d) : IsNilpotent a :=
  Submodule.isNilpotent_of_mem_iSup_pos
    (fun _ _ => Submodule.mul_le.mpr fun _ hx _ hy => SetLike.mul_mem_graded hx hy)
    (finite_support_gradedPiece hP) ha

/-- Every dot belongs to the sum of the strictly positive pieces. A bare dot need not
be homogeneous, since its degree can depend on the colour of its strand. -/
theorem mkAlgHom_y_mem_iSup_pos (r : Fin n) :
    mkAlgHom (Λ := Λ) (y (P := P) r) ∈
      ⨆ (d : ℤ) (_ : 0 < d), gradedPiece P n Λ d := by
  rw [← mul_one (y (P := P) r), ← sum_e, Finset.mul_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hd : (0 : ℤ) < 2 * A.symmetrizer (i r) := by
    have := A.symmetrizer_pos (i r)
    positivity
  exact Submodule.mem_iSup_of_mem (2 * A.symmetrizer (i r))
    (Submodule.mem_iSup_of_mem hd (by
      simpa only [map_mul] using mkAlgHom_y_mul_mkAlgHom_e_mem_gradedPiece
        (P := P) (Λ := Λ) r i))

/-- For homogeneous parameters, the dot on every strand of a cyclotomic quotient is
nilpotent over any commutative coefficient ring. -/
theorem isNilpotent_mkAlgHom_y_of_isHomogeneous (hP : P.IsHomogeneous) (r : Fin n) :
    IsNilpotent (mkAlgHom (Λ := Λ) (y (P := P) r)) :=
  isNilpotent_of_mem_iSup_pos hP (mkAlgHom_y_mem_iSup_pos r)

/-- One positive exponent annihilates every dot in a homogeneous cyclotomic algebra.
The exponent may depend on the number of strands, the parameters and the weight. -/
theorem exists_forall_mkAlgHom_y_pow_eq_zero (hP : P.IsHomogeneous) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : Fin n,
      mkAlgHom (Λ := Λ) (y (P := P) r) ^ N = 0 := by
  classical
  choose N hN using fun r : Fin n => isNilpotent_mkAlgHom_y_of_isHomogeneous
    (Λ := Λ) hP r
  refine ⟨Finset.univ.sup N + 1, by omega, fun r => ?_⟩
  exact pow_eq_zero_of_le (by
    have := Finset.le_sup (f := N) (Finset.mem_univ r)
    omega) (hN r)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

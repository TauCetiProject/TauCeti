/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Grading
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.LinearAlgebra.Graded.Nilpotent

/-!
# Nilpotence of cyclotomic dots

For a finite colour type and homogeneous parameters over a commutative ring, the dots in the
cyclotomic quotient are nilpotent, with a common positive exponent for all strand positions.
Although the degree of a dot depends on the colour of its strand, it is positive on every
sequence idempotent. Finite generation of the quotient bounds its nonzero degrees from above.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov–Lauda
  algebras*, Invent. Math. **178** (2009), Lemma 2.1 and §2.1.
-/

public section

namespace TauCeti.KLR

open QuiverHeckeAlgebra

namespace CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

/-- Every dot in a cyclotomic quotient with homogeneous parameters is nilpotent. -/
theorem isNilpotent_mkAlgHom_y_of_isHomogeneous (hP : P.IsHomogeneous) (r : Fin n) :
    IsNilpotent (mkAlgHom (Λ := Λ) (y (P := P) r)) := by
  let : Fact P.IsHomogeneous := ⟨hP⟩
  have hfinite : {d | gradedPiece P n Λ d ≠ ⊥}.Finite := by
    simpa only [InternalGrading.ofDecomposition_piece] using
      (InternalGrading.ofDecomposition (gradedPiece P n Λ)).finite_piece_ne_bot
  apply Submodule.isNilpotent_of_mem_iSup_pos (E := gradedPiece P n Λ)
    (fun _ _ => Submodule.mul_le.mpr fun _ ha _ hb => SetLike.mul_mem_graded ha hb) hfinite
  -- Expand the dot into its positive-degree coloured components.
  rw [← mul_one (mkAlgHom (Λ := Λ) (y (P := P) r)), ← map_one (mkAlgHom (Λ := Λ)),
    ← sum_e, map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  refine Submodule.mem_iSup_of_mem (2 * A.symmetrizer (i r)) ?_
  refine Submodule.mem_iSup_of_mem (by have := A.symmetrizer_pos (i r); omega) ?_
  exact mkAlgHom_y_mul_mkAlgHom_e_mem_gradedPiece r i

/-- For homogeneous parameters a single positive exponent kills every dot in the
cyclotomic quotient. -/
theorem exists_pos_pow_mkAlgHom_y_eq_zero (hP : P.IsHomogeneous) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : Fin n, (mkAlgHom (Λ := Λ) (y (P := P) r)) ^ N = 0 := by
  let c := fun r : Fin n => nilpotencyClass (mkAlgHom (Λ := Λ) (y (P := P) r))
  refine ⟨Finset.univ.sup c + 1, Nat.succ_pos _, fun r => ?_⟩
  exact pow_eq_zero_of_le
    ((Finset.le_sup (f := c) (Finset.mem_univ r)).trans (Nat.le_succ _))
    (pow_nilpotencyClass (isNilpotent_mkAlgHom_y_of_isHomogeneous hP r))

end CyclotomicQuiverHeckeAlgebra

end TauCeti.KLR

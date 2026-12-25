/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic.Mackey
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.RepresentationTheory.KLR.Grading
public import TauCeti.RepresentationTheory.KLR.Sequence

/-!
# The degree of the Mackey crossing

The minimal shuffle exchanging the middle two blocks crosses each strand of the second block
with each strand of the third. On a source idempotent, any reduced crossing word for this
permutation has degree minus the symmetrized Cartan pairing of those two contents. This is the
grading shift of the corresponding Mackey subquotient.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.6, Proposition 2.18.
-/

public section

open Finset

namespace TauCeti.SymmetrizableDatum

variable {I : Type*} (A : SymmetrizableDatum I)

/-- In the middle-block exchange the only contributions to the degree come from pairs with
one position in the second block and the other in the third. -/
theorem permutationDegree_finSumFinSumFinComm (a b c d : ℕ)
    (i : Fin ((a + b) + (c + d)) → I) :
    A.permutationDegree
      ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d))) i =
      ∑ r : Fin b, ∑ s : Fin c,
        A.crossingDegree (i (Fin.castAdd (c + d) (Fin.natAdd a r)))
          (i (Fin.natAdd (a + b) (Fin.castAdd d s))) := by
  rw [A.permutationDegree_of_isMinimalCosetRep_blockParabolicSet
    (isMinimalCosetRep_blockParabolicSet_finSumFinSumFinComm a b c d)]
  rw [Fin.sum_univ_add]
  have first (r : Fin a) (s : Fin (c + d)) :
      ¬ ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d)))
          (Fin.natAdd (a + b) s) <
        ((finSumFinSumFinComm a b c d).trans (finCongr (add_add_add_comm a c b d)))
          (Fin.castAdd (c + d) (Fin.castAdd b r)) := by
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) s <;>
      simp only [Equiv.trans_apply, finSumFinSumFinComm_castAdd_castAdd,
        finSumFinSumFinComm_natAdd_castAdd, finSumFinSumFinComm_natAdd_natAdd,
        Fin.lt_def, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] <;> omega
  simp only [first, ite_false, sum_const_zero, zero_add]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_add]
  have third (s : Fin c) : a + (s : ℕ) < a + c + (r : ℕ) := by omega
  have fourth (s : Fin d) : ¬ a + c + (b + (s : ℕ)) < a + c + (r : ℕ) := by omega
  simp only [Equiv.trans_apply, finSumFinSumFinComm_castAdd_natAdd,
    finSumFinSumFinComm_natAdd_castAdd, finSumFinSumFinComm_natAdd_natAdd,
    Fin.lt_def, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
    third, fourth, ite_true, ite_false, sum_const_zero, add_zero]

/-- Crossing every pair of strands between two sequences contributes minus the Cartan
pairing of their contents. -/
theorem sum_crossingDegree_eq_neg_finsuppBilinForm {β γ : I →₀ ℕ}
    (j : KLR.Seq β) (l : KLR.Seq γ) :
    ∑ r, ∑ s, A.crossingDegree (j r) (l s) =
      -A.symmetrizedMatrix.finsuppBilinForm
        (β.mapRange (↑) Nat.cast_zero) (γ.mapRange (↑) Nat.cast_zero) := by
  rw [Finset.sum_comm]
  calc
    (∑ s, ∑ r, A.crossingDegree (j r) (l s)) =
        ∑ s, -(A.symmetrizer (l s) : ℤ) * Finsupp.weight (A.cartan (l s)) β := by
      refine sum_congr rfl fun s _ ↦ ?_
      calc
        (∑ r, A.crossingDegree (j r) (l s)) =
            Finsupp.weight (fun c => A.crossingDegree c (l s)) β := by
          simpa only [Finsupp.weight_apply] using j.sum_comp (fun c => A.crossingDegree c (l s))
        _ = _ := by
          rw [A.weight_crossingDegree]
          simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, mul_comm (A.cartan (l s) _)]
    _ = -(Finsupp.weight
        (fun c => (A.symmetrizer c : ℤ) * Finsupp.weight (A.cartan c) β) γ) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (by
        simpa only [Finsupp.weight_apply] using
          l.sum_comp (fun c => (A.symmetrizer c : ℤ) * Finsupp.weight (A.cartan c) β))
    _ = _ := by
      rw [← A.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast]
      rfl

end TauCeti.SymmetrizableDatum

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {a d : ℕ} {β γ : I →₀ ℕ} (P : Parameters A k)

/-- On a sequence of four blocks with middle contents `β` and `γ`, any reduced word for
the middle-block exchange gives a coloured crossing of degree `-(β, γ)`.
The outer blocks have no effect on the degree. -/
theorem psi_prod_mul_e_mem_gradedPiece_finSumFinSumFinComm
    (i : Fin a → I) (j : Seq β) (l : Seq γ) (m : Fin d → I)
    {ω : List (Fin (((a + β.degree) + (γ.degree + d)) - 1))}
    (hω : (permCoxeterSystem ((a + β.degree) + (γ.degree + d))).IsReduced ω)
    (hw : (permCoxeterSystem ((a + β.degree) + (γ.degree + d))).wordProd ω =
      (finSumFinSumFinComm a β.degree γ.degree d).trans
        (finCongr (add_add_add_comm a γ.degree β.degree d))) :
    (ω.map psi).prod * e (P := P) (Fin.append (Fin.append i j) (Fin.append l m)) ∈
      gradedPiece P ((a + β.degree) + (γ.degree + d))
        (-A.symmetrizedMatrix.finsuppBilinForm
          (β.mapRange (↑) Nat.cast_zero) (γ.mapRange (↑) Nat.cast_zero)) := by
  have h := psi_prod_mul_e_mem_gradedPiece P ω (Fin.append (Fin.append i j) (Fin.append l m))
  rw [A.wordDegree_eq_permutationDegree ω hω, hw, A.permutationDegree_finSumFinSumFinComm] at h
  simpa only [Fin.append_left, Fin.append_right, A.sum_crossingDegree_eq_neg_finsuppBilinForm j l]
    using h

end TauCeti.KLR.QuiverHeckeAlgebra

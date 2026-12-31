/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup.Basic
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.SymmetricFour.Basic
import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Character
import TauCeti.RepresentationTheory.Induction.Permutation

/-!
# Young permutation characters on four letters

The Young permutation characters of shapes `(2,2)` and `(2,1,1)` have values
`6,2,2,0,0` and `12,2,0,0,0`, respectively, on the classes of cycle types
`1⁴`, `2·1²`, `2²`, `3·1`, and `4`. These are the traces of the representations induced
from the trivial representations of the corresponding Young subgroups.

Comparing with the certified integer character table of `S₄` gives formal expansion coefficients
`1,0,1,1,0` and `1,0,1,2,1`, in its row order: trivial, sign, degree two, standard,
and sign-twisted standard. The identities hold over every commutative ring, including the zero
ring. They are equalities of character values, not direct-sum decompositions: in characteristic
two both characters vanish. Over a field of characteristic zero the Hom-dimension theorems
recover the coefficients as multiplicities.

The fixed-tabloid calculation uses `quotientFiberSubgroupEquiv`: a fixed tabloid is a
colouring constant on cycles, with the prescribed row sizes. The colours label the rows, so
rows of equal size remain distinct. Together with the one-row, all-ones, and singleton-second-row
calculations, these give every Young permutation character on four letters.

## References

* G. James and M. Liebeck, *Representations and Characters of Groups*, Chapter 21.
* J.-P. Serre, *Linear Representations of Finite Groups*, §7.3.
-/

public section

namespace TauCeti

open Equiv Finset

private theorem youngBlock_val_two_two (μ : Nat.Partition 4) (hμ : μ.parts = {2, 2})
    (x : Fin 4) : (youngBlock μ x : ℕ) = (![0, 0, 1, 1] : Fin 4 → ℕ) x := by
  have hs : μ.parts.sort (· ≥ ·) = [2, 2] := by
    simp [hμ, Multiset.insert_eq_cons, Multiset.sort_cons]
  obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩ := (youngBlocksEquiv μ).surjective x
  rw [youngBlock_youngBlocksEquiv]
  have hi' : i < 2 := by simpa [hs] using hi
  have hj' : j < 2 := by
    interval_cases i <;> simpa [List.get_eq_getElem, hs] using hj
  have hv : (youngBlocksEquiv μ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ : ℕ) = 2 * i + j := by
    interval_cases i <;> simp [youngBlocksEquiv_apply, List.get_eq_getElem, hs]
  generalize hy : youngBlocksEquiv μ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ = y at hv ⊢
  fin_cases y <;> dsimp at hv ⊢ <;> omega

private theorem youngBlock_val_two_one_one (μ : Nat.Partition 4)
    (hμ : μ.parts = {2, 1, 1}) (x : Fin 4) :
    (youngBlock μ x : ℕ) = (![0, 0, 1, 2] : Fin 4 → ℕ) x := by
  have hs : μ.parts.sort (· ≥ ·) = [2, 1, 1] := by
    simp [hμ, Multiset.insert_eq_cons, Multiset.sort_cons]
  obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩ := (youngBlocksEquiv μ).surjective x
  rw [youngBlock_youngBlocksEquiv]
  have hi' : i < 3 := by simpa [hs] using hi
  have hj' : j < [2, 1, 1].getD i 0 := by
    interval_cases i <;> simpa [List.get_eq_getElem, hs] using hj
  have hv : (youngBlocksEquiv μ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ : ℕ) =
      (if i = 0 then j else i + 1 + j) := by
    interval_cases i <;> simp [youngBlocksEquiv_apply, Fin.sum_univ_succ,
      List.get_eq_getElem, hs]
  generalize hy : youngBlocksEquiv μ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ = y at hv ⊢
  interval_cases i <;> norm_num only [List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil] at hj'
  all_goals dsimp at hv ⊢
  all_goals fin_cases y
  all_goals dsimp at hv ⊢
  all_goals omega

private theorem youngSubgroup_two_two (μ : Nat.Partition 4) (hμ : μ.parts = {2, 2}) :
    youngSubgroup μ = fiberSubgroup (![0, 0, 1, 1] : Fin 4 → Fin 2) := by
  ext σ
  simp only [mem_youngSubgroup_iff, mem_fiberSubgroup, funext_iff, Function.comp_apply,
    ← Fin.val_inj, youngBlock_val_two_two μ hμ]
  exact forall_congr' fun x => by
    have hc : ∀ z : Fin 4,
        ((![0, 0, 1, 1] : Fin 4 → Fin 2) z : ℕ) = (![0, 0, 1, 1] : Fin 4 → ℕ) z := by
      decide
    rw [hc, hc]

private theorem youngSubgroup_two_one_one (μ : Nat.Partition 4)
    (hμ : μ.parts = {2, 1, 1}) :
    youngSubgroup μ = fiberSubgroup (![0, 0, 1, 2] : Fin 4 → Fin 3) := by
  ext σ
  simp only [mem_youngSubgroup_iff, mem_fiberSubgroup, funext_iff, Function.comp_apply,
    ← Fin.val_inj, youngBlock_val_two_one_one μ hμ]
  exact forall_congr' fun x => by
    have hc : ∀ z : Fin 4,
        ((![0, 0, 1, 2] : Fin 4 → Fin 3) z : ℕ) = (![0, 0, 1, 2] : Fin 4 → ℕ) z := by
      decide
    rw [hc, hc]

end TauCeti

namespace Nat.Partition

open TauCeti Equiv Finset

variable {k : Type*} [CommRing k]

private theorem char_ind_trivial_of_fiberSubgroup {μ : Nat.Partition 4} {m : ℕ}
    {f : Fin 4 → Fin m} (hf : youngSubgroup μ = fiberSubgroup f) (g : Perm (Fin 4)) :
    ((Representation.trivial k (youngSubgroup μ) k).ind (youngSubgroup μ).subtype).character g =
      (#{c : Fin 4 → Fin m | c ∘ g = c ∧ ∀ i, #{a | c a = i} = #{a | f a = i}} : k) := by
  rw [char_ind_trivial, hf, card_fixedPoints_quotient_fiberSubgroup]
  -- Replace classical equality of colours in the count by the computable one used by `decide`.
  congr 2
  ext c
  congr!

/-- The induced trivial character of the Young subgroup of shape `(2,2)` has values
`6,2,2,0,0` on the five numbered classes of `S₄`, over every commutative ring. -/
theorem char_ind_trivial_parts_two_two (μ : Nat.Partition 4) (hμ : μ.parts = {2, 2})
    (j : SymmetricGroupFourClassIndex) :
    ((Representation.trivial k (youngSubgroup μ) k).ind (youngSubgroup μ).subtype).character
        (symmetricGroupFourClassData.rep j) =
      (![6, 2, 2, 0, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_ind_trivial_of_fiberSubgroup (youngSubgroup_two_two μ hμ)]
  trans ((![6, 2, 2, 0, 0] : Fin 5 → ℕ) (j.cast numClasses_symmetricGroupFourClassData) : k)
  · apply congrArg (Nat.cast : ℕ → k)
    fin_cases j <;> decide
  · fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]

/-- The induced trivial character of the Young subgroup of shape `(2,1,1)` has values
`12,2,0,0,0` on the five numbered classes of `S₄`, over every commutative ring. -/
theorem char_ind_trivial_parts_two_one_one (μ : Nat.Partition 4) (hμ : μ.parts = {2, 1, 1})
    (j : SymmetricGroupFourClassIndex) :
    ((Representation.trivial k (youngSubgroup μ) k).ind (youngSubgroup μ).subtype).character
        (symmetricGroupFourClassData.rep j) =
      (![12, 2, 0, 0, 0] : Fin 5 → k) (j.cast numClasses_symmetricGroupFourClassData) := by
  rw [char_ind_trivial_of_fiberSubgroup (youngSubgroup_two_one_one μ hμ)]
  trans ((![12, 2, 0, 0, 0] : Fin 5 → ℕ) (j.cast numClasses_symmetricGroupFourClassData) : k)
  · apply congrArg (Nat.cast : ℕ → k)
    fin_cases j <;> decide
  · fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]

/-- The `(2,2)` induced character is the sum of the trivial, degree-two, and standard
rows of the certified `S₄` character table, cast from `ℤ` into `k`. -/
theorem char_ind_trivial_parts_two_two_eq_sum (μ : Nat.Partition 4) (hμ : μ.parts = {2, 2})
    (g : Perm (Fin 4)) :
    ((Representation.trivial k (youngSubgroup μ) k).ind (youngSubgroup μ).subtype).character g =
      ((symmetricGroupFourCharacterTable ⟨0, by decide⟩ (symmetricGroupFourClassData.index g) +
        symmetricGroupFourCharacterTable ⟨2, by decide⟩ (symmetricGroupFourClassData.index g) +
        symmetricGroupFourCharacterTable ⟨3, by decide⟩
          (symmetricGroupFourClassData.index g) : ℤ) : k) := by
  rw [← symmetricGroupFourClassData.character_rep_index, char_ind_trivial_parts_two_two μ hμ]
  generalize symmetricGroupFourClassData.index g = j
  trans ((![6, 2, 2, 0, 0] : Fin 5 → ℤ) (j.cast numClasses_symmetricGroupFourClassData) : k)
  · fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]
  · apply congrArg (Int.cast : ℤ → k)
    simp only [symmetricGroupFourCharacterTable_apply]
    fin_cases j <;> decide

/-- The `(2,1,1)` induced character is the sum of the trivial and degree-two rows,
twice the standard row, and the sign-twisted standard row of the certified `S₄` table,
cast from `ℤ` into `k`. -/
theorem char_ind_trivial_parts_two_one_one_eq_sum (μ : Nat.Partition 4)
    (hμ : μ.parts = {2, 1, 1}) (g : Perm (Fin 4)) :
    ((Representation.trivial k (youngSubgroup μ) k).ind (youngSubgroup μ).subtype).character g =
      ((symmetricGroupFourCharacterTable ⟨0, by decide⟩ (symmetricGroupFourClassData.index g) +
        symmetricGroupFourCharacterTable ⟨2, by decide⟩ (symmetricGroupFourClassData.index g) +
        2 * symmetricGroupFourCharacterTable ⟨3, by decide⟩ (symmetricGroupFourClassData.index g) +
        symmetricGroupFourCharacterTable ⟨4, by decide⟩
          (symmetricGroupFourClassData.index g) : ℤ) : k) := by
  rw [← symmetricGroupFourClassData.character_rep_index, char_ind_trivial_parts_two_one_one μ hμ]
  generalize symmetricGroupFourClassData.index g = j
  trans ((![12, 2, 0, 0, 0] : Fin 5 → ℤ) (j.cast numClasses_symmetricGroupFourClassData) : k)
  · fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val]
  · apply congrArg (Int.cast : ℤ → k)
    simp only [symmetricGroupFourCharacterTable_apply]
    fin_cases j <;> decide

end Nat.Partition

namespace FDRep

open TauCeti Nat.Partition Equiv Finset

/-- The multiplicities in the Young representation of shape `(2,2)`, indexed by the certified
`S₄` character rows, are `1,0,1,1,0`. The character hypothesis selects a row; no simplicity
or algebraic-closure assumption is needed for the Hom-dimension equality. -/
theorem finrank_hom_indFDRep_trivial_parts_two_two {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (Perm (Fin 4))) (μ : Nat.Partition 4) (hμ : μ.parts = {2, 2})
    (i : Fin 5)
    (hV : ∀ j, V.character (symmetricGroupFourClassData.rep j) =
      (symmetricGroupFourCharacterTable
        (i.cast numClasses_symmetricGroupFourClassData.symm) j : k)) :
    Module.finrank k (V ⟶ indFDRep (FDRep.of (Representation.trivial k (youngSubgroup μ) k))) =
      (![1, 0, 1, 1, 0] : Fin 5 → ℕ) i := by
  rw [((forget₂HomLinearEquiv V _).symm ≪≫ₗ Rep.homLinearEquiv _ _).finrank_eq]
  refine symmetricGroupFourClassData.finrank_intertwiningMap_of_character_rep
    (symmetricGroupFourCharacterTable (i.cast numClasses_symmetricGroupFourClassData.symm))
    (fun j ↦ ![6, 2, 2, 0, 0] (j.cast numClasses_symmetricGroupFourClassData)) _ hV (fun j ↦ ?_) ?_
  · rw [character_forget₂_obj, character_indFDRep, of_ρ', char_ind_trivial_parts_two_two μ hμ]
    generalize j.cast numClasses_symmetricGroupFourClassData = j
    fin_cases j <;> simp
  · simp only [symmetricGroupFourCharacterTable_apply, Fintype.card_perm, Fintype.card_fin]
    fin_cases i <;> decide

/-- The multiplicities in the Young representation of shape `(2,1,1)`, indexed by the certified
`S₄` character rows, are `1,0,1,2,1`. The character hypothesis selects a row. -/
theorem finrank_hom_indFDRep_trivial_parts_two_one_one {k : Type*} [Field k] [CharZero k]
    (V : FDRep k (Perm (Fin 4))) (μ : Nat.Partition 4) (hμ : μ.parts = {2, 1, 1})
    (i : Fin 5)
    (hV : ∀ j, V.character (symmetricGroupFourClassData.rep j) =
      (symmetricGroupFourCharacterTable
        (i.cast numClasses_symmetricGroupFourClassData.symm) j : k)) :
    Module.finrank k (V ⟶ indFDRep (FDRep.of (Representation.trivial k (youngSubgroup μ) k))) =
      (![1, 0, 1, 2, 1] : Fin 5 → ℕ) i := by
  rw [((forget₂HomLinearEquiv V _).symm ≪≫ₗ Rep.homLinearEquiv _ _).finrank_eq]
  refine symmetricGroupFourClassData.finrank_intertwiningMap_of_character_rep
    (symmetricGroupFourCharacterTable (i.cast numClasses_symmetricGroupFourClassData.symm))
    (fun j ↦ ![12, 2, 0, 0, 0] (j.cast numClasses_symmetricGroupFourClassData)) _ hV (fun j ↦ ?_) ?_
  · rw [character_forget₂_obj, character_indFDRep, of_ρ', char_ind_trivial_parts_two_one_one μ hμ]
    generalize j.cast numClasses_symmetricGroupFourClassData = j
    fin_cases j <;> simp
  · simp only [symmetricGroupFourCharacterTable_apply, Fintype.card_perm, Fintype.card_fin]
    fin_cases i <;> decide

end FDRep

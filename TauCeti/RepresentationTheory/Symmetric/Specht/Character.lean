/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Values
public import TauCeti.RepresentationTheory.Symmetric.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# The integer character of a Specht module, and the character table of `Sₙ`

The ordinary character of the rational Specht module `S^μ` takes **integer** values: a character
value at an element of finite order is an algebraic integer, and a rational algebraic integer is
an integer. We record it as `TauCeti.spechtChar μ : Equiv.Perm (Fin n) → ℤ`.

Over any commutative ring `R`, casting this integer into `R` gives the trace of the permutation
on the Specht module constructed over `R` (`TauCeti.spechtChar_cast`). Indeed, the expansion of
a relabelled standard polytabloid in the integral standard basis maps to its expansion over `R`.
Taking `R = ℚ` first identifies the integral trace with the ordinary character.

A character is a class function, and the conjugacy classes of `Sₙ` are the partitions of `n`
(`TauCeti.partitionEquivConjClasses`), so `spechtChar μ` descends to a function of a partition
`ν`, its **character value** `TauCeti.spechtCharValue μ ν`. Both indices being partitions of `n`,
these values assemble into a square integer matrix, the **character table of the symmetric group**
`TauCeti.symmetricCharacterTable n`. Its rows are indexed by the Specht modules, which are
precisely the irreducible rational representations of `Sₙ`
(`TauCeti.partitionEquivSimpleModuleClasses`), and its columns by the conjugacy classes; the
column of the identity holds the degrees.

The general half of the argument is stated for an arbitrary rational representation of a finite
group, as `FDRep.intCharacter`, and is what this file specializes. Nothing here computes
an entry of the table: the recursion that does is the Murnaghan--Nakayama rule, which needs rim
hooks and is not proved here. The comparison with the library's general
`TauCeti.characterTable k G`, which lives over an algebraically closed field and enumerates its
rows by `Fin (Nat.card (ConjClasses G))`, and the table properties that one carries — the
orthogonality relations and the specification `TauCeti.IsCharacterTableSpec` — are in
`TauCeti/RepresentationTheory/Symmetric/Specht/Orthogonality.lean`.

## Main definitions

* `TauCeti.spechtChar`: the `ℤ`-valued character `χ^μ` of the Specht module `S^μ`.
* `TauCeti.spechtCharConjClasses`: its descent to the conjugacy classes of `Sₙ`.
* `TauCeti.spechtCharValue`: its value on the class of cycle type `ν`.
* `TauCeti.symmetricCharacterTable`: the character table of `Sₙ`, a
  `Matrix (Nat.Partition n) (Nat.Partition n) ℤ`.

## Main results

* `TauCeti.character_spechtModule_apply`: the character of the partition-indexed `S^μ` is that of
  the diagram-indexed Specht module of `YoungDiagram.ofPartition μ`.
* `TauCeti.spechtChar_cast`: the integer character casts to the character of `S^μ` over any
  commutative ring.
* `Nat.Partition.character_spechtModule_intCast`: over a field the bundled `FDRep.character`
  simplifies to the same cast.
* `TauCeti.spechtChar_eq_of_partition_eq`: it depends only on the cycle type.
* `TauCeti.spechtChar_inv`: it takes the same value at a permutation and at its inverse.
* `TauCeti.spechtChar_one`: the value at the identity is the degree `dim_ℚ S^μ`.
* `TauCeti.spechtChar_one_eq_finrank`: this ordinary degree is the rank of `S^μ` over any
  nontrivial commutative ring.
* `TauCeti.spechtChar_one_pos`: that degree is positive.
* `Representation.finiteDimensional_of_character_one_eq_spechtChar_one`: in characteristic zero,
  agreement with a Specht character at the identity forces finite dimension.
* `TauCeti.spechtChar_shapePartition`: the character of the Specht module of a Young diagram `D`
  is `χ^μ` for the shape partition `μ` of `D`.
* `TauCeti.spechtChar_eq_value`: the character is read off the character table.
* `TauCeti.intCast_symmetricCharacterTable_apply`: the table recovers the character over any
  commutative ring.
* `TauCeti.symmetricCharacterTable_one`: the column of the identity class holds the degrees.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 6.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 4.10.
-/

public section

namespace TauCeti

open Module

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **The character of `S^μ` is the character of the diagram-indexed Specht module**
`TauCeti.spechtSubrepresentation (YoungDiagram.ofPartition μ)`. The permutation of tableau labels
in `Fin n` is transported to `Fin (YoungDiagram.ofPartition μ).card` by `finCongr`. -/
theorem character_spechtModule_apply (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    Representation.character (spechtModule (R := R) μ).ρ σ =
      (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toRepresentation.character
        ((finCongr (YoungDiagram.card_ofPartition μ).symm).permCongr σ) :=
  (rfl)

/-! ## The integer character -/

/-- **The integer character `χ^μ` of the Specht module** `S^μ`. This is the integer-valued
refinement of the rational character (`FDRep.intCharacter`), related to the trace over each
commutative ring by `TauCeti.spechtChar_cast`. -/
noncomputable def spechtChar (μ : n.Partition) : Equiv.Perm (Fin n) → ℤ :=
  FDRep.intCharacter (spechtModule (R := ℚ) μ)

theorem spechtChar_def (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ = FDRep.intCharacter (spechtModule (R := ℚ) μ) σ := (rfl)

open YoungTableau in
/-- The trace of relabelling in the standard polytabloid basis is obtained by casting the
corresponding integral trace. -/
private theorem intCast_character_spechtSubrepresentation (D : YoungDiagram)
    (σ : Equiv.Perm (Fin D.card)) :
    ((spechtSubrepresentation (R := ℤ) D).toRepresentation.character σ : R) =
      (spechtSubrepresentation (R := R) D).toRepresentation.character σ := by
  let b := standardPolytabloidBasis (R := ℤ) D
  let c := standardPolytabloidBasis (R := R) D
  rw [Representation.character, Representation.character, LinearMap.trace_eq_matrix_trace ℤ b,
    LinearMap.trace_eq_matrix_trace R c, Matrix.trace, Matrix.trace, Int.cast_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  let v := (spechtSubrepresentation (R := ℤ) D).toRepresentation σ (b T)
  -- Cast the expansion in the ambient tabloid module: the relabelled tableau need not be standard.
  have h : (spechtSubrepresentation (R := R) D).toRepresentation σ (c T) =
      ∑ S, (b.repr v S : R) • c S := by
    have hℤ := (b.sum_repr v).symm
    simp only [v, b, c, Subrepresentation.toRepresentation_apply_coe, Submodule.coe_sum,
      Submodule.coe_smul, coe_standardPolytabloidBasis] at hℤ ⊢
    rw [← polytabloid_relabel] at hℤ ⊢
    simpa only [map_sum, map_zsmul, monoidAlgebraScalarMap_polytabloid, Int.cast_smul_eq_zsmul]
      using congrArg (monoidAlgebraScalarMap ℤ R _) hℤ
  rw [h]
  exact (congrFun (c.repr_sum_self (fun S => (b.repr v S : R))) T).symm

-- Simplify the character before `FDRep.of_ρ'` unfolds the action of `spechtModule`.
/-- **The integer character of `S^μ` casts to the trace on `S^μ` over `R`.** Simplification
reads this backwards, reducing native characters to casts of the ordinary character. -/
@[simp↓ ←]
theorem spechtChar_cast (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtChar μ σ : R) = Representation.character (spechtModule (R := R) μ).ρ σ := by
  rw [character_spechtModule_apply, ← intCast_character_spechtSubrepresentation]
  refine congrArg (Int.cast : ℤ → R) (Int.cast_injective (α := ℚ) ?_)
  rw [spechtChar_def, FDRep.intCharacter_cast, ← FDRep.character_ρ,
    character_spechtModule_apply, intCast_character_spechtSubrepresentation]

-- Match the class function before `FDRep.of_ρ'` unfolds the action.
/-- Changing the coefficients of the Specht character gives the character of the Specht
module constructed over the target ring. -/
@[simp↓]
theorem _root_.RingHom.map_ofCharacter_spechtModule {S : Type*} [CommRing S] (φ : R →+* S)
    (μ : n.Partition) :
    ClassFunction.map φ (ClassFunction.ofCharacter (spechtModule (R := R) μ).ρ) =
      ClassFunction.ofCharacter (spechtModule (R := S) μ).ρ := by
  ext σ
  simp only [ClassFunction.map_apply, ClassFunction.ofCharacter_apply]
  exact (congrArg φ (spechtChar_cast (R := R) μ σ).symm).trans
    ((map_intCast φ (spechtChar μ σ)).trans (spechtChar_cast (R := S) μ σ))

-- Match the applied character before `FDRep.character_of` rewrites the underlying function.
/-- Over a field, the bundled character of the Specht module is the cast of its ordinary
integer character. This gives `FDRep.character` the same normal form as `Representation.character`
in `TauCeti.spechtChar_cast`. -/
@[simp↓]
theorem _root_.Nat.Partition.character_spechtModule_intCast {K : Type*} [Field K]
    (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModule (R := K) μ).character σ = (spechtChar μ σ : K) := by
  rw [← FDRep.character_ρ, ← spechtChar_cast]

/-- **The integer character is a class function.** -/
@[simp]
theorem spechtChar_conj (μ : n.Partition) (σ τ : Equiv.Perm (Fin n)) :
    spechtChar μ (τ * σ * τ⁻¹) = spechtChar μ σ :=
  FDRep.intCharacter_conj (spechtModule (R := ℚ) μ) σ τ

/-- Conjugate permutations have the same integer character. -/
theorem spechtChar_eq_of_isConj (μ : n.Partition) {σ τ : Equiv.Perm (Fin n)} (h : IsConj σ τ) :
    spechtChar μ σ = spechtChar μ τ :=
  FDRep.intCharacter_eq_of_isConj (spechtModule (R := ℚ) μ) h

/-- A permutation is conjugate to its inverse, so the integer character takes the same value at
both. -/
@[simp]
theorem spechtChar_inv (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ⁻¹ = spechtChar μ σ :=
  spechtChar_eq_of_isConj μ (Equiv.Perm.isConj_iff_cycleType_eq.mpr σ.cycleType_inv)

/-- **The integer character depends only on the cycle type**, two permutations of `Fin n` being
conjugate exactly when they have the same partition. -/
theorem spechtChar_eq_of_partition_eq (μ : n.Partition) {σ τ : Equiv.Perm (Fin n)}
    (h : σ.partition = τ.partition) : spechtChar μ σ = spechtChar μ τ :=
  spechtChar_eq_of_isConj μ (Equiv.Perm.partition_eq_of_isConj.mpr h)

/-- **The value at the identity is the degree** `dim_ℚ S^μ`. -/
@[simp]
theorem spechtChar_one (μ : n.Partition) : spechtChar μ 1 = finrank ℚ (spechtModule (R := ℚ) μ) :=
  FDRep.intCharacter_one (spechtModule (R := ℚ) μ)

/-- The ordinary degree `χ^μ(1)` equals the rank of the Specht module over any nontrivial
commutative ring `R`: both count the standard tableaux of shape `μ` by
`TauCeti.finrank_spechtModule`. -/
theorem spechtChar_one_eq_finrank (R : Type*) [CommRing R] [Nontrivial R] (μ : n.Partition) :
    spechtChar μ 1 = finrank R (spechtModule (R := R) μ) := by
  rw [spechtChar_one, finrank_spechtModule, finrank_spechtModule]

/-- **The value at the identity is positive**, the Specht module `S^μ` being nonzero. -/
theorem spechtChar_one_pos (μ : n.Partition) : 0 < spechtChar μ 1 := by
  rw [spechtChar_one]
  exact_mod_cast finrank_spechtModule_pos μ

/-- A representation in characteristic zero whose character agrees with `χ^μ` at `1` is
finite-dimensional: the Specht degree is positive, whereas the trace vanishes in infinite
dimension. -/
theorem _root_.Representation.finiteDimensional_of_character_one_eq_spechtChar_one
    {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (Equiv.Perm (Fin n)) V) {μ : n.Partition}
    (h : ρ.character 1 = spechtChar μ 1) : FiniteDimensional k V :=
  ρ.finiteDimensional_of_character_ne_zero
    (h.trans_ne (Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne'))

-- As above, match the character before simplification of the underlying submodule.
/-- **The character of the Specht module of a diagram.** The action on
`TauCeti.spechtSubrepresentation D` relabels tableau entries in `Fin D.card`. Its trace is the
integer character of the shape partition of `D` cast into `R`. -/
@[simp↓ ←]
theorem spechtChar_shapePartition (D : YoungDiagram) (σ : Equiv.Perm (Fin D.card)) :
    (spechtChar (shapePartition D) σ : R) =
      (spechtSubrepresentation (R := R) D).toRepresentation.character σ := by
  rw [spechtChar_cast, FDRep.of_ρ']
  let e := spechtSubrepresentationCongr (R := R) (ofPartition_shapePartition D)
    (YoungDiagram.card_ofPartition (shapePartition D)).symm rfl
  refine (congrFun (Representation.char_iso e) σ).trans ?_
  simp

/-! ## Descent to the conjugacy classes -/

/-- **The integer character as a function of the conjugacy class**, the descent
(`TauCeti.ClassFunction.toConjClasses`) of the class function `FDRep.intClassFunction` of
`S^μ`. -/
noncomputable def spechtCharConjClasses (μ : n.Partition) : ConjClasses (Equiv.Perm (Fin n)) → ℤ :=
  ClassFunction.toConjClasses (FDRep.intClassFunction (spechtModule (R := ℚ) μ))

theorem spechtCharConjClasses_def (μ : n.Partition) :
    spechtCharConjClasses μ =
      ClassFunction.toConjClasses (FDRep.intClassFunction (spechtModule (R := ℚ) μ)) := (rfl)

@[simp]
theorem spechtCharConjClasses_mk (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtCharConjClasses μ (ConjClasses.mk σ) = spechtChar μ σ := by
  rw [spechtCharConjClasses_def, ClassFunction.toConjClasses_mk, FDRep.intClassFunction_apply,
    spechtChar_def]

/-- **The character value of `S^μ` on the class of cycle type `ν`**, the entry `χ^μ(ν)` of the
character table. -/
noncomputable def spechtCharValue (μ ν : n.Partition) : ℤ :=
  spechtCharConjClasses μ (partitionEquivConjClasses n ν)

theorem spechtCharValue_def (μ ν : n.Partition) :
    spechtCharValue μ ν = spechtCharConjClasses μ (partitionEquivConjClasses n ν) := (rfl)

/-- The character value is computed at any permutation representing the class of `ν`. -/
theorem spechtCharValue_eq_spechtChar (μ ν : n.Partition) {σ : Equiv.Perm (Fin n)}
    (hσ : ConjClasses.mk σ = partitionEquivConjClasses n ν) :
    spechtCharValue μ ν = spechtChar μ σ := by
  rw [spechtCharValue_def, ← hσ, spechtCharConjClasses_mk]

/-- **The integer character is read off the character table**, at the partition indexing the class
of the permutation. -/
theorem spechtChar_eq_value (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    spechtChar μ σ =
      spechtCharValue μ ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) := by
  rw [spechtCharValue_def, Equiv.apply_symm_apply, spechtCharConjClasses_mk]

/-! ## The character table -/

/-- **The character table of the symmetric group `Sₙ`**: the integer matrix whose `(μ, ν)` entry is
the value `χ^μ(ν)` of the character of the Specht module `S^μ` on the conjugacy class of cycle
type `ν`. Both indices are partitions of `n`, which index the irreducible rational representations
(`TauCeti.partitionEquivSimpleModuleClasses`) and the conjugacy classes
(`TauCeti.partitionEquivConjClasses`) respectively.

Implementation note: this is not the library's general `TauCeti.characterTable k G`, which is
defined over an algebraically closed field, takes values there, and enumerates its rows by
`Fin (Nat.card (ConjClasses G))` through an arbitrary choice of ordering of the irreducible
characters. This matrix is the `ℤ`-valued table of `Sₙ` re-indexed on both sides by the partitions
of `n`; the comparison with `TauCeti.characterTable ℂ (Equiv.Perm (Fin n))` and the table
properties the general table carries — the orthogonality relations and the character-table
specification `TauCeti.IsCharacterTableSpec` — are proved in
`TauCeti/RepresentationTheory/Symmetric/Specht/Orthogonality.lean`. -/
noncomputable def symmetricCharacterTable (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  Matrix.of fun μ ν => spechtCharValue μ ν

@[simp]
theorem symmetricCharacterTable_apply (μ ν : n.Partition) :
    symmetricCharacterTable n μ ν = spechtCharValue μ ν := (rfl)

/-- **The character table recovers the characters of the Specht modules over `R`** by casting
the entry for the cycle type of the permutation. -/
theorem intCast_symmetricCharacterTable_apply (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    ((symmetricCharacterTable n μ
        ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) : ℤ) : R) =
      Representation.character (spechtModule (R := R) μ).ρ σ := by
  rw [symmetricCharacterTable_apply, ← spechtChar_eq_value, spechtChar_cast]

/-- **The column of the identity holds the degrees** `dim_ℚ S^μ`. -/
theorem symmetricCharacterTable_one (μ : n.Partition) :
    symmetricCharacterTable n μ ((partitionEquivConjClasses n).symm (ConjClasses.mk 1)) =
      finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [symmetricCharacterTable_apply, ← spechtChar_eq_value, spechtChar_one]

end TauCeti

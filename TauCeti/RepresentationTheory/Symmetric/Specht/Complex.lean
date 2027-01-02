/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring
import TauCeti.RepresentationTheory.CharacterTable.Independence
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Specht.AbsoluteIrreducibility

/-!
# The complex Specht modules classify the irreducible complex representations of `Sₙ`

The Specht module `S^μ` is defined over `ℚ`, and this file extends its scalars to `ℂ`:
`TauCeti.spechtModuleℂ μ` is `ℂ ⊗_ℚ S^μ`, an object of `FDRep ℂ Sₙ`. The point of the file is that
nothing is lost and nothing is gained in the passage — the complex Specht modules are again
**simple**, again pairwise **non-isomorphic**, and again **all** of the simple objects — so the
partitions of `n` classify the irreducible complex representations of the symmetric group exactly as
they classify the rational ones (`TauCeti.partitionEquivSimpleFDRepClasses`).

The rational Specht modules are irreducible (`TauCeti.isIrreducible_spechtModule`) and have only
scalar equivariant endomorphisms (`TauCeti.algebraMap_intertwiningMap_spechtModule_bijective`).
Together these give **absolute irreducibility**, which persists under extension of scalars
(`Representation.isAbsolutelyIrreducible_baseChange_iff`).

By Noether–Deuring (`Representation.nonempty_equiv_baseChange_iff`), two rational Specht modules
become isomorphic over `ℂ` only if they were already isomorphic over `ℚ`. Thus distinct partitions
still give non-isomorphic modules (`Nat.Partition.spechtModule_iso_iff`). Since `ℂ[Sₙ]` is
semisimple, the number of conjugacy classes of `Sₙ` bounds the number of isomorphism classes of
simple objects. There are exactly that many partitions of `n`, so the list is complete.

Because the character of `S^μ` is integer-valued (`TauCeti.spechtChar`), the complex characters are
the same integers read in `ℂ`, and the integer-valued character table of `Sₙ`
(`TauCeti.symmetricCharacterTable`, a `Matrix (Nat.Partition n) (Nat.Partition n) ℤ`), whose casts
recover the rational character values, therefore records the complex ones just as well: the
irreducible complex characters of `Sₙ` are exactly the `χ^μ`.

## Main definitions

* `TauCeti.spechtModuleℂ`: the complex Specht module `ℂ ⊗_ℚ S^μ`.
* `TauCeti.spechtModuleℂFDRepClass`: its isomorphism class as a simple object of `FDRep ℂ Sₙ`.
* `TauCeti.partitionEquivSimpleFDRepClassesℂ`: **the classification**, `μ ↦ ℂ ⊗_ℚ S^μ` as a
  bijection from `Nat.Partition n` to the isomorphism classes of simple objects of `FDRep ℂ Sₙ`.

## Main results

* `TauCeti.character_spechtModuleℂ` and `TauCeti.character_spechtModuleℂ_intCast`: the complex
  character is the rational character, equivalently the integer character `χ^μ`, read in `ℂ`.
* `TauCeti.finrank_spechtModuleℂ`: extending the scalars does not change the dimension.
* `TauCeti.instSimpleSpechtModuleℂ`: **the complex Specht module is simple.**
* `TauCeti.spechtModuleℂ_iso_iff`: complex Specht modules of distinct shapes are non-isomorphic.
* `TauCeti.existsUnique_nonempty_iso_spechtModuleℂ`: every simple object of `FDRep ℂ Sₙ` is a
  complex Specht module for exactly one partition.
* `TauCeti.existsUnique_character_eq_spechtChar`: **the ℂ-corollary** — the irreducible complex
  characters of `Sₙ` are exactly the integer characters `χ^μ`, one for each partition of `n`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.4.
-/

public section

namespace TauCeti

open CategoryTheory
open _root_.Module (finrank)
open scoped MonoidAlgebra

variable {n : ℕ}

/-! ### The complex Specht module -/

/-- **The complex Specht module** `ℂ ⊗_ℚ S^μ`, the scalar extension of the rational Specht module
`TauCeti.spechtModule` to `ℂ`. It is simple (`TauCeti.instSimpleSpechtModuleℂ`), and as `μ` ranges
over the partitions of `n` these exhaust the simple objects of `FDRep ℂ Sₙ` without repetition
(`TauCeti.partitionEquivSimpleFDRepClassesℂ`). -/
noncomputable def spechtModuleℂ (μ : n.Partition) : FDRep ℂ (Equiv.Perm (Fin n)) :=
  FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) μ).ρ)

/-- The complex Specht module is the object of `FDRep ℂ Sₙ` carrying the base change of the
rational Specht representation. -/
theorem spechtModuleℂ_def (μ : n.Partition) :
    spechtModuleℂ μ = FDRep.of (Representation.baseChange ℂ (spechtModule (R := ℚ) μ).ρ) := (rfl)

/-- **The complex character is the rational character read in `ℂ`.** -/
theorem character_spechtModuleℂ (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℂ μ).character σ = algebraMap ℚ ℂ ((spechtModule (R := ℚ) μ).character σ) := by
  rw [spechtModuleℂ_def, FDRep.character, FDRep.of_ρ']
  exact Representation.character_baseChange _ σ

/-- **The complex character is the integer character `χ^μ` read in `ℂ`.** Combined with
`TauCeti.spechtChar_eq_value` this says that the integer-valued character table of `Sₙ`,
`TauCeti.symmetricCharacterTable`, whose casts recover the rational character values, records the
complex ones too. -/
@[simp]
theorem character_spechtModuleℂ_intCast (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (spechtModuleℂ μ).character σ = (spechtChar μ σ : ℂ) := by
  simp [character_spechtModuleℂ]

/-- Extending the rational Specht module to `ℂ` gives the same class function as constructing
the Specht module over `ℂ` directly. -/
theorem _root_.Nat.Partition.ofCharacter_spechtModuleℂ (μ : n.Partition) :
    ClassFunction.ofCharacter (spechtModuleℂ μ).ρ =
      ClassFunction.ofCharacter (spechtModule (R := ℂ) μ).ρ := by
  refine Subtype.ext (funext fun σ => ?_)
  rw [ClassFunction.ofCharacter_apply, ClassFunction.ofCharacter_apply, FDRep.character_ρ,
    character_spechtModuleℂ_intCast, spechtChar_cast]

/-- **Extending the scalars does not change the dimension.** -/
theorem finrank_spechtModuleℂ (μ : n.Partition) :
    finrank ℂ (spechtModuleℂ μ) = finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [spechtModuleℂ_def]
  exact Module.finrank_baseChange

/-! ### Simplicity and distinctness -/

/-- **The complex Specht module is simple.** The rational Specht module is absolutely irreducible,
so it remains irreducible over `ℂ`. -/
instance instSimpleSpechtModuleℂ (μ : n.Partition) : Simple (spechtModuleℂ μ) := by
  have hirr := isIrreducible_spechtModule (k := ℚ) μ
  have hrad : spechtFormRadical (R := ℚ) μ ≠ ⊤ :=
    (spechtFormRadical_eq_bot μ).trans_ne bot_ne_top
  have habs := hirr.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
    (algebraMap_intertwiningMap_spechtModule_bijective hrad).surjective
  rw [FDRep.simple_iff_isIrreducible, spechtModuleℂ_def, FDRep.of_ρ']
  exact (Representation.isAbsolutelyIrreducible_baseChange_iff.mpr habs).isIrreducible

/-- **Complex Specht modules of distinct shapes are non-isomorphic.** -/
@[simp]
theorem spechtModuleℂ_iso_iff (μ ν : n.Partition) :
    Nonempty (spechtModuleℂ μ ≅ spechtModuleℂ ν) ↔ μ = ν := by
  rw [← μ.spechtModule_iso_iff (R := ℚ) ν (fun _ ↦ two_ne_zero)]
  simpa only [spechtModuleℂ_def, nonempty_fdRepIso_iff, FDRep.of_ρ'] using
    Representation.nonempty_equiv_baseChange_iff (L := ℂ)
      (spechtModule (R := ℚ) μ).ρ (spechtModule (R := ℚ) ν).ρ

/-- **A complex Specht module is determined by its character.** A simple object of `FDRep ℂ Sₙ` is
determined by its character (`FDRep.nonempty_iso_of_character_eq_of_simple`), and complex Specht
modules of distinct shapes are non-isomorphic. -/
theorem spechtModuleℂ_character_injective :
    Function.Injective fun μ : n.Partition => (spechtModuleℂ μ).character := fun _ _ h =>
  (spechtModuleℂ_iso_iff _ _).mp (FDRep.nonempty_iso_of_character_eq_of_simple _ _ h)

/-! ### The classification -/

/-- **The isomorphism class of the complex Specht module `ℂ ⊗_ℚ S^μ`** as a simple object of
`FDRep ℂ Sₙ`. The complex counterpart of `TauCeti.spechtModuleFDRepClass`. -/
noncomputable def spechtModuleℂFDRepClass (μ : n.Partition) :
    SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)) :=
  SimpleFDRepClasses.mk (spechtModuleℂ μ)

@[simp]
theorem spechtModuleℂFDRepClass_def (μ : n.Partition) :
    spechtModuleℂFDRepClass μ = SimpleFDRepClasses.mk (spechtModuleℂ μ) :=
  (rfl)

/-- **The complex Specht modules exhaust the simple objects of `FDRep ℂ Sₙ`.** They are pairwise
non-isomorphic and as many as the conjugacy classes of `Sₙ`, and over a field whose group algebra
is semisimple, as `ℂ[Sₙ]` is, the conjugacy classes bound the isomorphism classes of simple objects
(`TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le`), so there is no room
for any other. -/
theorem spechtModuleℂFDRepClass_bijective :
    Function.Bijective (spechtModuleℂFDRepClass (n := n)) := by
  refine SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le ?_
    (Nat.card_congr (partitionEquivConjClasses n).symm).le
  intro μ ν h
  rw [spechtModuleℂFDRepClass_def, spechtModuleℂFDRepClass_def,
    SimpleFDRepClasses.mk_eq_mk_iff] at h
  exact (spechtModuleℂ_iso_iff μ ν).mp h

/-- **The classification of the irreducible complex representations of the symmetric group**:
`μ ↦ ℂ ⊗_ℚ S^μ` is a bijection from the partitions of `n` to the isomorphism classes of simple
objects of `FDRep ℂ Sₙ`. It is the complex counterpart of
`TauCeti.partitionEquivSimpleFDRepClasses`, indexed by the same partitions. -/
noncomputable def partitionEquivSimpleFDRepClassesℂ (n : ℕ) :
    n.Partition ≃ SimpleFDRepClasses ℂ (Equiv.Perm (Fin n)) :=
  Equiv.ofBijective _ spechtModuleℂFDRepClass_bijective

@[simp]
theorem partitionEquivSimpleFDRepClassesℂ_apply (μ : n.Partition) :
    partitionEquivSimpleFDRepClassesℂ n μ = spechtModuleℂFDRepClass μ :=
  (rfl)

/-- The partition a complex Specht module's class names is the partition it was built from: the
`symm` companion of `TauCeti.partitionEquivSimpleFDRepClassesℂ_apply`. -/
@[simp]
theorem partitionEquivSimpleFDRepClassesℂ_symm_mk_spechtModuleℂ (μ : n.Partition) :
    (partitionEquivSimpleFDRepClassesℂ n).symm
      (SimpleFDRepClasses.mk (spechtModuleℂ μ)) = μ := by
  rw [← spechtModuleℂFDRepClass_def, ← partitionEquivSimpleFDRepClassesℂ_apply,
    Equiv.symm_apply_apply]

/-- **Every simple object of `FDRep ℂ Sₙ` is a complex Specht module for exactly one
partition.** -/
theorem existsUnique_nonempty_iso_spechtModuleℂ (X : FDRep ℂ (Equiv.Perm (Fin n))) [Simple X] :
    ∃! μ : n.Partition, Nonempty (X ≅ spechtModuleℂ μ) := by
  obtain ⟨μ, hμ⟩ := spechtModuleℂFDRepClass_bijective.surjective (SimpleFDRepClasses.mk X)
  rw [spechtModuleℂFDRepClass_def, SimpleFDRepClasses.mk_eq_mk_iff] at hμ
  refine ⟨μ, ⟨hμ.some.symm⟩, fun ν hν => ?_⟩
  exact (spechtModuleℂ_iso_iff ν μ).mp ⟨hν.some.symm.trans hμ.some.symm⟩

/-- **The `ℂ`-corollary: the irreducible complex characters of `Sₙ` are exactly the `χ^μ`.** Every
simple object of `FDRep ℂ Sₙ` has, for exactly one partition `μ` of `n`, the integer character
`TauCeti.spechtChar` of the Specht module `S^μ` read in `ℂ`. With
`TauCeti.spechtChar_eq_value` this identifies the integer-valued
`TauCeti.symmetricCharacterTable n`, whose casts recover the rational character values, as
recording the complex character table of `Sₙ` as well. -/
theorem existsUnique_character_eq_spechtChar (X : FDRep ℂ (Equiv.Perm (Fin n))) [Simple X] :
    ∃! μ : n.Partition, X.character = fun σ => (spechtChar μ σ : ℂ) := by
  obtain ⟨μ, ⟨e⟩, -⟩ := existsUnique_nonempty_iso_spechtModuleℂ X
  have hμ : X.character = fun σ => (spechtChar μ σ : ℂ) := by
    rw [FDRep.char_iso e]
    exact funext (character_spechtModuleℂ_intCast μ)
  refine ⟨μ, hμ, fun ν hν => ?_⟩
  have hchar : (spechtModuleℂ ν).character = (spechtModuleℂ μ).character := by
    funext σ
    rw [character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast]
    exact congrFun (hν.symm.trans hμ) σ
  exact spechtModuleℂ_character_injective hchar

end TauCeti

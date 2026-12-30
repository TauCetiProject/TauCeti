/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Clifford.Alternating.Basic
public import TauCeti.RepresentationTheory.Induction.LiesOver
import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

/-!
# Restricting an induced alternating-group character

With at least two labels, the index-two isomorphism
`TauCeti.nonempty_iso_resFDRep_indFDRep_ofLinearCharacter_of_index_two` identifies the
restriction of the representation induced from a linear character `χ` with `χ ⊕ χ⁻¹`,
since odd permutations invert `χ` by `MonoidHom.map_conjNormal_alternatingGroup_eq_inv`.
Taking characters with `FDRep.char_iso` and `FDRep.char_biprod` gives the two-coset formula
`χ + χ⁻¹` on the alternating group over every field. On odd permutations the induced
character vanishes by `TauCeti.character_indFDRep_eq_zero_of_notMem`.

Over an algebraically closed field of characteristic zero, a nontrivial linear character of
`A₄` induces a two-dimensional irreducible of `S₄`. Frobenius reciprocity shows that this is the
unique irreducible of `S₄` lying over either constituent.

## References

* I. M. Isaacs, *Character Theory of Finite Groups*, Chapter 6.
* J.-P. Serre, *Linear Representations of Finite Groups*, §7.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace MonoidHom

open TauCeti

universe u v

variable {k : Type u} {α : Type v} [Field k] [DecidableEq α] [Fintype α] [Nontrivial α]

/-- Restriction to the alternating group of the representation induced from `χ` is the
direct sum of `χ` and `χ⁻¹`, over every field. -/
theorem nonempty_iso_res_indFDRep_ofLinearCharacter_alternatingGroup
    (χ : alternatingGroup α →* kˣ) :
    Nonempty ((alternatingGroup α).resFDRep (indFDRep (FDRep.ofLinearCharacter χ)) ≅
      FDRep.ofLinearCharacter χ ⊞ FDRep.ofLinearCharacter χ⁻¹) := by
  obtain ⟨s, hs, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp
    (alternatingGroup.index_eq_two (α := α))
  refine nonempty_iso_resFDRep_indFDRep_ofLinearCharacter_of_index_two
    (φ := χ⁻¹) alternatingGroup.index_eq_two hs fun x y hy ↦ ?_
  rw [show y = MulAut.conjNormal s x from
    Subtype.ext (hy.trans (MulAut.conjNormal_apply _ x).symm)]
  exact χ.map_conjNormal_alternatingGroup_eq_inv hs x

/-- On the alternating subgroup, induction of a linear character has character `χ + χ⁻¹`.
This division-free formula holds over every field. -/
@[simp]
theorem character_indFDRep_ofLinearCharacter_alternatingGroup
    (χ : alternatingGroup α →* kˣ) (g : alternatingGroup α) :
    (indFDRep (FDRep.ofLinearCharacter χ)).character (g : Equiv.Perm α) =
      (χ g : k) + ((χ g)⁻¹ : kˣ) := by
  obtain ⟨e⟩ := χ.nonempty_iso_res_indFDRep_ofLinearCharacter_alternatingGroup
  simpa only [Subgroup.resFDRep, FDRep.character_actionRes, Subgroup.subtype_apply,
    FDRep.char_biprod, Pi.add_apply, FDRep.char_ofLinearCharacter, _root_.inv_apply] using
    congrFun (FDRep.char_iso e) g

end MonoidHom

namespace FDRep

open TauCeti

universe u

variable {k α : Type u} [Field k] [DecidableEq α] [Fintype α] [Nontrivial α]
  [CharZero k] [IsAlgClosed k]

/-- The irreducible induced from a nontrivial alternating-group linear character is the
unique symmetric-group irreducible lying over that character. For `A₄ ◁ S₄`, this recovers
the two-dimensional irreducible from either of the two nontrivial linear constituents. -/
theorem liesOver_alternatingGroup_iff_nonempty_iso_indFDRep
    (W : FDRep k (Equiv.Perm α)) [Simple W]
    {χ : alternatingGroup α →* kˣ} (hχ : χ ≠ 1) :
    W.LiesOver (alternatingGroup α).subtype (ofLinearCharacter χ) ↔
      Nonempty (indFDRep (ofLinearCharacter χ) ≅ W) := by
  have : Simple (indFDRep (ofLinearCharacter χ)) :=
    simple_indFDRep_ofLinearCharacter_alternatingGroup hχ
  constructor
  · intro h
    -- `FDRep.finrank_hom_indFDRep` follows from `FDRep.indResFDRepHomEquiv`.
    have hpos : 0 < Module.finrank k (indFDRep (ofLinearCharacter χ) ⟶ W) := by
      rw [FDRep.finrank_hom_indFDRep]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr (liesOver_iff.mp h)
    apply (finrank_hom_simple_simple_eq_one_iff k _ _).mp
    exact Nat.le_antisymm (finrank_hom_simple_simple_le_one k _ _) hpos
  · rintro ⟨e⟩
    obtain ⟨r⟩ := χ.nonempty_iso_res_indFDRep_ofLinearCharacter_alternatingGroup
    have h : (indFDRep (ofLinearCharacter χ)).LiesOver
        (alternatingGroup α).subtype (ofLinearCharacter χ) := by
      rw [liesOver_iff]
      refine ⟨biprod.inl ≫ r.inv, ?_⟩
      intro hzero
      have hid := congrArg (fun f => f ≫ r.hom ≫ biprod.fst) hzero
      exact CategoryTheory.id_ne_zero (ofLinearCharacter χ) (by simpa using hid)
    exact h.of_iso_left e

end FDRep

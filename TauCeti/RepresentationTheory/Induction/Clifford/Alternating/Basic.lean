/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.GroupTheory.Perm.AlternatingCharacter
public import TauCeti.RepresentationTheory.Induction.Inertia
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.Induction.Mackey.LinearCharacter
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Conjugation

/-!
# Clifford theory along `A₄ ◁ S₄`: inertia and induction of linear characters

The alternating group is normal in the symmetric group, so Clifford theory applies to the pair
`alternatingGroup α ◁ Equiv.Perm α`, and the first thing it asks for is the **inertia group** of a
representation of the normal subgroup. This file computes it for a linear character: for a
*nontrivial* `χ : alternatingGroup α →* kˣ`,

`inertia (FDRep.ofLinearCharacter χ) = alternatingGroup α`,

the smallest value Clifford theory allows, `TauCeti.le_inertia` giving the other inclusion for
free. The computation is the group theory of `TauCeti.GroupTheory.Perm.AlternatingCharacter`: an
odd permutation inverts every linear character of the alternating group, so it moves a nontrivial
one, and `χ` and `χ⁻¹` are two distinct characters making up one conjugation orbit.

Over every field, `χ` and `χ⁻¹` induce isomorphic representations. An odd permutation pulls
`χ` back to `χ⁻¹` by `MonoidHom.comp_conjNormal_alternatingGroup_eq_inv`. Induction is invariant
under conjugation by `Representation.indEquivOfConj`, used here in its finite-dimensional form
`TauCeti.nonempty_iso_indFDRep_conjNormalFDRep`. With at most one label, the alternating group
is trivial and the two characters already agree.

Over an algebraically closed field of characteristic zero, the Mackey irreducibility criterion
applies to a nontrivial `χ` because its inertia group is minimal. Induction from a subgroup of
index two doubles the dimension, so the result is a **two-dimensional irreducible
representation** of `Equiv.Perm α`.
That dimension count needs nothing new: `TauCeti.finrank_indFDRep_ofLinearCharacter` and
`alternatingGroup.index_eq_two` give it in one step wherever it is wanted.

For `Nat.card α = 4` this is the `A₄ ◁ S₄` case, and it is not vacuous:
`TauCeti.exists_monoidHom_alternatingGroup_ne_one` produces a nontrivial linear character of `A₄`
from the identification of its commutator subgroup with the Klein four subgroup. The `example`
closing the file records that case: over an algebraically closed field of characteristic zero, `S₄`
has a two-dimensional irreducible representation induced from `A₄`.

That the nontrivial linear characters of `A₄` are *exactly* `χ` and `χ⁻¹`, and so form a single
`S₄`-orbit rather than merely a pair inside one, is the character count
`TauCeti.card_monoidHom_alternatingGroup` and its consequence
`TauCeti.exists_comp_conjNormal_alternatingGroup_eq`, proved with the rest of the group theory in
`TauCeti.GroupTheory.Perm.AlternatingCharacter`. One further fact about the pair `A₄ ◁ S₄` lies
outside the scope of this file: that the three-dimensional irreducible of `A₄` is `S₄`-fixed, the
case of the Clifford correspondence complementary to the one treated here.

## Main statements

* `MonoidHom.nonempty_iso_indFDRep_ofLinearCharacter_alternatingGroup_inv` and
  `MonoidHom.character_indFDRep_ofLinearCharacter_alternatingGroup_inv`: inverse linear
  characters induce isomorphic representations, hence equal characters.
* `TauCeti.inertia_ofLinearCharacter_alternatingGroup`: **the inertia group of a nontrivial linear
  character of the alternating group is the alternating group.**
* `TauCeti.simple_indFDRep_ofLinearCharacter_alternatingGroup`: **a nontrivial linear character of
  the alternating group induces irreducibly** to the symmetric group.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Chapter 8.
-/

public section

open CategoryTheory

universe u v

namespace MonoidHom

open TauCeti

variable {k : Type u} {α : Type v} [Field k] [DecidableEq α] [Fintype α]

/-- Inverse linear characters of the alternating group induce isomorphic representations
of the symmetric group over every field. -/
theorem nonempty_iso_indFDRep_ofLinearCharacter_alternatingGroup_inv
    (χ : alternatingGroup α →* kˣ) :
    Nonempty (indFDRep (FDRep.ofLinearCharacter χ⁻¹) ≅
      indFDRep (FDRep.ofLinearCharacter χ)) := by
  rcases subsingleton_or_nontrivial α with hα | hα
  · rw [Subsingleton.elim χ⁻¹ χ]
    exact ⟨Iso.refl _⟩
  obtain ⟨s, hs, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp
    (alternatingGroup.index_eq_two (α := α))
  have h := nonempty_iso_indFDRep_conjNormalFDRep s⁻¹ (FDRep.ofLinearCharacter χ)
  rwa [conjNormalFDRep_ofLinearCharacter, inv_inv, MulEquiv.toMonoidHom_eq_coe,
    χ.comp_conjNormal_alternatingGroup_eq_inv hs] at h

/-- Inducing inverse linear characters of the alternating group gives the same character
on the entire symmetric group. -/
@[simp]
theorem character_indFDRep_ofLinearCharacter_alternatingGroup_inv
    (χ : alternatingGroup α →* kˣ) :
    (indFDRep (FDRep.ofLinearCharacter χ⁻¹)).character =
      (indFDRep (FDRep.ofLinearCharacter χ)).character :=
  χ.nonempty_iso_indFDRep_ofLinearCharacter_alternatingGroup_inv.elim FDRep.char_iso

end MonoidHom

namespace TauCeti

section Inertia

variable {α k : Type u} [DecidableEq α] [Fintype α] [CommRing k]

/-- **The inertia group of a nontrivial linear character of the alternating group is the
alternating group itself**, the smallest value Clifford theory allows. This is the hypothesis the
Mackey irreducibility criterion for an induced linear character asks for. -/
theorem inertia_ofLinearCharacter_alternatingGroup {χ : alternatingGroup α →* kˣ} (hχ : χ ≠ 1) :
    inertia (FDRep.ofLinearCharacter (k := k) χ) = alternatingGroup α := by
  refine le_antisymm (fun g hg => ?_) (le_inertia _)
  by_contra hgnot
  rw [mem_inertia_iff, nonempty_iso_conjNormalFDRep_ofLinearCharacter_iff] at hg
  obtain ⟨x, hx⟩ :=
    χ.exists_map_conjNormal_alternatingGroup_ne hχ
      (s := g⁻¹) fun hmem => hgnot (by simpa using inv_mem hmem)
  exact hx (hg x)

end Inertia

section Irreducible

variable {α k : Type u} [DecidableEq α] [Fintype α] [Field k] [IsAlgClosed k] [CharZero k]

/-- **A nontrivial linear character of the alternating group induces irreducibly to the symmetric
group.** What it induces to is two-dimensional, by `TauCeti.finrank_indFDRep_ofLinearCharacter` and
`alternatingGroup.index_eq_two`, so this exhibits a two-dimensional irreducible representation of
the symmetric group. -/
theorem simple_indFDRep_ofLinearCharacter_alternatingGroup {χ : alternatingGroup α →* kˣ}
    (hχ : χ ≠ 1) : Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) :=
  (simple_indFDRep_ofLinearCharacter_iff χ).mpr fun _ hs =>
    χ.exists_map_conjNormal_alternatingGroup_ne hχ hs

/- The `A₄ ◁ S₄` case, recorded without claiming a name for it: over an algebraically closed field
of characteristic zero `A₄` has a nontrivial linear character, its inertia group in `S₄` is `A₄`,
and what it induces to is the two-dimensional irreducible representation of `S₄`. The conjuncts
are `inertia_ofLinearCharacter_alternatingGroup` and
`simple_indFDRep_ofLinearCharacter_alternatingGroup`, applied to a character supplied by
`exists_monoidHom_alternatingGroup_ne_one`, together with `finrank_indFDRep_ofLinearCharacter` and
`alternatingGroup.index_eq_two`. -/
example (hα : Nat.card α = 4) :
    ∃ χ : alternatingGroup α →* kˣ,
      inertia (FDRep.ofLinearCharacter (k := k) χ) = alternatingGroup α ∧
        Simple (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ∧
        Module.finrank k (indFDRep (FDRep.ofLinearCharacter (k := k) χ)) = 2 := by
  have hnt : Nontrivial α := by
    rw [← Finite.one_lt_card_iff_nontrivial, hα]
    norm_num
  have _ : NeZero ((Monoid.exponent (Group.Abelianization (alternatingGroup α)) : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := exists_monoidHom_alternatingGroup_ne_one (α := α) k hα
  refine ⟨χ, inertia_ofLinearCharacter_alternatingGroup hχ,
    simple_indFDRep_ofLinearCharacter_alternatingGroup hχ, ?_⟩
  rw [finrank_indFDRep_ofLinearCharacter, alternatingGroup.index_eq_two]

end Irreducible

end TauCeti

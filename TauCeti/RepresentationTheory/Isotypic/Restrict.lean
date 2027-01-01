/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GFinite
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimplicity of the restriction to a factor

Let `φ : H →* G` be a homomorphism of monoids such that every element of `G` is the product of an
element which commutes with the image of `φ` and of an element of this image. An example is the
inclusion of a factor in a product of monoids (`Pi.exists_eq_mul_mulSingle`). The restriction along
`φ` of an irreducible representation of `G` is isotypic as soon as it contains an irreducible
representation (`Representation.isotypicComponent_comp_eq_top`). Here this is applied to
representations which are locally finite under `H`: their restriction is semisimple if they are.

## Main statements

* `Representation.IsIrreducible.exists_isotypicComponent_comp_eq_top`: the restriction of an
  irreducible representation is isotypic, if some nonzero vector is finite under `H`.
* `Representation.isSemisimpleRepresentation_comp_of_forall_isGFinite`: restriction preserves
  semisimplicity of representations which are locally finite under `H`.
-/

public section

namespace Representation

variable {k G H V : Type*} [Monoid G] [Monoid H] [Field k] [AddCommGroup V] [Module k V]
  {τ : Representation k G V} {φ : H →* G}

/-- Let `φ : H →* G` be such that every element of `G` is the product of an element commuting with
the image of `φ` and of an element of this image. The restriction of an irreducible representation
along `φ` is isotypic, if some nonzero vector is finite under `H`. -/
theorem IsIrreducible.exists_isotypicComponent_comp_eq_top (hτ : τ.IsIrreducible)
    (hφ : ∀ x, ∃ y h, x = y * φ h ∧ ∀ h', Commute y (φ h')) {v : V}
    (hv : IsGFinite (τ.comp φ) v) (hv0 : v ≠ 0) :
    ∃ U : Subrepresentation (τ.comp φ), U.toRepresentation.IsIrreducible ∧
      isotypicComponent (τ.comp φ) U.toRepresentation = ⊤ := by
  obtain ⟨U, -, hU⟩ := exists_isIrreducible_subrepresentation_of_isGFinite hv hv0
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  exact ⟨U, hU, isotypicComponent_comp_eq_top hφ (f := U.subtype) fun h ↦ hu <|
    U.subtype_injective (by simp [h])⟩

/-- **Restriction to a factor preserves semisimplicity.** Let `φ : H →* G` be such that every
element of `G` is the product of an element commuting with the image of `φ` and of an element of
this image. The restriction along `φ` of a semisimple representation is semisimple, if it is locally
finite. -/
theorem isSemisimpleRepresentation_comp_of_forall_isGFinite [τ.IsSemisimpleRepresentation]
    (hφ : ∀ x, ∃ y h, x = y * φ h ∧ ∀ h', Commute y (φ h'))
    (hfin : ∀ v, IsGFinite (τ.comp φ) v) : IsSemisimpleRepresentation (τ.comp φ) := by
  refine isSemisimpleRepresentation_of_iSup_eq_top
    (σ := fun S : {S : Subrepresentation τ // IsAtom S} ↦ S.val.res φ)
    (fun S ↦ ?_) (isSemisimpleRepresentation_iff_iSup_atoms_eq_top.1 ‹_›)
  have hS := isIrreducible_toRepresentation_of_isAtom S.property
  have := hS.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : S.val.toSubmodule)
  obtain ⟨U, _, hU⟩ := hS.exists_isotypicComponent_comp_eq_top hφ
    (((S.val.res _).isGFinite_toRepresentation_iff v).2 (hfin v)) hv
  exact (isotypicComponent_eq_top_iff.1 hU).1

end Representation

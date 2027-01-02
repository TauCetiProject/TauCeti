/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Projection
public import TauCeti.RepresentationTheory.Induction.Restriction

/-!
# Induction, restriction and twisting by a linear character

For a group homomorphism `φ : G →* H`, a linear character `χ : H →* kˣ` and a representation `ρ`
of `G`, inducing the twist of `ρ` by the restriction `χ ∘ φ` is the same as twisting the induced
representation by `χ`:

`Ind_φ (χ ∘ φ ⊗ ρ) ≃ χ ⊗ Ind_φ ρ`.

This is the projection formula `TauCeti.indProjectionEquiv` applied to the one-dimensional
representation of `χ`, with both lines absorbed by
`Representation.tprodOfLinearCharacterEquivCharTwist`. The first absorption happens inside the
induced representation, through `Representation.Equiv.ind`.

Restricting a twist to a subgroup of the character's kernel gives the original restriction.
For `FDRep` over a commutative ring, the identity on carriers realizes the action equality
`Representation.charTwist_comp_subtype_of_le_ker` as an isomorphism.

## Main definitions

* `TauCeti.indCharTwistEquiv`: **`Ind_φ (charTwist (χ ∘ φ) ρ) ≃ charTwist χ (Ind_φ ρ)`**.
* `FDRep.resCharTwistIsoOfLeKer`: the restriction isomorphism for `U ≤ χ.ker`.

## Main statements

* `TauCeti.indCharTwistEquiv_mk`, `TauCeti.indCharTwistEquiv_symm_mk`: the twist comparison sends
  `⟦h ⊗ₜ a⟧` to `χ(h)⁻¹ ⟦h ⊗ₜ a⟧`, and its inverse sends it to `χ(h) ⟦h ⊗ₜ a⟧`.
* `FDRep.resCharTwistIsoOfLeKer_hom_apply`, `FDRep.resCharTwistIsoOfLeKer_inv_apply`: both
  directions of the restriction isomorphism fix every vector.

## Implementation notes

As in `TauCeti/RepresentationTheory/Induction/Projection.lean`, the generator lemmas are stated
with the reducible abbreviation `Representation.IndV.mk`, which `simp` unfolds, so they are not
`simp` lemmas and are applied by `rw`.
-/

public section

open TensorProduct Representation

namespace TauCeti

variable {k G H A : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H)
  [AddCommGroup A] [Module k A] (χ : H →* kˣ) (ρ : Representation k G A)

/-- **Induction commutes with twisting by a linear character**: inducing the twist of `ρ` by the
restriction `χ ∘ φ` gives the twist of the induced representation by `χ`. It is the projection
formula `TauCeti.indProjectionEquiv` for the line of `χ`, with the line absorbed on both sides by
`Representation.tprodOfLinearCharacterEquivCharTwist`, and sends `⟦h ⊗ₜ a⟧` to
`χ(h)⁻¹ ⟦h ⊗ₜ a⟧` (`TauCeti.indCharTwistEquiv_mk`). -/
noncomputable def indCharTwistEquiv :
    (ind φ (charTwist (χ.comp φ) ρ)).Equiv (charTwist χ (ind φ ρ)) :=
  ((((tprodOfLinearCharacterEquivCharTwist (χ.comp φ) ρ).symm.trans
      -- the restricted line produced by the projection formula is the line of `χ ∘ φ`
      (.mk (LinearEquiv.refl k _) fun _ => by rw [ofLinearCharacter_comp]; rfl :
        (ρ.tprod (ofLinearCharacter (χ.comp φ))).Equiv (ρ.tprod ((ofLinearCharacter χ).comp φ))))
      |>.ind φ).trans (indProjectionEquiv φ ρ (ofLinearCharacter χ))).trans
    (tprodOfLinearCharacterEquivCharTwist χ (ind φ ρ))

/-- The twist comparison on generators: `⟦h ⊗ₜ a⟧ ↦ χ(h)⁻¹ ⟦h ⊗ₜ a⟧`. The factor `χ(h)⁻¹` is the
twist of the coefficient `a` that the projection formula moves out of the induced
representation. -/
theorem indCharTwistEquiv_mk (h : H) (a : A) :
    indCharTwistEquiv φ χ ρ (IndV.mk φ _ h a) = ((χ h⁻¹ : kˣ) : k) • IndV.mk φ ρ h a := by
  rw [indCharTwistEquiv, Representation.Equiv.trans_apply, Representation.Equiv.trans_apply,
    Representation.Equiv.ind_mk, Representation.Equiv.trans_apply,
    tprodOfLinearCharacterEquivCharTwist_symm_apply, Representation.Equiv.mk_apply,
    LinearEquiv.refl_apply, indProjectionEquiv_apply, indProjectionHom_apply_mk,
    tprodOfLinearCharacterEquivCharTwist_tmul, ofLinearCharacter_apply, mul_one]

/-- The inverse twist comparison on generators: `⟦h ⊗ₜ a⟧ ↦ χ(h) ⟦h ⊗ₜ a⟧`. -/
theorem indCharTwistEquiv_symm_mk (h : H) (a : A) :
    (indCharTwistEquiv φ χ ρ).symm (IndV.mk φ ρ h a) = ((χ h : kˣ) : k) • IndV.mk φ _ h a := by
  rw [← (indCharTwistEquiv φ χ ρ).symm_apply_apply (((χ h : kˣ) : k) • IndV.mk φ _ h a),
    map_smul, indCharTwistEquiv_mk, smul_smul, map_inv, Units.mul_inv, one_smul]

end TauCeti

namespace FDRep

open CategoryTheory

universe u v

variable {k : Type u} {G : Type v} [Group G] [CommRing k]
  (B : FDRep k G) (χ : G →* kˣ) {U : Subgroup G}

/-- On any subgroup of the kernel of a linear character, the identity on carriers identifies
the restriction of the twist with the original restriction. -/
noncomputable def resCharTwistIsoOfLeKer (hU : U ≤ χ.ker) :
    U.resFDRep (FDRep.of (charTwist χ B.ρ)) ≅ U.resFDRep B := by
  refine Action.mkIso (Iso.refl _) fun g => ?_
  ext x
  -- Both restricted actions are precomposed with `U.subtype`, on the same carrier.
  exact LinearMap.congr_fun (DFunLike.congr_fun (charTwist_comp_subtype_of_le_ker χ B.ρ hU) g) x

/-- The restriction isomorphism for a character twist is the identity on elements. -/
@[simp]
theorem resCharTwistIsoOfLeKer_hom_apply (hU : U ≤ χ.ker) (x : B) :
    ((resCharTwistIsoOfLeKer B χ hU).hom x : B) = x :=
  (rfl)

/-- The inverse restriction isomorphism for a character twist is the identity on elements. -/
@[simp]
theorem resCharTwistIsoOfLeKer_inv_apply (hU : U ≤ χ.ker) (x : B) :
    ((resCharTwistIsoOfLeKer B χ hU).inv x : B) = x :=
  (rfl)

end FDRep

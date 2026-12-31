/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Conjugate
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Conjugating a linear character of a normal subgroup

For a normal subgroup `N` of `G`, `TauCeti.conjNormalFDRep g` restricts along conjugation
by `g⁻¹`. By `FDRep.actionRes_obj_ofLinearCharacter`, the conjugate of the line of `χ`
is the line of `x ↦ χ (g⁻¹ x g)`. Thus `FDRep.nonempty_iso_ofLinearCharacter_iff` reduces
the computation of its inertia group to pointwise equality of characters, over any
commutative ring.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {N : Subgroup G} [N.Normal]

/-- **Conjugating a one-dimensional representation conjugates its linear character.**  Both sides
are the line `k` with `x : N` acting by the scalar `χ (g⁻¹ x g)`, so this is an equality of
objects of `FDRep k N`, not merely an isomorphism. -/
@[simp]
theorem conjNormalFDRep_ofLinearCharacter (g : G) (χ : N →* kˣ) :
    conjNormalFDRep g (FDRep.ofLinearCharacter χ) =
      FDRep.ofLinearCharacter (χ.comp (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom) :=
  FDRep.actionRes_obj_ofLinearCharacter _ _

/-- **A conjugate of a one-dimensional representation is isomorphic to it exactly when the
conjugated linear character is the same one.**  There is no room for anything but an equality of
scalars: a line is determined by the character it carries.

Not a `simp` lemma: with `conjNormalFDRep_ofLinearCharacter` tagged, `simp` already rewrites this
left-hand side to `χ.comp ↑(MulAut.conjNormal g)⁻¹ = χ` through
`FDRep.nonempty_iso_ofLinearCharacter_iff`, so tagging it too is a `simpNF` violation. This is the
pointwise spelling of that same condition. -/
theorem nonempty_iso_conjNormalFDRep_ofLinearCharacter_iff (g : G) (χ : N →* kˣ) :
    Nonempty (conjNormalFDRep g (FDRep.ofLinearCharacter (k := k) χ) ≅ FDRep.ofLinearCharacter χ) ↔
      ∀ x : N, χ (MulAut.conjNormal g⁻¹ x) = χ x := by
  rw [conjNormalFDRep_ofLinearCharacter, FDRep.nonempty_iso_ofLinearCharacter_iff]
  exact DFunLike.ext_iff

end TauCeti

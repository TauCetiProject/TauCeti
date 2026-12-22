/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.RepresentationTheory.Quotient
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Inverse pullback on additive characters

A group acting additively on `A` acts on `A →+ M` by inverse pullback, for any module `M`.
This is Mathlib's `DomMulAct` action composed with inversion into the opposite group.
For a normal subgroup, inverse conjugation gives such an action on its characters, and the
subgroup itself acts trivially. For a surjective homomorphism, this character action therefore
descends to the target on `MonoidHom.kerCharacters`. These constructions supply the higher Prym
actions
of Landesman–Litt, Notation 7.1.1 and §7.2.
-/

public section

namespace Representation

variable (R Γ A M : Type*) [Semiring R] [Group Γ] [AddMonoid A]
  [AddCommMonoid M] [Module R M] [DistribMulAction Γ A]

/-- The representation on additive maps given by inverse pullback of a domain action. -/
def inversePullback : Representation R Γ (A →+ M) :=
  (ofDistribMulAction R Γᵈᵐᵃ (A →+ M)).comp (MulEquiv.inv' Γ).toMonoidHom

/-- Inverse pullback evaluates a character at the inverse translate of its argument. -/
@[simp]
theorem inversePullback_apply (γ : Γ) (f : A →+ M) (a : A) :
    inversePullback R Γ A M γ f a = f (γ⁻¹ • a) := by
  -- Inversion into the opposite group is the domain-action tag of the inverse.
  exact DomMulAct.mk_smul_addMonoidHom_apply γ⁻¹ f a

variable {Γ} {K : Type*} [Monoid K]

/-- Inverse pullback along a homomorphism to automorphisms of a monoid,
with the character domain written additively. -/
def inversePullbackAdditive (ρ : Γ →* MulAut K) :
    Representation R Γ (Additive K →+ M) := by
  letI : MulDistribMulAction Γ K := MulDistribMulAction.compHom K ρ
  exact inversePullback R Γ (Additive K) M

/-- Evaluation of inverse pullback along a multiplicative automorphism action. -/
@[simp]
theorem inversePullbackAdditive_apply (ρ : Γ →* MulAut K) (γ : Γ)
    (f : Additive K →+ M) (a : Additive K) :
    inversePullbackAdditive R M ρ γ f a = f (Additive.ofMul (ρ γ⁻¹ a.toMul)) := by
  let : MulDistribMulAction Γ K := MulDistribMulAction.compHom K ρ
  -- The pulled-back action and the additive type tag evaluate to the automorphism action.
  exact inversePullback_apply R Γ (Additive K) M γ f a

end Representation

namespace Subgroup

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
  (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- Inverse conjugation by the ambient group on additive characters of a normal subgroup. -/
def characterConjugationRepresentation : Representation R G (Additive N →+ M) :=
  Representation.inversePullbackAdditive R M (MulAut.conjNormal (H := N))

/-- The conjugation action on characters evaluates at `x⁻¹ k x`. -/
@[simp]
theorem characterConjugationRepresentation_apply (x : G) (f : Additive N →+ M)
    (k : Additive N) :
    N.characterConjugationRepresentation R M x f k =
      f (Additive.ofMul (MulAut.conjNormal x⁻¹ k.toMul)) :=
  Representation.inversePullbackAdditive_apply R M _ x f k

/-- A normal subgroup acts trivially on its own characters with commutative additive target. -/
instance : Representation.IsTrivial
    ((N.characterConjugationRepresentation R M).comp N.subtype) where
  out x := by
    apply LinearMap.ext
    intro f
    apply AddMonoidHom.ext
    intro k
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply,
      characterConjugationRepresentation_apply]
    -- `toMultiplicativeRight` and `toAdd` transport character evaluation across the type tags.
    exact congrArg Multiplicative.toAdd
      (f.toMultiplicativeRight.map_conjNormal_val x⁻¹ k.toMul)

end Subgroup

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H] (φ : G →* H)

/-- The additive characters of the kernel, with values in a commutative additive monoid. -/
abbrev kerCharacters (M : Type*) [AddCommMonoid M] := Additive φ.ker →+ M

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- The descended character representation of a surjective quotient. -/
noncomputable def kerCharacterConjugationRepresentation (hφ : Function.Surjective φ) :
    Representation R H (φ.kerCharacters M) :=
  (φ.ker.characterConjugationRepresentation R M).ofSurjective φ hφ

/-- Evaluation on an image recovers the conjugation action. -/
@[simp]
theorem kerCharacterConjugationRepresentation_apply_image (hφ : Function.Surjective φ) (x : G) :
    φ.kerCharacterConjugationRepresentation R M hφ (φ x) =
      φ.ker.characterConjugationRepresentation R M x :=
  Representation.ofSurjective_apply _ φ hφ x

/-- Pulling the descended representation back along the quotient recovers conjugation. -/
@[simp]
theorem kerCharacterConjugationRepresentation_comp (hφ : Function.Surjective φ) :
    (φ.kerCharacterConjugationRepresentation R M hφ).comp φ =
      φ.ker.characterConjugationRepresentation R M :=
  Representation.ofSurjective_comp _ φ hφ

end MonoidHom

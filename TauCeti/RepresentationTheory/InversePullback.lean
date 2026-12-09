/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Inverse pullback on additive characters

A group acting additively on `A` acts on `A →+ M` by inverse pullback, for any module `M`.
This is Mathlib's `DomMulAct` action composed with inversion into the opposite group.
For a normal subgroup, inverse conjugation gives such an action on its characters, and the
subgroup itself acts trivially. These constructions supply the algebraic higher Prym actions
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
    inversePullback R Γ A M γ f a = f (γ⁻¹ • a) := (rfl)

variable {Γ} {K : Type*} [Monoid K]

/-- Inverse pullback along a homomorphism to automorphisms of a monoid,
with the character domain written additively. -/
def inversePullbackAdditive (ρ : Γ →* MulAut K) :
    Representation R Γ (Additive K →+ M) := by
  letI : DistribMulAction Γ (Additive K) :=
    { smul := fun γ a ↦ Additive.ofMul (ρ γ a.toMul)
      one_smul := fun a ↦ by
        -- Specify the transported action before simplifying the additive type tag.
        change Additive.ofMul (ρ 1 a.toMul) = a
        simp
      mul_smul := fun γ δ a ↦ by
        -- Both sides use the transported action on the additive type tag.
        change Additive.ofMul (ρ (γ * δ) a.toMul) = Additive.ofMul (ρ γ (ρ δ a.toMul))
        simp
      smul_zero := fun γ ↦ congrArg Additive.ofMul (map_one (ρ γ))
      smul_add := fun γ a b ↦ congrArg Additive.ofMul (map_mul (ρ γ) a.toMul b.toMul) }
  exact inversePullback R Γ (Additive K) M

/-- Evaluation of inverse pullback along a multiplicative automorphism action. -/
@[simp]
theorem inversePullbackAdditive_apply (ρ : Γ →* MulAut K) (γ : Γ)
    (f : Additive K →+ M) (a : Additive K) :
    inversePullbackAdditive R M ρ γ f a = f (Additive.ofMul (ρ γ⁻¹ a.toMul)) := (rfl)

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

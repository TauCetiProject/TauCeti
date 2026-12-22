/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Restriction along conjugate homomorphisms

Conjugating a homomorphism `f : G →* K` by an element of `K` replaces the restriction along `f` of
a representation `ρ` of `K` by an equivalent representation (`Representation.compConjEquiv`), so
it does not change whether the restriction is semisimple
(`MonoidHom.isSemisimpleRepresentation_comp_conj_iff`).

## Main declarations

* `Representation.compConjEquiv`: the equivalence given by the action of the conjugating element.
* `MonoidHom.isSemisimpleRepresentation_comp_conj_iff`: invariance of semisimplicity.
-/

public section

variable {k G K V : Type*} [CommRing k] [Monoid G] [Group K] [AddCommGroup V] [Module k V]

/-- The action of `c : K` is an equivalence from the restriction of `ρ` along `f : G →* K` to its
restriction along the conjugate homomorphism `x ↦ c * f x * c⁻¹`. -/
def Representation.compConjEquiv (ρ : Representation k K V) (f : G →* K) (c : K) :
    Representation.Equiv (ρ.comp f) (ρ.comp ((MulAut.conj c).toMonoidHom.comp f)) :=
  .mk (LinearMap.GeneralLinearGroup.generalLinearEquiv k V (ρ.asGroupHom c)) fun x ↦ by
    ext v
    simp [LinearMap.GeneralLinearGroup.generalLinearEquiv, Representation.asGroupHom_apply]

@[simp]
theorem Representation.compConjEquiv_apply (ρ : Representation k K V) (f : G →* K) (c : K)
    (v : V) : ρ.compConjEquiv f c v = ρ c v :=
  (rfl)

/-- **Conjugating a homomorphism preserves and reflects semisimplicity** of the restriction of a
representation along it. -/
theorem MonoidHom.isSemisimpleRepresentation_comp_conj_iff {k G K V : Type*} [Field k] [Monoid G]
    [Group K] [AddCommGroup V] [Module k V] (f : G →* K) (c : K) (ρ : Representation k K V) :
    Representation.IsSemisimpleRepresentation (ρ.comp ((MulAut.conj c).toMonoidHom.comp f)) ↔
      Representation.IsSemisimpleRepresentation (ρ.comp f) :=
  (ρ.compConjEquiv f c).isSemisimpleRepresentation_iff.symm

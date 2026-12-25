/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.FiniteIndex

/-!
# Coordinates on right-coset sections

The coinduced representation can be evaluated on any right-coset section.
Changing the section acts diagonally by the subgroup representation.
-/

public section

namespace Representation

variable {G : Type*} [Group G] {H : Subgroup G}

variable {s t : Quotient (QuotientGroup.rightRel H) → G}

/-- The subgroup element carrying the second representative to the first. -/
def sectionChangeFactor
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H)))
    (q : Quotient (QuotientGroup.rightRel H)) : H :=
  ⟨s q * (t q)⁻¹, QuotientGroup.rightRel_apply.mp
    (Quotient.exact ((ht q).trans (hs q).symm))⟩

/-- The subgroup factor is the product of the first representative and the inverse of the second. -/
theorem sectionChangeFactor_coe
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H)))
    (q : Quotient (QuotientGroup.rightRel H)) :
    (sectionChangeFactor hs ht q : G) = s q * (t q)⁻¹ := by
  rfl

/-- Left multiplication by the section-change factor sends the second representative
to the first. -/
theorem sectionChangeFactor_mul
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H)))
    (q : Quotient (QuotientGroup.rightRel H)) :
    (sectionChangeFactor hs ht q : G) * t q = s q := by
  rw [sectionChangeFactor_coe, inv_mul_cancel_right]

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- Changing the right-coset section acts by one coefficient map in each coordinate. -/
def sectionCoordinateIntertwiner (σ : _root_.Representation K H V)
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H))) :
    (Quotient (QuotientGroup.rightRel H) → V) ≃ₗ[K]
      (Quotient (QuotientGroup.rightRel H) → V) :=
  LinearEquiv.piCongrRight fun q ↦
    LinearMap.GeneralLinearGroup.toLinearEquiv (σ.toHomUnits (sectionChangeFactor hs ht q))

/-- The section-change equivalence acts pointwise by the subgroup representation. -/
theorem sectionCoordinateIntertwiner_apply (σ : _root_.Representation K H V)
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H)))
    (y : Quotient (QuotientGroup.rightRel H) → V) (q : Quotient (QuotientGroup.rightRel H)) :
    sectionCoordinateIntertwiner σ hs ht y q = σ (sectionChangeFactor hs ht q) (y q) := by
  rw [sectionCoordinateIntertwiner, LinearEquiv.piCongrRight_apply,
    LinearMap.GeneralLinearGroup.coe_toLinearEquiv, MonoidHom.coe_toHomUnits]

/-- Evaluation of coinduced vectors on a set of right-coset representatives. -/
def coinducedSectionCoordinates (σ : _root_.Representation K H V)
    (s : Quotient (QuotientGroup.rightRel H) → G) :
    _root_.Representation.coindV H.subtype σ →ₗ[K] (Quotient (QuotientGroup.rightRel H) → V) :=
  LinearMap.pi fun q ↦
    (LinearMap.proj (s q)).comp (_root_.Representation.coindV H.subtype σ).subtype

/-- Evaluating in section coordinates takes the value at the selected representative. -/
theorem coinducedSectionCoordinates_apply (σ : _root_.Representation K H V)
    (s : Quotient (QuotientGroup.rightRel H) → G) (x : _root_.Representation.coindV H.subtype σ)
    (q : Quotient (QuotientGroup.rightRel H)) :
    coinducedSectionCoordinates σ s x q = (x : G → V) (s q) := by
  rfl

/-- The diagonal section-change equivalence transports the coinduced coordinates. -/
theorem sectionCoordinateIntertwiner_coinduced (σ : _root_.Representation K H V)
    (hs : Function.RightInverse s (Quotient.mk (QuotientGroup.rightRel H)))
    (ht : Function.RightInverse t (Quotient.mk (QuotientGroup.rightRel H)))
    (x : _root_.Representation.coindV H.subtype σ) :
    sectionCoordinateIntertwiner σ hs ht (coinducedSectionCoordinates σ t x) =
      coinducedSectionCoordinates σ s x := by
  funext q
  rw [sectionCoordinateIntertwiner_apply, coinducedSectionCoordinates_apply,
    coinducedSectionCoordinates_apply]
  conv_rhs => rw [← sectionChangeFactor_mul hs ht q]
  exact (x.property (sectionChangeFactor hs ht q) (t q)).symm

end Representation

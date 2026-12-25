/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.GroupTheory.Coset.Card

/-!
# Coordinates on right-coset sections

The coinduced representation can be evaluated on any right-coset section.
Changing the section acts diagonally by the subgroup representation.
-/

public section

namespace TauCeti

/-- The right cosets of a finite-index subgroup form a finite index set. -/
noncomputable instance (priority := 100) rightCosetFintype {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] : Fintype (Quotient (QuotientGroup.rightRel H)) := by
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  exact QuotientGroup.fintypeQuotientRightRel

end TauCeti

namespace Representation

variable {G : Type*} [Group G] {H : Subgroup G}

/-- A function selects one representative of each right coset. -/
def IsRightCosetSection (H : Subgroup G) (s : Quotient (QuotientGroup.rightRel H) → G) : Prop :=
  ∀ q, Quotient.mk (QuotientGroup.rightRel H) (s q) = q

/-- The class of each selected representative is its original right coset. -/
theorem IsRightCosetSection.class_eq
    {s : Quotient (QuotientGroup.rightRel H) → G} (hs : IsRightCosetSection H s)
    (q : Quotient (QuotientGroup.rightRel H)) :
    Quotient.mk (QuotientGroup.rightRel H) (s q) = q :=
  hs q

variable {s t : Quotient (QuotientGroup.rightRel H) → G}

/-- The subgroup element carrying the second representative to the first. -/
def sectionChangeFactor (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (q : Quotient (QuotientGroup.rightRel H)) : H :=
  ⟨s q * (t q)⁻¹, QuotientGroup.rightRel_apply.mp
    (Quotient.exact ((ht.class_eq q).trans (hs.class_eq q).symm))⟩

/-- The subgroup factor is the product of the first representative and the inverse of the second. -/
theorem sectionChangeFactor_coe (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (q : Quotient (QuotientGroup.rightRel H)) :
    (sectionChangeFactor hs ht q : G) = s q * (t q)⁻¹ := by
  rfl

/-- Left multiplication by the section-change factor sends the second representative
to the first. -/
theorem sectionChangeFactor_mul (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (q : Quotient (QuotientGroup.rightRel H)) :
    (sectionChangeFactor hs ht q : G) * t q = s q := by
  rw [sectionChangeFactor_coe, inv_mul_cancel_right]

private theorem sectionChangeFactor_mul_swap (hs : IsRightCosetSection H s)
    (ht : IsRightCosetSection H t) (q : Quotient (QuotientGroup.rightRel H)) :
    sectionChangeFactor ht hs q * sectionChangeFactor hs ht q = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_one, sectionChangeFactor_coe]
  rw [← mul_assoc, inv_mul_cancel_right, mul_inv_cancel]

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

private theorem sectionChangeFactor_action_swap (σ : _root_.Representation K H V)
    (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (q : Quotient (QuotientGroup.rightRel H)) (v : V) :
    σ (sectionChangeFactor ht hs q) (σ (sectionChangeFactor hs ht q) v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, sectionChangeFactor_mul_swap, map_one, one_apply_eq_self]

/-- Changing the right-coset section acts by one coefficient map in each coordinate. -/
def sectionCoordinateIntertwiner (σ : _root_.Representation K H V)
    (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t) :
    (Quotient (QuotientGroup.rightRel H) → V) ≃ₗ[K]
      (Quotient (QuotientGroup.rightRel H) → V) where
  toFun y q := σ (sectionChangeFactor hs ht q) (y q)
  invFun y q := σ (sectionChangeFactor ht hs q) (y q)
  map_add' y z := funext fun q ↦ (σ (sectionChangeFactor hs ht q)).map_add (y q) (z q)
  map_smul' c y := funext fun q ↦ (σ (sectionChangeFactor hs ht q)).map_smul c (y q)
  left_inv y := funext fun q ↦ sectionChangeFactor_action_swap σ hs ht q (y q)
  right_inv y := funext fun q ↦ sectionChangeFactor_action_swap σ ht hs q (y q)

/-- The section-change equivalence acts pointwise by the subgroup representation. -/
theorem sectionCoordinateIntertwiner_apply (σ : _root_.Representation K H V)
    (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (y : Quotient (QuotientGroup.rightRel H) → V) (q : Quotient (QuotientGroup.rightRel H)) :
    sectionCoordinateIntertwiner σ hs ht y q = σ (sectionChangeFactor hs ht q) (y q) := by
  rfl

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
    (hs : IsRightCosetSection H s) (ht : IsRightCosetSection H t)
    (x : _root_.Representation.coindV H.subtype σ) :
    sectionCoordinateIntertwiner σ hs ht (coinducedSectionCoordinates σ t x) =
      coinducedSectionCoordinates σ s x := by
  funext q
  rw [sectionCoordinateIntertwiner_apply, coinducedSectionCoordinates_apply,
    coinducedSectionCoordinates_apply]
  conv_rhs => rw [← sectionChangeFactor_mul hs ht q]
  exact (x.property (sectionChangeFactor hs ht q) (t q)).symm

end Representation

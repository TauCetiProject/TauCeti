/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.CharacterAnnihilator
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Character pairings and groups of invertible pro-order

Let `X` and `Y` be commutative topological groups paired by `(x, y) ↦ ψ (L x y)`, where `ψ` is a
character with values in the units of a commutative ring `A`, and suppose that the pairing has
enough character-reflexive subgroups. Then the characters `x ↦ ψ (L x y)` are smooth. If moreover
distinct values of `ψ` differ by units of `A`, then every compact subgroup of `X` has invertible
pro-order in `A`.

The second statement follows from `LinearMap.isUnit_card_quotient_of_forall_notMem`, since the
points of sufficiently many finite quotients are separated by the characters.

## Main results

* `LinearMap.HasCharacterReflexiveSubgroups.isSmoothCharacter_pairingChar`: the characters
  `x ↦ ψ (L x y)` are smooth.
* `LinearMap.HasCharacterReflexiveSubgroups.hasUnitProOrder`: compact subgroups of `X` have
  invertible pro-order in `A`.
-/

public section

open Multiplicative TauCeti

namespace LinearMap

variable {R X Y : Type*} [CommSemiring R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y] {L : X →ₗ[R] Y →ₗ[R] R}

/-- The characters attached to a pairing with enough character-reflexive subgroups are smooth. -/
theorem HasCharacterReflexiveSubgroups.isSmoothCharacter_pairingChar [TopologicalSpace X]
    [SeparatelyContinuousAdd X] [TopologicalSpace Y] {A : Type*} [Monoid A] {ψ : AddChar R Aˣ}
    (hL : L.HasCharacterReflexiveSubgroups ψ) (y : Y) :
    IsSmoothCharacter (L.pairingChar ψ y) := by
  obtain ⟨C, hC, hy⟩ := hL.exists_subset_characterAnnihilator_of_isCompact
    (isCompact_singleton (x := y))
  exact isSmoothCharacter_iff.2 <| Subgroup.isOpen_mono (H₁ := C.toSubgroup)
    (fun _ hx ↦ MonoidHom.mem_ker.2 <| (L.pairingChar_apply ψ y _).trans <|
      AddSubgroup.mem_characterAnnihilator.1 (hy rfl) _ ((Multiplicative.mem_toSubgroup _ _).1 hx))
    hC.isOpen

/-- If a pairing has enough character-reflexive subgroups and distinct values of `ψ` differ by units
of `A`, then every compact subgroup of `X` has invertible pro-order in `A`. -/
theorem HasCharacterReflexiveSubgroups.hasUnitProOrder [TopologicalSpace X]
    [IsTopologicalAddGroup X] [TopologicalSpace Y] {A : Type*} [CommRing A] {ψ : AddChar R Aˣ}
    (hL : L.HasCharacterReflexiveSubgroups ψ) (hψ : ∀ r, ψ r ≠ 1 → IsUnit ((ψ r : A) - 1))
    {C : AddSubgroup X} (hC : IsCompact (C : Set X)) : HasUnitProOrder A C.toSubgroup := by
  refine hasUnitProOrder_iff.2 fun N ↦ ?_
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 N.toOpenSubgroup.isOpen
  have h1 : ofAdd 0 ∈ O := by
    have : (1 : C.toSubgroup) ∈ Subtype.val ⁻¹' O := hON ▸ N.toSubgroup.one_mem
    rwa [Set.mem_preimage, OneMemClass.coe_one, ← ofAdd_zero] at this
  obtain ⟨U, hU, hUO⟩ := hL.exists_subset_of_mem_nhds
    ((hO.preimage continuous_ofAdd).mem_nhds h1)
  have := Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact (U := C.toSubgroup)
    (U' := U.toSubgroup) hU.isOpen hC
  have hUN : U.toSubgroup.subgroupOf C.toSubgroup ≤ N.toSubgroup := fun x hx ↦
    hON.subset (hUO ((Multiplicative.mem_toSubgroup _ _).1 (Subgroup.mem_subgroupOf.1 hx)))
  rw [← Subgroup.index_eq_card]
  refine IsUnit.natCast_of_dvd ?_ (Subgroup.index_dvd_of_le hUN)
  rw [Subgroup.index_eq_card]
  refine isUnit_card_quotient_of_forall_notMem (L := L) hψ fun x _ hx ↦ ?_
  rw [hU.mem_iff] at hx
  push Not at hx
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hxy, AddSubgroup.mem_characterAnnihilator.1 hy⟩

end LinearMap

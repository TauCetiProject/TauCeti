/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.RingTheory.Ideal.Quotient.Submonoid
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Localization along a closed subset after inverting denominators

For a submonoid `S` and an ideal `I`, localizing at `S.addIdeal I` simultaneously inverts
`S` and puts the extension of `I` in the Jacobson radical. The usual localization lift
therefore only needs unit witnesses on `S` when mapping to a ring with this radical condition.

`Submonoid.isLocalization_unitsMod_of_addIdeal` identifies the same algebra as the
localization of `S⁻¹R` at all elements invertible modulo the extension of `I`.
-/

public section

namespace RingHom

variable {R B : Type*} [Ring R] [Ring B] {S : Submonoid R} {I : Ideal R} [I.IsTwoSided]

/-- A map inverting `S` also inverts every element congruent to a member of `S` modulo
an ideal whose image lies in the Jacobson radical. -/
theorem isUnit_of_mem_addIdeal (f : R →+* B) (hI : I.map f ≤ Ring.jacobson B)
    (hS : ∀ s : S, IsUnit (f s)) (x : S.addIdeal I) : IsUnit (f x) := by
  obtain ⟨s, hs, hx⟩ := Submonoid.mem_addIdeal.mp x.property
  have hj := hI (Ideal.mem_map_of_mem f hx)
  rw [map_sub] at hj
  simpa only [add_sub_cancel] using
    (TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hj).mpr (hS ⟨s, hs⟩)

end RingHom

namespace Submonoid

open IsLocalization

variable {R : Type*} [CommRing R] {S : Submonoid R} {I : Ideal R}

variable (S I) (B : Type*) [CommRing B] [Algebra R B] [IsLocalization (S.addIdeal I) B]

include S in
/-- Localizing at `S + I` places the extended ideal in the Jacobson radical. -/
theorem map_le_jacobson_of_addIdeal : I.map (algebraMap R B) ≤ Ring.jacobson B := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦
    Ideal.mem_comap.mpr <| Ring.mem_jacobson_iff.mpr fun y ↦ ?_
  obtain ⟨⟨a, s⟩, hs⟩ := surj (S.addIdeal I) y
  dsimp only at hs
  have hm : x * a + s.val ∈ S.addIdeal I := by
    apply (Submonoid.addIdeal_addIdeal S I).le
    exact Submonoid.mem_addIdeal.mpr ⟨s, s.property, by
      rw [add_sub_cancel_right]; exact I.mul_mem_right a hx⟩
  apply isUnit_of_mul_isUnit_left (y := algebraMap R B s)
  rw [add_mul, one_mul, mul_assoc, hs, ← map_mul, ← map_add]
  exact map_units B (⟨_, hm⟩ : S.addIdeal I)

variable {I} in
include S in
/-- In particular, if `I` contains an integer `p`, then `p` belongs to the Jacobson radical
after localization along `V(I)`. -/
theorem natCast_mem_jacobson_of_addIdeal {p : ℕ} (hI : (p : R) ∈ I) :
    (p : B) ∈ Ring.jacobson B := by
  rw [← map_natCast (algebraMap R B)]
  exact map_le_jacobson_of_addIdeal S I B (Ideal.mem_map_of_mem _ hI)

/-- After first inverting `S`, the remaining localization inverts precisely the elements
that are units modulo the extended ideal. -/
theorem isLocalization_unitsMod_of_addIdeal (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization S A] [Algebra A B] [IsScalarTower R A B] :
    IsLocalization ((IsUnit.submonoid (A ⧸ I.map (algebraMap R A))).comap
      (Ideal.Quotient.mk (I.map (algebraMap R A)))) B := by
  have := isLocalization_of_submonoid_le A B S _ (S.le_addIdeal I)
  apply IsLocalization.of_le ((S.addIdeal I).map (algebraMap R A))
  · let J := I.map (algebraMap R A)
    rintro _ ⟨x, hx, rfl⟩
    rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    refine ((Ideal.Quotient.mk J).comp (algebraMap R A)).isUnit_of_mem_addIdeal
      (I := I) (S := S) ?_ (fun s ↦ (map_units A s).map (Ideal.Quotient.mk J)) ⟨x, hx⟩
    rw [← Ideal.map_map, Ideal.map_quotient_self]
    exact bot_le
  · intro x hx
    rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff] at hx
    have hJK : (I.map (algebraMap R A)).map (algebraMap A B) ≤ I.map (algebraMap R B) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    let := isLocalHom_of_le_jacobson (map_le_jacobson_of_addIdeal S I B)
    apply isUnit_of_map_unit (Ideal.Quotient.mk (I.map (algebraMap R B)))
    simpa only [Ideal.quotientMap_mk] using
      hx.map (Ideal.quotientMap _ (algebraMap A B) (Ideal.map_le_iff_le_comap.mp hJK))

end Submonoid

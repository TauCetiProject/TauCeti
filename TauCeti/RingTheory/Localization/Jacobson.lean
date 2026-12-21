/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Localization along a closed subset after inverting denominators

For a submonoid `S` and an ideal `I`, localizing at `S.addIdeal I` simultaneously inverts
`S` and puts the extension of `I` in the Jacobson radical. The usual localization lift
therefore only needs unit witnesses on `S` when mapping to a ring with this radical condition.

`IsLocalization.isLocalization_unitsMod_of_addIdeal` identifies the same algebra as the
localization of `S⁻¹R` at all elements invertible modulo the extension of `I`.
-/

public section

variable {R : Type*} [CommRing R] {S : Submonoid R} {I : Ideal R}

namespace Submonoid

/-- The submonoid of elements congruent modulo `I` to an element of `S`. -/
def addIdeal (S : Submonoid R) (I : Ideal R) : Submonoid R :=
  (S.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I)

theorem mem_addIdeal {x : R} : x ∈ S.addIdeal I ↔ ∃ s ∈ S, x - s ∈ I := by
  simp only [addIdeal, mem_comap, mem_map, Ideal.Quotient.eq, sub_mem_comm_iff]

theorem le_addIdeal (S : Submonoid R) (I : Ideal R) : S ≤ S.addIdeal I :=
  S.le_comap_map

/-- Enlarging the original submonoid enlarges the denominators modulo `I`. -/
theorem addIdeal_mono {T : Submonoid R} (h : S ≤ T) : S.addIdeal I ≤ T.addIdeal I :=
  (gc_map_comap (Ideal.Quotient.mk I)).monotone_u
    ((gc_map_comap (Ideal.Quotient.mk I)).monotone_l h)

/-- Adding the ideal twice gives no new denominators. -/
@[simp]
theorem addIdeal_addIdeal (S : Submonoid R) (I : Ideal R) :
    (S.addIdeal I).addIdeal I = S.addIdeal I := by
  unfold addIdeal
  rw [map_comap_map]

end Submonoid

namespace RingHom

variable {B : Type*} [CommRing B]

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

namespace IsLocalization

variable (S I) (B : Type*) [CommRing B] [Algebra R B] [IsLocalization (S.addIdeal I) B]

include S in
/-- Localizing at `S + I` places the extended ideal in the Jacobson radical. -/
theorem map_le_jacobson_of_addIdeal : I.map (algebraMap R B) ≤ Ring.jacobson B := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ Ring.mem_jacobson_iff.mpr fun y ↦ ?_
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
  let J := I.map (algebraMap R A)
  let K := I.map (algebraMap R B)
  have := isLocalization_of_submonoid_le A B S _ (S.le_addIdeal I)
  apply of_le ((S.addIdeal I).map (algebraMap R A))
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := Submonoid.mem_addIdeal.mp hx
    have he : Ideal.Quotient.mk J (algebraMap R A x) =
        Ideal.Quotient.mk J (algebraMap R A s) :=
      Ideal.Quotient.eq.mpr (by rw [← map_sub]; exact Ideal.mem_map_of_mem _ hxs)
    have hu := (map_units A (⟨s, hs⟩ : S)).map (Ideal.Quotient.mk J)
    exact (he.symm ▸ hu : IsUnit (Ideal.Quotient.mk J (algebraMap R A x)))
  · intro x hx
    have hJK : J.map (algebraMap A B) ≤ K := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    let := isLocalHom_of_le_jacobson (map_le_jacobson_of_addIdeal S I B)
    apply isUnit_of_map_unit (Ideal.Quotient.mk K)
    have hu : IsUnit (Ideal.Quotient.mk J x) := hx
    simpa only [Ideal.quotientMap_mk] using
      hu.map (Ideal.quotientMap K (algebraMap A B) (Ideal.map_le_iff_le_comap.mp hJK))

end IsLocalization

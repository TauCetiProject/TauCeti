/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Isomorphisms of quotients through a faithfully flat map

Let `φ : R →+* S` and `ψ : S →+* T` be ring homomorphisms with `ψ` faithfully flat, and `𝔞` an
ideal of `R`. If the composite induces a bijection `R ⧸ 𝔞 → T ⧸ 𝔞 T`, then both
`R ⧸ 𝔞 → S ⧸ 𝔞 S` and `S ⧸ 𝔞 S → T ⧸ 𝔞 T` are bijective
(`RingHom.FaithfullyFlat.quotientMap_bijective_of_comp`). Indeed `S ⧸ 𝔞 S → T ⧸ 𝔞 T` is injective
because ideals of `S` are contracted from `T` (Mathlib's
`Ideal.comap_map_eq_self_of_faithfullyFlat`), and surjective because the composite is.

This is how a ring sandwiched between a ring and a faithfully flat extension is shown to have the
same infinitesimal quotients as both: for instance the stalk of a formal spectrum `Spf A` at an
open prime `𝔭`, between the localisation `A_𝔭` and the completed localisation `lim_n (A ⧸ Iⁿ)_𝔭`.
-/

public section

namespace RingHom.FaithfullyFlat

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {φ : R →+* S} {ψ : S →+* T}

/-- **Quotients through a faithfully flat map.** If `ψ : S →+* T` is faithfully flat and
`ψ ∘ φ` induces a bijection `R ⧸ 𝔞 → T ⧸ 𝔞 T`, then `φ` induces a bijection `R ⧸ 𝔞 → S ⧸ 𝔞 S` and
`ψ` induces a bijection `S ⧸ 𝔞 S → T ⧸ 𝔞 T`. -/
theorem quotientMap_bijective_of_comp (hψ : ψ.FaithfullyFlat) {𝔞 : Ideal R}
    (h : Function.Bijective
      (Ideal.quotientMap (𝔞.map (ψ.comp φ)) (ψ.comp φ) Ideal.le_comap_map)) :
    Function.Bijective (Ideal.quotientMap (𝔞.map φ) φ Ideal.le_comap_map) ∧
      Function.Bijective (Ideal.quotientMap ((𝔞.map φ).map ψ) ψ Ideal.le_comap_map) := by
  have e : (𝔞.map φ).map ψ = 𝔞.map (ψ.comp φ) := Ideal.map_map φ ψ
  -- an element of `S` lying in an extended ideal of `T` lies in the ideal
  have hcomap : ((𝔞.map φ).map ψ).comap ψ = 𝔞.map φ := by
    algebraize [ψ]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := T) (𝔞.map φ)
  -- every element of `T` is congruent to the image of an element of `R`
  have hsurj (t : T) : ∃ x : R, ψ (φ x) - t ∈ 𝔞.map (ψ.comp φ) := by
    obtain ⟨y, hy⟩ := h.2 (Ideal.Quotient.mk _ t)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, Ideal.Quotient.eq.mp (by rwa [Ideal.quotientMap_mk] at hy)⟩
  refine ⟨⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, fun z ↦ ?_⟩,
    ⟨Ideal.quotientMap_injective' hcomap.le, fun z ↦ ?_⟩⟩
  · have hx' : Ideal.quotientMap (𝔞.map (ψ.comp φ)) (ψ.comp φ) Ideal.le_comap_map
        (Ideal.Quotient.mk 𝔞 x) = 0 := by
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, ← e]
      exact Ideal.mem_map_of_mem ψ hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h.1 (hx'.trans (map_zero _).symm))
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := hsurj (ψ s)
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← hcomap, Ideal.mem_comap, map_sub, e]
    exact hx
  · obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, hx⟩ := hsurj t
    refine ⟨Ideal.Quotient.mk _ (φ x), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, e]
    exact hx

end RingHom.FaithfullyFlat

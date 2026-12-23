/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Isomorphisms of quotients through a faithfully flat map

Let `φ : R →+* S` and `ψ : S →+* T` be ring homomorphisms with `ψ` faithfully flat, and `𝔞` an
ideal of `R`. If the composite induces a bijection `R ⧸ 𝔞 → T ⧸ 𝔞 T`, then both
`R ⧸ 𝔞 → S ⧸ 𝔞 S` and `S ⧸ 𝔞 S → T ⧸ 𝔞 T` are bijective
(`RingHom.FaithfullyFlat.quotientMap_bijective_of_comp`). Indeed ideals of `S` are contracted from
`T` (Mathlib's `Ideal.comap_map_eq_self_of_faithfullyFlat`), so `R → S` is surjective modulo `𝔞`
because the composite is, and `Ideal.quotientMap_bijective_of_comp_of_surjective` applies.

So if `R` and `T` have the same quotients modulo `𝔞`, and `T` is faithfully flat over the ring `S`
between them, then `S` has the same quotient modulo `𝔞` as well.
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
  -- an element of `S` lying in an extended ideal of `T` lies in the ideal
  have hcomap : ((𝔞.map φ).map ψ).comap ψ = 𝔞.map φ := by
    algebraize [ψ]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := T) (𝔞.map φ)
  refine Ideal.quotientMap_bijective_of_comp_of_surjective h fun z ↦ ?_
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := h.2 (Ideal.Quotient.mk _ (ψ s))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hy ⊢
  rwa [← hcomap, Ideal.mem_comap, map_sub, Ideal.map_map]

end RingHom.FaithfullyFlat

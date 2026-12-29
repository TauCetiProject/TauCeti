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
`T` (Mathlib's `Ideal.comap_map_eq_self_of_faithfullyFlat`), so `S ⧸ 𝔞 S → T ⧸ 𝔞 T` is injective,
and both factors of a bijective composite are bijective when the second one is injective.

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
  have hc := Ideal.quotientMap_comp_bijective_iff.mp h
  exact ((Ideal.quotientMap_injective' hcomap.le).bijective₂_of_surjective hc.1.of_comp hc.2).symm

end RingHom.FaithfullyFlat

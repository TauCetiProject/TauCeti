/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

import TauCeti.RingTheory.AdicCompletion.Surjective

/-!
# Quotient maps which become bijective modulo an ideal

Let `f : R →+* S` be a ring homomorphism and `K` an ideal of `S` such that `R → S ⧸ K` is
bijective. Then for every ideal `I` of `R`, the map `R ⧸ I → S ⧸ (I S + K)` induced by `f` is
bijective (`Ideal.quotientMap_sup_bijective`): adding the equations of `I` on both sides keeps
the quotients identified.

For example, if `p` is a unit of `R`, then `R → R[t] ⧸ (tp - 1)` is bijective, so
`R ⧸ I ≅ R[t] ⧸ (I, tp - 1)`. The analytic counterpart of this example, on stalks of holomorphic
functions at a point where `p` does not vanish, identifies the stalks of the affine analytic models
of a basic open subset.

We also record `Ideal.quotientMap_pow_bijective`: for a principal ideal `I = (ξ)` of `R`, if
`f : R →+* S` is surjective modulo `f ξ` and divisibility by `ξ ^ n` descends along `f`, then
`R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective, and `Ideal.quotientMap_bijective_of_eq`, which
transports bijectivity of `Ideal.quotientMap` along an equality of target ideals.

Finally, `Ideal.map_comap_of_quotientMap_surjective` generalises Mathlib's
`Ideal.map_comap_of_surjective`: if `f` is surjective modulo `J S` for an ideal `J` of `R`, then
every ideal of `S` containing `J S` is extended from its contraction.

## Provenance

`Ideal.quotientMap_pow_bijective` is adapted and generalized from `New.Period.BdRPlus` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {K : Ideal S}

/-- Bijectivity of a map of quotients only depends on the target ideal, not on the way it is
written: this transports bijectivity along an equality of ideals, which `rw` cannot do inside the
proof argument of `Ideal.quotientMap`. -/
theorem quotientMap_bijective_of_eq {I : Ideal R} {K' : Ideal S} (e : K = K')
    {h₁ : I ≤ K.comap f} {h₂ : I ≤ K'.comap f} (h : Function.Bijective (quotientMap K f h₁)) :
    Function.Bijective (quotientMap K' f h₂) := by
  subst e
  exact h

/-- If `f : R →+* S` is surjective modulo `J S` for an ideal `J` of `R`, then every ideal `K` of
`S` containing `J S` is extended from its contraction to `R`. For `J = ⊥` this is
`Ideal.map_comap_of_surjective`. -/
theorem map_comap_of_quotientMap_surjective {J : Ideal R}
    (hf : Function.Surjective (quotientMap (J.map f) f le_comap_map)) (hK : J.map f ≤ K) :
    (K.comap f).map f = K := by
  refine le_antisymm map_comap_le fun s hs ↦ ?_
  -- modulo `J S`, the element `s` is the image of some `x ∈ R`, which then lies in `K ∩ R`
  obtain ⟨y, hy⟩ := hf (Ideal.Quotient.mk _ s)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [quotientMap_mk, Ideal.Quotient.eq] at hy
  have hx : x ∈ K.comap f := by
    rw [mem_comap, ← sub_add_cancel (f x) s]
    exact add_mem (hK hy) hs
  have hJ : J.map f ≤ (K.comap f).map f := map_mono (map_le_iff_le_comap.mp hK)
  rw [← sub_sub_cancel (f x) s]
  exact sub_mem (mem_map_of_mem f hx) (hJ hy)

/-- **Adding equations to a presentation.** If `R → S ⧸ K` is bijective, then so is the map
`R ⧸ I → S ⧸ (I S + K)` induced by `f`, for every ideal `I` of `R`. -/
theorem quotientMap_sup_bijective (hf : Function.Bijective ((Ideal.Quotient.mk K).comp f))
    (I : Ideal R) :
    Function.Bijective (Ideal.quotientMap (I.map f ⊔ K) f (le_comap_of_map_le le_sup_left)) := by
  refine ⟨quotientMap_injective' fun a ha ↦ ?_, fun b ↦ ?_⟩
  · -- Modulo `K`, the image of `a` lies in the image of `I`; reduction modulo `K` is bijective.
    have h := mem_map_of_mem (Ideal.Quotient.mk K) (mem_comap.mp ha)
    rw [map_sup, map_quotient_self, sup_bot_eq, map_map] at h
    rwa [← comap_map_of_bijective _ hf (I := I)]
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, ha⟩ := hf.2 (Ideal.Quotient.mk K b)
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    rw [quotientMap_mk, Ideal.Quotient.eq]
    exact mem_sup_right (Ideal.Quotient.eq.mp ha)

/-- If `f : R →+* S` is surjective modulo `f ξ`, `I = (ξ)`, and divisibility by `ξ ^ n` descends
along `f`, then the induced quotient map `R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective. -/
theorem quotientMap_pow_bijective (f : R →+* S) {I : Ideal R} {ξ : R} (hI : I = span {ξ})
    (hsurj : ∀ y : S, ∃ x : R, f ξ ∣ y - f x) (n : ℕ)
    (hdvd : ∀ x : R, f ξ ^ n ∣ f x → ξ ^ n ∣ x) :
    Function.Bijective (Ideal.quotientMap (I := I ^ n) (span {f ξ} ^ n) f (by
      rw [hI, span_singleton_pow, span_singleton_pow, span_singleton_le_iff_mem, mem_comap,
        mem_span_singleton, map_pow])) := by
  subst hI
  refine ⟨Ideal.quotientMap_injective' fun x hx ↦ ?_, ?_⟩
  · rw [mem_comap, span_singleton_pow, mem_span_singleton] at hx
    rw [span_singleton_pow, mem_span_singleton]
    exact hdvd x hx
  · have hmap : (span {ξ}).map f = span {f ξ} := by rw [map_span, Set.image_singleton]
    have h1 : Function.Surjective ((Ideal.Quotient.mk ((span {ξ}).map f)).comp f) := fun q ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨x, ?_⟩
      rw [RingHom.comp_apply, eq_comm, Ideal.Quotient.eq, hmap, mem_span_singleton]
      exact hx
    have hn := Ideal.mk_map_pow_comp_surjective h1 n
    rw [hmap] at hn
    intro q
    obtain ⟨x, hx⟩ := hn q
    exact ⟨Ideal.Quotient.mk _ x, by rwa [Ideal.quotientMap_mk]⟩

end Ideal

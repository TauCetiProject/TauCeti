/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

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
`R ⧸ I ^ n →+* S ⧸ (f ξ) ^ n` is bijective.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} {K : Ideal S}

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
  refine ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow,
      mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]
    exact hdvd x hq
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    suffices ∀ m : ℕ, ∃ x : R, f ξ ^ m ∣ y - f x by
      obtain ⟨x, hx⟩ := this n
      refine ⟨Ideal.Quotient.mk _ x, ?_⟩
      rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, span_singleton_pow, mem_span_singleton]
      exact hx
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨x, z, hz⟩ := ih
      obtain ⟨a, w, hw⟩ := hsurj z
      refine ⟨x + ξ ^ m * a, w, ?_⟩
      have h1 : y - f (x + ξ ^ m * a) = (y - f x) - f ξ ^ m * f a := by
        rw [map_add, map_mul, map_pow, sub_sub]
      rw [h1, hz, ← mul_sub, hw, pow_succ, mul_assoc]

end Ideal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Inverting an element along a bounded isogeny

Let `R → S` be an injective ring map whose cokernel is killed by a power `f ^ c` of an element
`f : R`, that is, `f ^ c • s` lies in the image of `R` for every `s : S`. Then inverting `f`
makes the map an isomorphism: every localization of `S` away from the image of `f` is also a
localization of `R` away from `f` (`IsLocalization.Away.of_pow_smul_mem_range`).

The ghost map `W_r(O_C) → O_C ^ r` is such a map for `f = p`, so `W_r(O_C)[1/p]` is
`O_C[1/p] ^ r`; this is one of the two charts in Bhatt–Morrow–Scholze's proof that `W_r(O_C)` is
coherent.

## Main results

* `IsLocalization.Away.of_pow_smul_mem_range`: along an injective `R → S` with cokernel killed by
  `f ^ c`, a localization of `S` away from the image of `f` is a localization of `R` away from `f`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), proof of Proposition 3.24.
-/

public section

namespace IsLocalization.Away

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] {f : R} {c : ℕ}

/-- **Inverting `f` along a bounded isogeny.** If `algebraMap R S` is injective and `f ^ c`
carries `S` into the image of `R`, then a localization `T` of `S` away from the image of `f` is a
localization of `R` away from `f`. -/
theorem of_pow_smul_mem_range (hinj : Function.Injective (algebraMap R S))
    (hc : ∀ s : S, f ^ c • s ∈ Set.range (algebraMap R S))
    [IsLocalization.Away (algebraMap R S f) T] : IsLocalization.Away f T where
  map_units := by
    rintro ⟨_, k, rfl⟩
    rw [IsScalarTower.algebraMap_apply R S T, map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := T) (algebraMap R S f)).pow k
  surj z := by
    obtain ⟨⟨s, _, k, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (algebraMap R S f)) z
    obtain ⟨r, hr⟩ := hc s
    refine ⟨⟨r, f ^ (k + c), k + c, rfl⟩, ?_⟩
    simp only [IsScalarTower.algebraMap_apply R S T, hr, Algebra.smul_def, map_mul, map_pow,
      pow_add] at hs ⊢
    rw [← hs]
    ring
  exists_of_eq {a b} h := by
    rw [IsScalarTower.algebraMap_apply R S T, IsScalarTower.algebraMap_apply R S T] at h
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := .powers (algebraMap R S f)) h
    refine ⟨⟨f ^ k, k, rfl⟩, hinj ?_⟩
    simpa only [map_mul, map_pow] using hk

end IsLocalization.Away

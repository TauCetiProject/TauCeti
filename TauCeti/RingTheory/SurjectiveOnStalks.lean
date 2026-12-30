/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SurjectiveOnStalks

/-!
# Primes along homomorphisms surjective on stalks

A ring homomorphism `f : R → S` is surjective on stalks when every localization map
`R_{f⁻¹ P} → S_P` is surjective, as for localizations, quotients and their composites
(Mathlib's `RingHom.SurjectiveOnStalks`), so that each local ring `S_P` is a quotient of
`R_{f⁻¹ P}`. This file records that such an `f` cannot identify two comparable primes: if `P ≤ P'`
have the same contraction to `R`, then `P = P'`
(`RingHom.SurjectiveOnStalks.eq_of_le_of_comap_eq`). Comparability is needed: `R → R × R` is
surjective on stalks and identifies the two primes `p × R` and `R × p`.

If every element of `S` is a quotient of elements in the image of `f`, with a unit as denominator,
then `f` is surjective on stalks (Mathlib's `RingHom.surjectiveOnStalks_of_exists_div`), and
distinct ideals of `S` have distinct contractions (`Ideal.comap_injective_of_exists_div`).
-/

public section

namespace RingHom.SurjectiveOnStalks

variable {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}

/-- Along a ring homomorphism surjective on stalks, comparable primes with the same contraction
are equal. -/
theorem eq_of_le_of_comap_eq (hf : f.SurjectiveOnStalks) {P P' : Ideal S} [P.IsPrime]
    [P'.IsPrime] (hle : P ≤ P') (h : P.comap f = P'.comap f) : P = P' := by
  refine le_antisymm hle fun c hc ↦ ?_
  obtain ⟨x, r, d, hd, hr, e⟩ :=
    (surjectiveOnStalks_iff_forall_ideal.mp hf) P' Ideal.IsPrime.ne_top' c
  have hx : f x ∈ P := by
    rw [← Ideal.mem_comap, h, Ideal.mem_comap]
    refine (Ideal.IsPrime.mem_or_mem ‹_› (e ▸ P'.mul_mem_left _ hc)).resolve_left hd
  have := e ▸ P.mul_mem_left d hx
  rcases Ideal.IsPrime.mem_or_mem ‹_› this with h | h
  · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
    · exact absurd (hle h) hd
    · exact absurd (hle h) hr
  · exact h

end RingHom.SurjectiveOnStalks

/-- Let every element of `S` be a quotient `f r / f s` of elements in the image of `f`, with `f s` a
unit. Then an ideal of `S` is determined by its preimage. This is the hypothesis of
`RingHom.surjectiveOnStalks_of_exists_div`. -/
theorem Ideal.comap_injective_of_exists_div {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (h : ∀ x : S, ∃ r s : R, IsUnit (f s) ∧ f s * x = f r) :
    Function.Injective (Ideal.comap f) := by
  intro I J hIJ
  ext x
  obtain ⟨r, s, hs, hx⟩ := h x
  rw [← I.unit_mul_mem_iff_mem hs, ← J.unit_mul_mem_iff_mem hs, hx, ← mem_comap, ← mem_comap, hIJ]

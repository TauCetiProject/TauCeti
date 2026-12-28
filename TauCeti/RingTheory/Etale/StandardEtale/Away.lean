/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Étale localizations at a root of a polynomial

Let `S` be an `R`-algebra, let `P = (f, g)` be a standard étale pair over `R`, and let `a : S` be a
root of `f`. The standard étale algebra `(R[X] ⧸ (f))[1/g]` maps to `S[1/g(a)]` by `X ↦ a`. This map
is an isomorphism, so that `S[1/g(a)]` is étale over `R`, as soon as every element of `S`
multiplied by a power of `g(a)` is a polynomial in `a`, and every polynomial vanishing at `a`
becomes a multiple of `f` after multiplication by a power of `g`
(`StandardEtalePair.etale_away_aeval_g`). Neither finiteness of `S` over `R` nor any normality
hypothesis is needed.

## Main results

* `StandardEtalePair.etale_away_aeval_g`: a criterion for `S[1/g(a)]` to be étale over `R`.

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).
-/

public section

open Polynomial

/-- **A criterion for `S[1/g(a)]` to be étale.** Let `P = (f, g)` be a standard étale pair
over `R`, and let `a` be a root of `f` in an `R`-algebra `S`. If every element of `S` multiplied by
some power of `g(a)` is a polynomial in `a`, and every polynomial vanishing at `a` becomes a
multiple of `f` after multiplication by some power of `g`, then `S[1/g(a)]` is étale over `R`. -/
theorem StandardEtalePair.etale_away_aeval_g {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : StandardEtalePair R) {a : S} (ha : aeval a P.f = 0)
    (hsurj : ∀ s : S, ∃ (p : R[X]) (n : ℕ), aeval a p = aeval a P.g ^ n * s)
    (hinj : ∀ p : R[X], aeval a p = 0 → ∃ n : ℕ, P.f ∣ P.g ^ n * p) :
    Algebra.Etale R (Localization.Away (aeval a P.g)) := by
  let π : AdjoinRoot P.f →ₐ[R] S := AdjoinRoot.liftAlgHom P.f (Algebra.ofId R S) a ha
  have hπ (p : R[X]) : π (AdjoinRoot.mk P.f p) = aeval a p := by
    simp [π, aeval_def, Algebra.ofId]
  have hbij : Function.Bijective (Localization.awayMapₐ π (AdjoinRoot.mk P.f P.g)) := by
    refine ⟨Localization.awayMap_injective_iff.mpr fun c hc ↦ ?_,
      Localization.awayMap_surjective_iff.mpr fun s ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
      obtain ⟨n, hn⟩ := hinj p ((hπ p).symm.trans hc)
      exact ⟨n, by simpa using AdjoinRoot.mk_eq_zero.mpr hn⟩
    · obtain ⟨p, n, hp⟩ := hsurj s
      exact ⟨AdjoinRoot.mk P.f p, n, by simp [hπ, hp]⟩
  rw [← hπ]
  exact .of_equiv (P.equivAwayAdjoinRoot.trans (.ofBijective _ hbij))

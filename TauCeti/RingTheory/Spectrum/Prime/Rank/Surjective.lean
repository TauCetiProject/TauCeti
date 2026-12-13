/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Stalk ranks under surjections

A surjection from a finite module cannot increase the rank at any prime.
For quotients of scalar extensions of finite flat modules,
`Module.rankAtStalk_quotient_tensorProduct_le` transports an ambient stalk-rank bound to the
quotient. This bounds the varying quotient ranks without requiring the quotient to be flat.
-/

public section

/-- A surjection from a finite module cannot increase its stalk rank. -/
theorem LinearMap.rankAtStalk_le_of_surjective {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [Module.Finite R P]
    (f : P →ₗ[R] Q) (hf : Function.Surjective f) (p : PrimeSpectrum R) :
    Module.rankAtStalk Q p ≤ Module.rankAtStalk P p := by
  have h := LinearMap.finrank_le_finrank_of_surjective
    (f := f.baseChange (Localization.AtPrime p.asIdeal))
    (LinearMap.baseChange_surjective _ hf)
  simpa only [← Module.rankAtStalk_eq_finrank_tensorProduct] using h

open scoped TensorProduct

/-- Quotients of scalar extensions of a finite flat module have stalk rank bounded by any
bound on the ambient stalk ranks, even when the quotient is not flat. -/
theorem Module.rankAtStalk_quotient_tensorProduct_le {R M A : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [CommRing A] [Algebra R A]
    [Module.Finite R M] [Module.Flat R M] (N : Submodule A (A ⊗[R] M)) {d : ℕ}
    (hd : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p ≤ d) (p : PrimeSpectrum A) :
    Module.rankAtStalk ((A ⊗[R] M) ⧸ N) p ≤ d := by
  have h := N.mkQ.rankAtStalk_le_of_surjective N.mkQ_surjective p
  rw [Module.rankAtStalk_baseChange] at h
  exact h.trans (hd _)

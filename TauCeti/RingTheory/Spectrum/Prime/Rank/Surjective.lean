/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Stalk ranks under surjections

A surjection from a finite module cannot increase the rank at any prime.
For quotients of scalar extensions of finite flat modules,
`Module.rankAtStalk_quotient_tensorProduct_le` transports an ambient stalk-rank bound to the
quotient. This bounds the varying quotient ranks without requiring the quotient to be flat.

Conversely, a surjection between finite flat modules of the same rank at every maximal ideal is
bijective (`Module.bijective_of_surjective_of_rankAtStalk_eq`). For modules killed by an ideal `I`,
such as the graded pieces of an `I`-filtration, these are conditions on the base changes to
`R ⧸ I`, which are the modules themselves, and
`Module.bijective_of_surjective_of_rankAtStalk_quotient_tensorProduct_eq` gives the same
conclusion.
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

/-- **Surjections of locally free modules over `R ⧸ I` of the same rank are bijective.** Let
`f : M → N` be a surjection of `R`-modules, with `M` killed by an ideal `I`, such that
`(R ⧸ I) ⊗[R] M` and `(R ⧸ I) ⊗[R] N` are finite flat over `R ⧸ I` of the same rank at every
maximal ideal. Then `f` is bijective. -/
theorem Module.bijective_of_surjective_of_rankAtStalk_quotient_tensorProduct_eq {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {I : Ideal R}
    (hI : I • (⊤ : Submodule R M) = ⊥) [Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] M)]
    [Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] M)] [Module.Finite (R ⧸ I) ((R ⧸ I) ⊗[R] N)]
    [Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] N)] {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (h : ∀ (m : Ideal (R ⧸ I)) [m.IsMaximal],
      Module.rankAtStalk ((R ⧸ I) ⊗[R] M) ⟨m, inferInstance⟩ =
        Module.rankAtStalk ((R ⧸ I) ⊗[R] N) ⟨m, inferInstance⟩) :
    Function.Bijective f := by
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq
    (LinearMap.baseChange_surjective (R ⧸ I) hf) h
  refine ⟨(injective_iff_map_eq_zero f).2 fun x hx ↦ ?_, hf⟩
  -- `1 ⊗ x` is killed by the bijective base change of `f`, so it vanishes; as `I` kills `M`, the
  -- map `x ↦ 1 ⊗ x` is injective.
  have h₁ : (1 : R ⧸ I) ⊗ₜ[R] x = 0 :=
    hbij.1 (by rw [LinearMap.baseChange_tmul, hx, TensorProduct.tmul_zero, map_zero])
  rwa [← TensorProduct.quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero, hI, Submodule.mem_bot] at h₁

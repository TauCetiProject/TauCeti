/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.Localization.Finiteness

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

A module with `n` generators has rank at most `n` at every prime. In the other direction, a finite
flat module of rank at most `n` at a prime `p` is generated at `p` by `n` of its elements
(`Module.exists_smul_mem_span_range_of_rankAtStalk_le`).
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

/-- A finite flat module `M` of rank at most `n` at a prime `p` is generated at `p` by `n` elements
of `M`: every element of `M` has a multiple by some `s ∉ p` in their span. -/
theorem Module.exists_smul_mem_span_range_of_rankAtStalk_le {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] {p : PrimeSpectrum R}
    {n : ℕ} (h : Module.rankAtStalk M p ≤ n) :
    ∃ v : Fin n → M, ∀ x : M, ∃ s ∉ p.asIdeal, s • x ∈ Submodule.span R (Set.range v) := by
  let S := p.asIdeal.primeCompl
  let l := LocalizedModule.mkLinearMap S M
  have : Module.Free (Localization S) (LocalizedModule S M) := Module.free_of_flat_of_isLocalRing
  -- `Module.rankAtStalk M p` is by definition the rank of the localization of `M` at `p`.
  have hn : Module.finrank (Localization S) (LocalizedModule S M) ≤ n := h
  -- Clear the denominators of a basis at `p`, and pad it with zeros to length `n`.
  let b := Module.finBasis (Localization S) (LocalizedModule S M)
  choose f hf using fun i ↦ IsLocalizedModule.mk'_surjective S l (b i)
  let v (i : Fin n) : M :=
    if hi : i < Module.finrank (Localization S) (LocalizedModule S M) then (f ⟨i, hi⟩).1 else 0
  have hv : Submodule.span (Localization S) (Set.range (l ∘ v)) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hvf : v (Fin.castLE hn i) = (f i).1 := by simp [v]
    have hvi : l (v (Fin.castLE hn i)) = algebraMap R (Localization S) (f i).2 • b i := by
      rw [hvf, algebraMap_smul, ← hf]
      exact (IsLocalizedModule.mk'_cancel' l (f i).1 (f i).2).symm
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff_of_isUnit _
      (IsLocalization.map_units (Localization S) (f i).2), ← hvi]
    exact Submodule.subset_span ⟨_, rfl⟩
  refine ⟨v, fun x ↦ ?_⟩
  obtain ⟨s, hs⟩ := multiple_mem_span_of_mem_localization_span S (Localization S) _ (l x)
    (hv ▸ Submodule.mem_top)
  rw [Set.range_comp, ← Submodule.map_span] at hs
  obtain ⟨y, hy, hyx⟩ := hs
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := l) (x₁ := y) (x₂ := s • x)
    (hyx.trans (l.map_smul (s : R) x).symm)
  refine ⟨c * s, (c * s).property, ?_⟩
  have hc : (c : R) • y = (c * s : R) • x := hc.trans (mul_smul (c : R) (s : R) x).symm
  exact hc ▸ Submodule.smul_mem _ _ hy

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.Digits

/-!
# Exactness of the cyclotomic completion of polynomial modules

For every commutative ring `R` and every set `S` of orders, Habiro's cyclotomic completion
`M ↦ M[q]^S` is an exact functor of the `R`-module `M`, with no finiteness or torsion-freeness
assumption (`TauCeti.CycloCompletionModule.map_exact`,
`TauCeti.CycloCompletionModule.map_injective`, `TauCeti.CycloCompletionModule.map_surjective`).

Along any chain `1 = p₀ ∣ p₁ ∣ p₂ ∣ ⋯` of cyclotomic indices such that every index divides some
`pₙ` (`TauCeti.isMonicCofinalChain_of_mem_cycloIndex`), the digits
`TauCeti.PolyFamilyLimitModule.digitsEquiv` identify `M[q]^S` with `∏ₙ M ^ (deg pₙ₊₁ - deg pₙ)`,
naturally in `M` (`TauCeti.CycloCompletionModule.digitsEquiv_map`), and exactness in the middle and
injectivity are read off from the digits. Surjectivity follows from
`TauCeti.PolyFamilyLimitModule.map_surjective`, which needs only a countable cofinal family of
indices. The chain `pₙ = ∏_{m ∈ S, 1 ≤ m ≤ n} Φₘ ^ n` always works
(`TauCeti.isMonicCofinalChain_cycloChain`). For the set of all positive orders, so do the monic
associates `(-1) ^ n P_n` of the factorial polynomials
(`TauCeti.isMonicCofinalChain_factorialIndex`).

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3,
  and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] {S : Set ℕ}

/-- A sequence of cyclotomic indices that starts at `1`, is increasing for divisibility and is
cofinal is a monic cofinal chain, as every index is monic. -/
theorem isMonicCofinalChain_of_mem_cycloIndex {p : ℕ → R[X]} (hp : ∀ n, p n ∈ cycloIndex R S)
    (h0 : p 0 = 1) (hdvd : ∀ n, p n ∣ p (n + 1)) (hcof : ∀ f ∈ cycloIndex R S, ∃ n, f ∣ p n) :
    IsMonicCofinalChain (fun f : cycloIndex R S ↦ (f : R[X])) p where
  monic n := monic_of_mem_cycloIndex (hp n)
  apply_zero := h0
  dvd_succ := hdvd
  exists_dvd_chain f := hcof f f.property
  exists_chain_dvd n := ⟨⟨p n, hp n⟩, dvd_rfl⟩

variable (R S) in
/-- The chain `∏_{m ∈ S, 1 ≤ m ≤ n} Φₘ ^ n` is a monic cofinal chain of cyclotomic indices. -/
theorem isMonicCofinalChain_cycloChain :
    IsMonicCofinalChain (fun f : cycloIndex R S ↦ (f : R[X])) (cycloChain R S) :=
  isMonicCofinalChain_of_mem_cycloIndex (cycloChain_mem_cycloIndex S) (cycloChain_zero S)
    (fun n ↦ cycloChain_dvd_cycloChain S n.le_succ) fun _ ↦ exists_dvd_cycloChain

variable (R) in
/-- The monic associates `(-1) ^ n P_n` of the factorial polynomials are a monic cofinal chain of
cyclotomic indices, for the set of all positive orders. -/
theorem isMonicCofinalChain_factorialIndex :
    IsMonicCofinalChain (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X]))
      fun n ↦ (factorialIndex R n : R[X]) :=
  isMonicCofinalChain_of_mem_cycloIndex (fun n ↦ (factorialIndex R n).property) (by simp)
    (fun n ↦ factorialIndex_dvd_factorialIndex n.le_succ)
    fun f hf ↦ (eventually_dvd_factorialIndex ⟨f, hf⟩).exists

namespace CycloCompletionModule

variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- The digits of an element of `M[q]^S` along a monic cofinal chain are natural in `M`: the map
induced by a linear map `φ : M → M'` acts on every digit by `φ`. -/
@[simp]
theorem digitsEquiv_map {p : ℕ → R[X]}
    (hp : IsMonicCofinalChain (fun f : cycloIndex R S ↦ (f : R[X])) p) (φ : M →ₗ[R] M')
    (x : CycloCompletionModule R S M) (n : ℕ)
    (k : Fin ((p (n + 1)).natDegree - (p n).natDegree)) :
    PolyFamilyLimitModule.digitsEquiv M' hp (map φ x) n k =
      φ (PolyFamilyLimitModule.digitsEquiv M hp x n k) := by
  rw [map_def, PolyFamilyLimitModule.digitsEquiv_map]

/-- **Exactness of the cyclotomic completion.** An exact sequence `M → M' → M''` of `R`-modules
induces an exact sequence `M[q]^S → M'[q]^S → M''[q]^S`. -/
theorem map_exact {φ : M →ₗ[R] M'} {ψ : M' →ₗ[R] M''} (hφψ : Function.Exact φ ψ) :
    Function.Exact (map (S := S) φ) (map (S := S) ψ) := by
  rw [map_def, map_def]
  exact PolyFamilyLimitModule.map_mapLinear_exact (isMonicCofinalChain_cycloChain R S) hφψ

/-- An injective linear map `M → M'` induces an injective map `M[q]^S → M'[q]^S`. -/
theorem map_injective {φ : M →ₗ[R] M'} (hφ : Function.Injective φ) :
    Function.Injective (map (S := S) φ) := by
  rw [map_def]
  exact PolyFamilyLimitModule.map_mapLinear_injective (isMonicCofinalChain_cycloChain R S) hφ

/-- A surjective linear map `M → M'` induces a surjective map `M[q]^S → M'[q]^S`. -/
theorem map_surjective {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ) :
    Function.Surjective (map (S := S) φ) := by
  rw [map_def]
  exact PolyFamilyLimitModule.map_surjective cycloIndex.directed_dvd
    exists_dvd_cycloChainIndex (PolynomialModule.mapLinear_surjective hφ)

end CycloCompletionModule

end TauCeti

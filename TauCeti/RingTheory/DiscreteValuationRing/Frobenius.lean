/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.FieldTheory.Frobenius.PBasis
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.Frobenius.Range
import TauCeti.RingTheory.AdicCompletion.Frobenius

/-!
# The Frobenius degree of a complete discretely valued field

Let `R` be a complete discrete valuation ring with perfect residue field whose fraction field `K`
has characteristic `p > 0`, for instance `k⟦X⟧` with `k` perfect. This file proves that a
uniformizer `ϖ` of `R` is a one-element `p`-basis of `K`, so that `K` has degree `p` over its
subfield `K ^ p` of `p`-th powers. No isomorphism `R ≃ k⟦X⟧` is used.

Every element of `R` is a `p`-th power modulo `ϖ`, so it has the form `∑ i < p, c i ^ p * ϖ ^ i`
(`TauCeti.exists_eq_sum_pow_mul_pow`). Hence `K = K ^ p(ϖ)`. On the other hand `ϖ` is not a `p`-th
power in `K`, since `R` is integrally closed.

## Main results

* `Irreducible.isPBasis_algebraMap`: a uniformizer of `R` is a `p`-basis of `K`.
* `TauCeti.finrank_fieldRange_frobenius_of_isDiscreteValuationRing`: `[K : K ^ p] = p`.
-/

public section

namespace TauCeti

/-- **A uniformizer is a `p`-basis.** Let `K` be the fraction field, of characteristic `p`, of a
complete discrete valuation ring `R` with perfect residue field. Every uniformizer of `R` is a
one-element `p`-basis of `K`: its powers `1, ϖ, …, ϖ ^ (p - 1)` form a basis of `K` over `K ^ p`. -/
theorem _root_.Irreducible.isPBasis_algebraMap {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K]
    [Algebra R K] [IsFractionRing R K] (p : ℕ) [Fact p.Prime] [ExpChar K p]
    [PerfectRing (IsLocalRing.ResidueField R) p] {ϖ : R} (hϖ : Irreducible ϖ) :
    IsPBasis p fun _ : Unit ↦ algebraMap R K ϖ := by
  have : ExpChar R p := (algebraMap R K).expChar (IsFractionRing.injective R K) p
  refine (isPBasis_unique_iff _).2 ⟨?_, ?_⟩
  · -- A `p`-th root of `ϖ` in `K` would lie in the integrally closed ring `R`.
    rintro ⟨x, hx⟩
    rw [frobenius_def] at hx
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (.of_pow (expChar_pos R p) (hx ▸ isIntegral_algebraMap) : IsIntegral R x)
    rw [← map_pow] at hx
    exact not_irreducible_pow (Fact.out : p.Prime).ne_one (IsFractionRing.injective R K hx ▸ hϖ)
  · set E := IntermediateField.adjoin (frobenius K p).fieldRange {algebraMap R K ϖ}
    have : IsAdicComplete (Ideal.span {ϖ}) R := hϖ.maximalIdeal_eq ▸ ‹_›
    have hres (x : R) : ∃ y, ϖ ∣ x - y ^ p := by
      obtain ⟨z, hz⟩ := PerfectRing.bijective_frobenius (p := p) |>.2 (IsLocalRing.residue R x)
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
      refine ⟨y, Ideal.mem_span_singleton.1 (hϖ.maximalIdeal_eq ▸ ?_)⟩
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero]
      simpa using hz.symm
    have hR (r : R) : algebraMap R K r ∈ E := by
      obtain ⟨c, rfl⟩ := exists_eq_sum_pow_mul_pow p hres r
      simp only [map_sum, map_mul, map_pow]
      exact sum_mem fun i _ ↦ mul_mem (E.algebraMap_mem
        (⟨_, algebraMap R K (c i), frobenius_def ..⟩ : (frobenius K p).fieldRange))
        (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    exact div_mem (hR r) (hR s)

/-- The fraction field `K`, of exponential characteristic `p`, of a complete discrete valuation ring
with perfect residue field satisfies `[K : K ^ p] = p`. -/
theorem finrank_fieldRange_frobenius_of_isDiscreteValuationRing (R K : Type*) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] (p : ℕ) [ExpChar K p]
    [PerfectRing (IsLocalRing.ResidueField R) p] :
    Module.finrank (frobenius K p).fieldRange K = p := by
  rcases expChar_is_prime_or_one K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    simpa using (hϖ.isPBasis_algebraMap (K := K) p).finrank_fieldRange_frobenius
  · exact finrank_fieldRange_frobenius_of_perfectRing 1 K

end TauCeti

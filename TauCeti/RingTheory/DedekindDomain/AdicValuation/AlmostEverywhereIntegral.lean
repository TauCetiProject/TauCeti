/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Algebraic elements are integral at almost all places

Let `K` be the field of fractions of a Dedekind domain `R`. An element of `K` is integral at all but
finitely many height-one primes `v` of `R`. This file proves the same for an element `x` which is
algebraic over `K`: some nonzero multiple `d x`, with `d ∈ R`, is integral over `R`, so `x` is
integral at every `v` which does not divide `d`. Here `x` is integral at `v` if all its images under
`K`-homomorphisms to valued extensions of the completion `K_v` lie in the valuation ring.

## Main results

* `IsAlgebraic.eventually_forall_algHom_mem_integer`: an algebraic element is integral at all but
  finitely many height-one primes, uniformly in the valued extension of `K_v`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8 (extensions of valuations).
-/

public section

open IsDedekindDomain ValuativeRel

/-- The case of a commutative algebra of `IsAlgebraic.eventually_forall_algHom_mem_integer`. -/
private theorem eventually_forall_algHom_mem_integer_aux {R K A : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra K A]
    {x : A} (hx : IsAlgebraic K x) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ∀ (Ω : Type*) [Field Ω] [ValuativeRel Ω]
      [Algebra (v.adicCompletion K) Ω] [ValuativeExtension (v.adicCompletion K) Ω] [Algebra K Ω]
      [IsScalarTower K (v.adicCompletion K) Ω] (φ : A →ₐ[K] Ω), φ x ∈ 𝒪[Ω] := by
  let _ : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K A := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨d, hd, hdx⟩ := ((IsFractionRing.isAlgebraic_iff R K A).mpr hx).exists_integral_multiple
  -- `d⁻¹` is integral at almost all places, and there `x = d⁻¹ (d x)` is integral
  obtain ⟨S, hS⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(algebraMap R K d)⁻¹}
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv Ω _ _ _ _ _ _ φ
  have hK (a : K) (ha : v.valuation K a ≤ 1) : algebraMap K Ω a ∈ 𝒪[Ω] := by
    rw [Valuation.mem_integer_iff, IsScalarTower.algebraMap_apply K (v.adicCompletion K) Ω,
      Valuation.HasExtension.val_map_le_one_iff (valuation (v.adicCompletion K)),
      ← v.mem_adicCompletionIntegers_iff_valuation_le_one]
    exact (v.algebraMap_mem_adicCompletionIntegers_iff a).mpr ha
  have hdK : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hd)
  have hdφ : φ x = algebraMap K Ω (algebraMap R K d)⁻¹ * φ (d • x) := by
    rw [← algebraMap_smul K d x, map_smul, Algebra.smul_def, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hdK, map_one, one_mul]
  rw [hdφ]
  refine mul_mem (hK _ (hS _ subset_rfl (by simp) v hv)) ?_
  let ψ : R →+* 𝒪[Ω] := ((algebraMap K Ω).comp (algebraMap R K)).codRestrict 𝒪[Ω] fun r ↦
    hK _ (v.valuation_le_one r)
  exact (Valuation.integer.integers (valuation Ω)).mem_of_integral
    (hdx.map_of_comp_eq ψ φ.toRingHom (RingHom.ext fun r ↦ (φ.commutes _).symm))

/-- **An algebraic element is integral at almost all places.** Let `K` be the field of fractions of
a Dedekind domain `R` and let `x` be an element of a `K`-algebra which is algebraic over `K`. For
all but finitely many height-one primes `v` of `R`, the image of `x` under every `K`-homomorphism to
a valuative extension `Ω` of the completion `K_v` lies in the valuation ring of `Ω`. -/
theorem IsAlgebraic.eventually_forall_algHom_mem_integer {R K A : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Ring A] [Algebra K A]
    {x : A} (hx : IsAlgebraic K x) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ∀ (Ω : Type*) [Field Ω] [ValuativeRel Ω]
      [Algebra (v.adicCompletion K) Ω] [ValuativeExtension (v.adicCompletion K) Ω] [Algebra K Ω]
      [IsScalarTower K (v.adicCompletion K) Ω] (φ : A →ₐ[K] Ω), φ x ∈ 𝒪[Ω] := by
  obtain ⟨p, hp, hpx⟩ := hx
  -- a homomorphism from `A` gives one from the commutative algebra `K[X] / (p)`
  filter_upwards [eventually_forall_algHom_mem_integer_aux (R := R)
    (AdjoinRoot.isAlgebraic_root hp)] with v hv Ω _ _ _ _ _ _ φ
  have hφ : p.eval₂ (Algebra.ofId K Ω) (φ x) = 0 := by
    simpa [Polynomial.aeval_def, hpx] using Polynomial.aeval_algHom_apply φ x p
  simpa using hv Ω (AdjoinRoot.liftAlgHom p (Algebra.ofId K Ω) (φ x) hφ)

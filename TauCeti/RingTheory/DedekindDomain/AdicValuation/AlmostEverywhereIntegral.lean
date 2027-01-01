/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Algebraic elements are integral at almost all places

Let `K` be the field of fractions of a Dedekind domain `R`. An element of `K` is integral at all but
finitely many height-one primes `v` of `R`. This file proves the same for an element `x` which is
algebraic over `K`: some nonzero multiple `d x`, with `d ∈ R`, is integral over `R`, so `x` is
integral at every `v` which does not divide `d`. Here `x` is integral at `v` if `w (φ x) ≤ 1` for
every `K`-homomorphism `φ` to a `K`-algebra with a valuation `w` which is at most `1` on the
elements of `K` integral at `v`, for instance to a valued extension of the completion `K_v`.

## Main results

* `IsAlgebraic.eventually_forall_valuation_algHom_le_one`: an algebraic element is integral at all
  but finitely many height-one primes, uniformly in the valued extension.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8 (extensions of valuations).
-/

public section

open IsDedekindDomain

/-- The case of a commutative algebra of `IsAlgebraic.eventually_forall_valuation_algHom_le_one`. -/
private theorem eventually_forall_valuation_algHom_le_one_aux {R K A : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [Algebra K A]
    {x : A} (hx : IsAlgebraic K x) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ∀ (Ω Γ₀ : Type*) [CommRing Ω] [Algebra K Ω]
      [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀),
      (∀ a : K, v.valuation K a ≤ 1 → w (algebraMap K Ω a) ≤ 1) →
        ∀ φ : A →ₐ[K] Ω, w (φ x) ≤ 1 := by
  let _ : Algebra R A := ((algebraMap K A).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K A := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨d, hd, hdx⟩ := ((IsFractionRing.isAlgebraic_iff R K A).mpr hx).exists_integral_multiple
  -- `d⁻¹` is integral at almost all places, and there `x = d⁻¹ (d x)` is integral
  obtain ⟨S, hS⟩ := Finset.exists_finset_forall_subset_integer (R := R) {(algebraMap R K d)⁻¹}
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv Ω Γ₀ _ _ _ w hw φ
  have hdK : algebraMap R K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hd)
  have hdφ : φ x = algebraMap K Ω (algebraMap R K d)⁻¹ * φ (d • x) := by
    rw [← algebraMap_smul K d x, map_smul, Algebra.smul_def, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hdK, map_one, one_mul]
  let ψ : R →+* w.integer := ((algebraMap K Ω).comp (algebraMap R K)).codRestrict w.integer
    fun r ↦ hw _ (v.valuation_le_one r)
  rw [hdφ, map_mul]
  exact mul_le_one (hw _ (hS _ subset_rfl (by simp) v hv))
    ((Valuation.integer.integers w).mem_of_integral
      (hdx.map_of_comp_eq ψ φ.toRingHom (RingHom.ext fun r ↦ (φ.commutes _).symm)))

/-- **An algebraic element is integral at almost all places.** Let `K` be the field of fractions of
a Dedekind domain `R` and let `x` be an element of a `K`-algebra which is algebraic over `K`. For
all but finitely many height-one primes `v` of `R`, the following holds: if `w` is a valuation on a
commutative `K`-algebra `Ω` which is at most `1` on the elements of `K` integral at `v`, then
`w (φ x) ≤ 1` for every `K`-homomorphism `φ` to `Ω`. -/
theorem IsAlgebraic.eventually_forall_valuation_algHom_le_one {R K A : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Ring A] [Algebra K A]
    {x : A} (hx : IsAlgebraic K x) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ∀ (Ω Γ₀ : Type*) [CommRing Ω] [Algebra K Ω]
      [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀),
      (∀ a : K, v.valuation K a ≤ 1 → w (algebraMap K Ω a) ≤ 1) →
        ∀ φ : A →ₐ[K] Ω, w (φ x) ≤ 1 := by
  obtain ⟨p, hp, hpx⟩ := hx
  -- a homomorphism from `A` gives one from the commutative algebra `K[X] / (p)`
  filter_upwards [eventually_forall_valuation_algHom_le_one_aux (R := R)
    (AdjoinRoot.isAlgebraic_root hp)] with v hv Ω Γ₀ _ _ _ w hw φ
  have hφ : p.eval₂ (Algebra.ofId K Ω) (φ x) = 0 := by
    simpa [Polynomial.aeval_def, hpx] using Polynomial.aeval_algHom_apply φ x p
  simpa using hv Ω Γ₀ w hw (AdjoinRoot.liftAlgHom p (Algebra.ofId K Ω) (φ x) hφ)

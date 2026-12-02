/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Support.BaseChange

/-!
# The primes at which two lattices differ

For finitely generated submodules `P` and `Q` over a Dedekind domain, the primes at which their
completed lattices differ are exactly the prime divisors of `(Q : P) ∩ (P : Q)`. This
specialises `Submodule.baseChange_le_iff_not_colon_le_comap`, the criterion for any flat local
algebra, to the rings of integers of the completions. A containment on the generic fibre
therefore holds after completion away from a finite set of primes.
-/

public section

open IsDedekindDomain

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {M : Type*} [AddCommGroup M] [Module R M]
  {P Q : Submodule R M}

/-- The completion of a finitely generated submodule `P` at `v` lies in the completion of `Q`
exactly when the colon ideal `Q : P` contains an element outside `v`. -/
theorem baseChange_adicCompletionIntegers_le_iff_not_colon_le (hP : P.FG)
    (v : HeightOneSpectrum R) :
    P.baseChange (v.adicCompletionIntegers K) ≤ Q.baseChange (v.adicCompletionIntegers K) ↔
      ¬ Q.colon (P : Set M) ≤ v.asIdeal := by
  rw [baseChange_le_iff_not_colon_le_comap hP, ← Ideal.under_def,
    v.under_maximalIdeal_adicCompletionIntegers]

/-- Two finitely generated submodules agree at `v` exactly when `v` does not contain the
intersection of their two colon ideals. Equivalently, one scalar outside `v` carries each
submodule into the other. -/
theorem baseChange_adicCompletionIntegers_eq_iff_not_colon_inf_colon_le (hP : P.FG) (hQ : Q.FG)
    (v : HeightOneSpectrum R) :
    P.baseChange (v.adicCompletionIntegers K) = Q.baseChange (v.adicCompletionIntegers K) ↔
      ¬ Q.colon (P : Set M) ⊓ P.colon (Q : Set M) ≤ v.asIdeal := by
  rw [le_antisymm_iff, baseChange_adicCompletionIntegers_le_iff_not_colon_le hP,
    baseChange_adicCompletionIntegers_le_iff_not_colon_le hQ, v.isPrime.inf_le, not_or]

/-- A generic-fibre containment of finitely generated `P` in `Q` holds at all but finitely many
completed local rings. Neither submodule needs to span the ambient module. -/
theorem eventually_baseChange_adicCompletionIntegers_le (hP : P.FG)
    (hle : P.baseChange K ≤ Q.baseChange K) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      P.baseChange (v.adicCompletionIntegers K) ≤ Q.baseChange (v.adicCompletionIntegers K) := by
  have h := (baseChange_le_iff_not_colon_le_comap hP).mp hle
  rw [IsLocalRing.maximalIdeal_eq_bot,
    Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K), le_bot_iff] at h
  filter_upwards [(Ideal.finite_factors h).eventually_cofinite_notMem] with v hv
  apply (baseChange_adicCompletionIntegers_le_iff_not_colon_le hP v).mpr
  exact fun hle ↦ hv (Ideal.dvd_iff_le.mpr hle)

end Submodule

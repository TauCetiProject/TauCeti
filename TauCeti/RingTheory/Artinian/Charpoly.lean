/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Charpoly.Pi
import TauCeti.LinearAlgebra.Charpoly.Trace

/-!
# Characteristic polynomials of multiplication in a finite algebra over a field

Let `B` be a commutative algebra of finite dimension over a field `K`. Then `B` is Artinian, so it
is the product of its localizations `B_P` at its finitely many prime ideals
(`PrimeSpectrum.toPiLocalizationEquiv`), and multiplication by `x : B` acts coordinatewise. If `x`
is congruent modulo each prime `P` to a scalar `c P`, then `x - c P` is nilpotent in the local
Artinian ring `B_P`, so multiplication by `x` on `B_P` has characteristic polynomial
`(X - c P) ^ dim B_P`. Hence the characteristic polynomial of multiplication by `x` on `B` is
`∏ P, (X - c P) ^ dim B_P` (`IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem`), and reading off
the next coefficient, the trace of `x` is `∑ P, dim B_P • c P`
(`IsArtinianRing.trace_eq_sum_of_sub_mem`).

When every residue field of `B` is `K`, for instance when `K` is algebraically closed, such scalars
`c P` exist for every `x`. This is the local computation behind Stickelberger's formula for the
characteristic polynomial of a multiplication map on a zero-dimensional polynomial quotient.

## Main results

* `IsArtinianRing.charpoly_lmul_eq_prod_of_sub_mem`: if `x - c P ∈ P` for every prime `P` of `B`,
  the characteristic polynomial of multiplication by `x` is `∏ P, (X - C (c P)) ^ dim B_P`.
* `IsArtinianRing.trace_eq_sum_of_sub_mem`: under the same hypothesis, the trace of `x` over `K`
  is `∑ P, dim B_P • c P`.

## References

* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, proof of
  Theorem 1.2.
-/

public section

open Polynomial

namespace IsArtinianRing

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B]
  [Fintype (PrimeSpectrum B)]

/-- Let `B` be a finite-dimensional commutative algebra over a field `K` and `x : B`. If `x` is
congruent to the scalar `c P` modulo every prime ideal `P` of `B`, then the characteristic
polynomial of multiplication by `x` is `∏ P, (X - c P) ^ dim B_P`, with `B_P` the localization of
`B` at `P`. -/
theorem charpoly_lmul_eq_prod_of_sub_mem (x : B) (c : PrimeSpectrum B → K)
    (hc : ∀ P, x - algebraMap K B (c P) ∈ P.asIdeal) :
    (Algebra.lmul K B x).charpoly =
      ∏ P, (X - C (c P)) ^ Module.finrank K (Localization.AtPrime P.asIdeal) := by
  have : IsArtinianRing B := of_finite K B
  let e := (PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars K
  have (P : PrimeSpectrum B) : Module.Finite K (Localization.AtPrime P.asIdeal) :=
    Module.Finite.of_surjective ((LinearMap.proj P).comp e.toLinearMap)
      ((Function.surjective_eval P).comp e.surjective)
  have he : e.toLinearEquiv.conj (Algebra.lmul K B x) = Algebra.lmul K _ (e x) := by
    ext
    simp [LinearEquiv.conj_apply]
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv, he, Algebra.charpoly_lmul_pi]
  refine Finset.prod_congr rfl fun P _ ↦
    LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ ?_
  -- In the local Artinian ring `B_P` the image of `x - c P` lies in the maximal ideal, so it is
  -- nilpotent, and so is multiplication by it.
  have hnil := Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P.asIdeal)
      P.asIdeal _).mpr (hc P))
  convert hnil.map (Algebra.lmul K (Localization.AtPrime P.asIdeal)) using 1
  ext y
  simp [e, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

/-- Let `B` be a finite-dimensional commutative algebra over a field `K` and `x : B`. If `x` is
congruent to the scalar `c P` modulo every prime ideal `P` of `B`, then the trace of `x` over `K`
is `∑ P, dim B_P • c P`, with `B_P` the localization of `B` at `P`. -/
theorem trace_eq_sum_of_sub_mem (x : B) (c : PrimeSpectrum B → K)
    (hc : ∀ P, x - algebraMap K B (c P) ∈ P.asIdeal) :
    Algebra.trace K B x = ∑ P, Module.finrank K (Localization.AtPrime P.asIdeal) • c P := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_neg_charpoly_nextCoeff,
    charpoly_lmul_eq_prod_of_sub_mem x c hc,
    Monic.nextCoeff_prod _ _ fun P _ ↦ (monic_X_sub_C _).pow _]
  simp [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C]

end IsArtinianRing

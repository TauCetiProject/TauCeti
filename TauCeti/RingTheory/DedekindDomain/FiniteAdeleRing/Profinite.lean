/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.ProfiniteRing
import Mathlib.Topology.Separation.Hausdorff

/-!
# Profiniteness of the integral finite adeles

For a Dedekind domain `R` with fraction field `K`, the integral finite adeles
`Ô = IsDedekindDomain.FiniteAdeleRing.integralAdeles R K` form a topological ring whose
neighbourhoods of `0` have the completed ideals `NÔ` (`N ≠ ⊥`) as a basis
(`hasBasis_nhds_zero_completedIdeal`). When `R` has characteristic zero and finite quotients by
nonzero ideals (for instance, the ring of integers `𝓞 E` of a number field `E`), the principal
ideals `MÔ` (`M : ℕ`, `M ≠ 0`) already form a basis of open neighbourhoods of `0` in `Ô`
(`hasBasis_nhds_zero_span_natCast`).

Because `Ô` is Hausdorff (as a subring of the restricted product of the Hausdorff adic completions),
the intersection of the ideals `MÔ` for `M ≠ 0` is trivial. Together with compactness of `Ô` when
every local integer ring `𝒪_v` is compact (`compactSpace_integralAdeles`), this yields the
`TauCeti.IsProfiniteRing` instance on `Ô`, matching the algebraic ultrafilter limit
`TauCeti.IsProfiniteRing.ultralim` with the topological limit along `Filter.hyperfilter ℕ`.

This connects the integral finite adeles directly to the profinite Hilbert 90 theorems for `GL_n`,
units, and unitary groups (`TauCeti.RingTheory.Hilbert90.Profinite`,
`TauCeti.RingTheory.Hilbert90.Unitary`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isProfiniteRing_integralAdeles`: `Ô` satisfies
  `TauCeti.IsProfiniteRing` whenever `R` has characteristic zero, finite quotients, and compact
  local integer rings.
* `IsDedekindDomain.FiniteAdeleRing.tendsto_ultralim_integralAdeles` and
  `IsDedekindDomain.FiniteAdeleRing.ultralim_eq_lim_integralAdeles`: the algebraic ultrafilter
  limit on `Ô` agrees with the topological limit along `Filter.hyperfilter ℕ`.

## Attribution

`IsDedekindDomain.FiniteAdeleRing.isProfiniteRing_integralAdeles` and the identification of the
algebraic ultrafilter limit with the topological limit along `Filter.hyperfilter ℕ` generalize
`New.isProfiniteRing_intAdeles` from `src/Lib/GaloisRep/Hilbert90/TameActions.lean` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), from rings of
integers of number fields to arbitrary characteristic-zero Dedekind domains with finite quotients
and compact local integer rings.
-/

public section

open Filter Topology

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The integral finite adeles form a profinite ring.** Whenever `R` is a characteristic-zero
Dedekind domain with finite quotients and compact local integer rings (in particular, the ring of
integers of any number field), `Ô` satisfies `TauCeti.IsProfiniteRing`. -/
instance isProfiniteRing_integralAdeles [CharZero R] [Ring.HasFiniteQuotients R]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    TauCeti.IsProfiniteRing (integralAdeles R K) :=
  TauCeti.IsProfiniteRing.of_compactSpace
    (fun _ hM ↦ (isOpen_span_natCast (R := R) (K := K) hM).mem_nhds (Ideal.zero_mem _))
    fun z hz ↦ by
      by_contra hne
      obtain ⟨M, hM, hsub⟩ := (hasBasis_nhds_zero_span_natCast (R := R) (K := K)).mem_iff.mp
        (isOpen_ne.mem_nhds (Ne.symm hne))
      exact hsub (Ideal.mem_span_singleton.mpr (hz M hM)) rfl

/-- In `Ô`, every sequence converges along `Filter.hyperfilter ℕ` to its algebraic ultrafilter
limit `TauCeti.IsProfiniteRing.ultralim x`. -/
theorem tendsto_ultralim_integralAdeles [CharZero R] [Ring.HasFiniteQuotients R]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (x : ℕ → integralAdeles R K) :
    Tendsto x (hyperfilter ℕ) (𝓝 (TauCeti.IsProfiniteRing.ultralim x)) :=
  TauCeti.IsProfiniteRing.tendsto_ultralim (hasBasis_nhds_zero_span_natCast (R := R) (K := K)) x

/-- On `Ô`, the algebraic ultrafilter limit `TauCeti.IsProfiniteRing.ultralim x` coincides with
the topological limit `lim ((hyperfilter ℕ).map x)`. -/
theorem ultralim_eq_lim_integralAdeles [CharZero R] [Ring.HasFiniteQuotients R]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (x : ℕ → integralAdeles R K) :
    TauCeti.IsProfiniteRing.ultralim x = lim ((hyperfilter ℕ : Filter ℕ).map x) :=
  TauCeti.IsProfiniteRing.ultralim_eq_lim (hasBasis_nhds_zero_span_natCast (R := R) (K := K)) x

end IsDedekindDomain.FiniteAdeleRing

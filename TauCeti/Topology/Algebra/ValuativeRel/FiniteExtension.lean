/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.ValuativeRel.FiniteExtension
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Completeness of finite extensions of adically complete valued fields

A finite compatible extension `L / K` of a valued field whose valuation ring `𝒪[K]` is
`𝓂[K]`-adically complete is complete for its valuation uniformity
(`ValuativeExtension.completeSpace_of_isAdicComplete`), without any discrete-valuation-ring or
separability hypothesis. The algebraic finite-extension results live in
`TauCeti.RingTheory.Valuation.ValuativeRel.FiniteExtension`.

## Main results

* `ValuativeExtension.completeSpace_of_isAdicComplete`: completeness of `L` for its valuation
  uniformity.

## References

* J.-P. Serre, *Local Fields*, Chapter II, §2, Proposition 3.
-/

public section

open ValuativeRel IsLocalRing

/-- A finite compatible extension of a valued field with `𝓂[K]`-adically complete valuation ring
is complete for its valuation uniformity. -/
theorem ValuativeExtension.completeSpace_of_isAdicComplete (K : Type*) [Field K] [ValuativeRel K]
    [IsAdicComplete 𝓂[K] 𝒪[K]] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L] [UniformSpace L]
    [IsUniformAddGroup L] [IsValuativeTopology L] : CompleteSpace L := by
  have : IsAdicComplete 𝓂[L] 𝒪[L] := ValuativeExtension.isAdicComplete_maximalIdeal K
  exact TauCeti.completeSpace_of_isAdicComplete_maximalIdeal L

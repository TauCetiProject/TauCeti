/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers

/-!
# Topology of the integers at a finite set of places

Let `R` be a Dedekind domain with fraction field `K` and `S` a finite set of height one primes of
`R`. The integers `O = ∏_{v ∈ S} 𝒪_v` (`IsDedekindDomain.FiniteAdeleRing.piIntegers K S`) of
`A = ∏_{v ∈ S} K_v` are open in `A`, and their units are open in `O`, because an element of `O` is
a unit exactly when its reduction (`IsDedekindDomain.FiniteAdeleRing.piIntegersResidue`) is, and
the reduction is locally constant. `O` is compact when every `𝒪_v` is, as for a number field.
With the valuation pair property of `O` in `A` and the finiteness of its maximal spectrum
(`IsDedekindDomain.FiniteAdeleRing.finite_maximalSpectrum_piIntegers`), these are the conditions
on the integers of `A` under which a linear functional of matrix functions over `A`, equivariant
for `GL_n(A)`, factors through the same-section partner
(`TauCeti.sameSectionPairs.exists_linear_factor`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isOpen_piIntegers`,
  `IsDedekindDomain.FiniteAdeleRing.isCompact_piIntegers`: for finite `S`, `O` is open in `A`, and
  it is compact when every `𝒪_v` is.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_setOf_isUnit_piIntegers`: for finite `S`, the units of
  `O` form an open subset of `O`.

## References

These are the properties of the integers of `∏_{v ∈ S} K_v` used with
`New.sameSectionPairs.exists_linear_factor` in `New.Exchange.exists_linear_thetaLarge` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- `∏_{v ∈ S} 𝒪_v` is the product of the sets `𝒪_v`. -/
theorem coe_piIntegers_eq_pi : (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) =
    Set.univ.pi fun v : S ↦ (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) := by
  ext x
  simp

variable {K S}

/-- For a finite set `S`, `∏_{v ∈ S} 𝒪_v` is open in `∏_{v ∈ S} K_v`. -/
theorem isOpen_piIntegers (hS : S.Finite) :
    IsOpen (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) := by
  have := hS.to_subtype
  rw [coe_piIntegers_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Valued.isOpen_valuationSubring _

/-- `∏_{v ∈ S} 𝒪_v` is compact when every `𝒪_v` with `v ∈ S` is, as for the ring of integers of
a number field. -/
theorem isCompact_piIntegers
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] :
    IsCompact (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) := by
  rw [coe_piIntegers_eq_pi]
  exact isCompact_univ_pi fun v ↦ isCompact_iff_compactSpace.2 inferInstance

/-- For a finite set `S`, the units of `∏_{v ∈ S} 𝒪_v` form an open subset. -/
theorem isOpen_setOf_isUnit_piIntegers (hS : S.Finite) :
    IsOpen {x : piIntegers K S | IsUnit x} := by
  simp_rw [← isUnit_map_iff (piIntegersResidue K S)]
  exact isLocallyConstant_piIntegersResidue hS {y | IsUnit y}

end IsDedekindDomain.FiniteAdeleRing

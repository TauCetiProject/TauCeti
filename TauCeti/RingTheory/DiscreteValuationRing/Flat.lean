/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Valuation.Extension

/-!
# Flat extensions of discrete valuation rings

Let `S` be a Noetherian local domain over a discrete valuation ring `R` whose uniformizer
generates the maximal ideal of `S`. If `S` is flat over `R`, then `S` is a discrete valuation
ring. Conversely, if `S` is a discrete valuation ring, then it is faithfully flat over `R`.
-/

public section

open IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S]

/-- **A flat unramified local extension of a discrete valuation ring is a discrete valuation
ring.** If `S` is a Noetherian local domain, flat over the discrete valuation ring `R`, and the
maximal ideal of `R` generates the maximal ideal of `S`, then `S` is a discrete valuation ring.
That `S` is a domain is automatic, by `TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq`
and `TauCeti.IsRegularLocalRing.isDomain`. -/
theorem of_flat_of_map_maximalIdeal_eq [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [Module.Flat R S] (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    IsDiscreteValuationRing S := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hS : maximalIdeal S = Ideal.span {algebraMap R S π} := by
    rw [← h, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  -- `π` is a nonzerodivisor of `R`, so multiplication by it is injective on the flat module `S`.
  have hπS : algebraMap R S π ≠ 0 := fun h0 ↦ by
    have hreg : IsSMulRegular S π :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
    exact one_ne_zero (hreg (by simp [Algebra.smul_def, h0] : π • (1 : S) = π • 0))
  have hfield : ¬IsField S := fun hS' ↦ hπS <| by
    have : maximalIdeal S = ⊥ := (isField_iff_maximalIdeal_eq.mp hS')
    rw [hS, Ideal.span_singleton_eq_bot] at this
    exact this
  have hprin : (maximalIdeal S).IsPrincipal := ⟨⟨_, hS⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S hfield).out 1 5).mpr hprin

/-- **A uniformizer remains a uniformizer in an unramified extension.** If `R → S` is a
homomorphism of discrete valuation rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, then every uniformizer of `R` maps to a uniformizer of `S`. -/
theorem irreducible_algebraMap_of_map_maximalIdeal_eq [IsDomain S] [IsDiscreteValuationRing S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) {π : R} (hπ : Irreducible π) :
    Irreducible (algebraMap R S π) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← h, hπ.maximalIdeal_eq,
    Ideal.map_span, Set.image_singleton]

variable [IsDomain S] [IsDiscreteValuationRing S]

/-- A map of discrete valuation rings preserving a uniformizer is faithfully flat. -/
theorem faithfullyFlat_of_map_maximalIdeal_eq
    (hm : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) : Module.FaithfullyFlat R S := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  have hinj := injective_of_map_ne_zero (algebraMap R S) hπ
    (irreducible_algebraMap_of_map_maximalIdeal_eq hm hπ).ne_zero
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae _).out 1 3).mpr hm.le
  exact RingHom.faithfullyFlat_algebraMap_iff.mp
    (RingHom.FaithfullyFlat.of_injective_of_isLocalHom hinj)

end TauCeti.IsDiscreteValuationRing

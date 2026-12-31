/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Maximal ideals and closed-fibre quotients

A map from a local ring is local if its closed-fibre quotient is nontrivial. For a local map
between local rings, the images of generators of the source maximal ideal together with lifts of
generators of the closed-fibre maximal ideal generate the target maximal ideal.

The generation argument is adapted from [Axiom Math's `MMP`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/RegularLocalRing/FlatRegularParameters.lean#L59-L112).
-/

public section

open IsLocalRing Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]

/-- A homomorphism from a local ring is local if its closed-fibre quotient is nontrivial. The
target need not be local. -/
theorem RingHom.isLocalHom_of_nontrivial_quotient_map_maximalIdeal (f : R →+* S)
    [Nontrivial (S ⧸ (maximalIdeal R).map f)] : IsLocalHom f := by
  have h : (maximalIdeal R).map f ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  -- If a nonunit `r` maps to a unit, then that unit lies in `𝔪_R S`, which is therefore `S`.
  exact ⟨fun r hr ↦ by_contra fun hru ↦
    h (eq_top_of_isUnit_mem _ (mem_map_of_mem f ((mem_maximalIdeal r).mpr hru)) hr)⟩

namespace TauCeti.IsLocalRing

variable [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]

local notation "J" => Ideal.map (algebraMap R S) (maximalIdeal R)

/-- Base maximal-ideal generators followed by lifts of generators of the maximal ideal
of the closed-fibre quotient generate the target maximal ideal. -/
theorem ofList_map_append_eq_maximalIdeal_of_quotient {a : List R} {b : List S}
    (ha : ofList a = maximalIdeal R)
    (hb : ofList (b.map (Ideal.Quotient.mk J)) = (maximalIdeal S).map (Ideal.Quotient.mk J)) :
    ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S := by
  rw [← Ideal.map_ofList] at hb
  have h := congrArg (Ideal.comap (Ideal.Quotient.mk J)) hb
  rw [Ideal.ofList_append, ← Ideal.map_ofList, ha]
  simpa only [Ideal.comap_map_quotientMk, sup_of_le_right (map_maximalIdeal_le (algebraMap R S))]
    using h

end TauCeti.IsLocalRing

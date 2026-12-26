/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.StrictHenselization
public import TauCeti.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Flat
import TauCeti.RingTheory.LocalRing.RingHom.Subalgebra

/-!
# Strict henselizations of discrete valuation rings

The strict henselization of a discrete valuation ring is again a discrete valuation ring,
and every uniformizer of the base remains a uniformizer. More generally, the results hold
for the colimit of étale neighbourhoods pointed in any field through a local map, without
assuming that the field is separably closed or algebraic over the residue field.

Regularity of the pointed étale colimit supplies the domain property. Its Noetherianity,
flatness over the base, and the equality of its maximal ideal with the extension of the
base maximal ideal then give the discrete valuation ring structure and preservation of
uniformizers. For a separable closure of the residue field, this constructs the discrete
valuation ring underlying the strictly henselian trait, with no completion involved.

## Main results

* `TauCeti.StrictHenselization.isDiscreteValuationRing_algebra`: the pointed étale colimit of
  a discrete valuation ring is a discrete valuation ring.
* `TauCeti.StrictHenselization.irreducible_algebraMap`: a uniformizer remains a uniformizer
  in this extension.
* `TauCeti.StrictHenselization.algebraMap_injective`: the map from this extension to an algebra
  `S` is injective when `R → S` is.
* `TauCeti.StrictHenselization.isStrictlyHenselianLocalRing_range_toAlgHom`,
  `TauCeti.StrictHenselization.isLocalHom_algebraMap_range_toAlgHom`: when `R → S` is injective,
  the image in `S` of the strict henselization of `R` is strictly henselian, and the map from `R`
  to it is local.

## References

* [Stacks Project, Tag 0AP3](https://stacks.math.columbia.edu/tag/0AP3), discrete valuation
  rings and their strict henselizations.
-/

public section

universe u

namespace TauCeti.StrictHenselization

variable (R Ω : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field Ω] [Algebra R Ω] [IsLocalHom (algebraMap R Ω)]

/-- The colimit of the étale neighbourhoods of a discrete valuation ring pointed in a field
through a local map is a discrete valuation ring. In particular, the strict henselization
of a discrete valuation ring is a discrete valuation ring. -/
@[stacks 0AP3 "strict henselization"]
instance isDiscreteValuationRing_algebra : IsDiscreteValuationRing (algebra R Ω) :=
  IsDiscreteValuationRing.of_flat_of_map_maximalIdeal_eq (maximalIdeal_eq_map R Ω).symm

/-- A uniformizer of a discrete valuation ring remains a uniformizer in its pointed étale
colimit, in particular in its strict henselization. -/
theorem irreducible_algebraMap {π : R} (hπ : Irreducible π) :
    Irreducible (algebraMap R (algebra R Ω) π) :=
  IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq
    (maximalIdeal_eq_map R Ω).symm hπ

/-- Let `S` be an algebra over the pointed étale colimit of a discrete valuation ring `R`, for
instance over the strict henselization of `R`. If `R → S` is injective, so is the map from the
colimit to `S`. -/
theorem algebraMap_injective (S : Type*) [Semiring S] [Algebra R S] [Algebra (algebra R Ω) S]
    [IsScalarTower R (algebra R Ω) S] [FaithfulSMul R S] :
    Function.Injective (algebraMap (algebra R Ω) S) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine TauCeti.IsDiscreteValuationRing.injective_of_not_isNilpotent_map _
    (irreducible_algebraMap R Ω hπ) ?_
  rw [← IsScalarTower.algebraMap_apply,
    IsNilpotent.map_iff (FaithfulSMul.algebraMap_injective R S), isNilpotent_iff_eq_zero]
  exact hπ.ne_zero

section Range

open _root_.IsLocalRing

omit [IsLocalHom (algebraMap R Ω)]

variable [Algebra (ResidueField R) Ω] [IsScalarTower R (ResidueField R) Ω]

/-- Let `S` be an algebra over the strict henselization of a discrete valuation ring `R`, at a
separable closure `Ω` of its residue field. If `R → S` is injective, the image of the strict
henselization in `S` is strictly henselian. -/
instance isStrictlyHenselianLocalRing_range_toAlgHom [IsSepClosure (ResidueField R) Ω]
    (S : Type*) [CommRing S] [Algebra R S] [Algebra (algebra R Ω) S]
    [IsScalarTower R (algebra R Ω) S] [FaithfulSMul R S] :
    IsStrictlyHenselianLocalRing (IsScalarTower.toAlgHom R (algebra R Ω) S).range :=
  have : IsLocalHom (algebraMap R Ω) :=
    IsScalarTower.algebraMap_eq R (ResidueField R) Ω ▸ inferInstance
  AlgHom.isStrictlyHenselianLocalRing_range _ <| by
    simpa only [IsScalarTower.coe_toAlgHom'] using algebraMap_injective R Ω S

/-- Let `S` be an algebra over the pointed étale colimit of a discrete valuation ring `R` at an
extension `Ω` of its residue field, for instance over the strict henselization of `R`. If `R → S`
is injective, the map from `R` to the image of the colimit in `S` reflects units. -/
instance isLocalHom_algebraMap_range_toAlgHom
    (S : Type*) [Semiring S] [Algebra R S] [Algebra (algebra R Ω) S]
    [IsScalarTower R (algebra R Ω) S] [FaithfulSMul R S] :
    IsLocalHom (algebraMap R (IsScalarTower.toAlgHom R (algebra R Ω) S).range) :=
  have : IsLocalHom (algebraMap R Ω) :=
    IsScalarTower.algebraMap_eq R (ResidueField R) Ω ▸ inferInstance
  AlgHom.isLocalHom_algebraMap_range _ <| by
    simpa only [IsScalarTower.coe_toAlgHom'] using algebraMap_injective R Ω S

end Range

end TauCeti.StrictHenselization

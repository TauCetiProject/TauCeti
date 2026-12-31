/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.LocalField
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Chevalley
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# The spherical line of an irreducible representation of a split Chevalley group

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, and `𝒢` the split semisimple
Chevalley group scheme over `ℤ` of a Chevalley datum, of any type and any isogeny class. The
subgroup `𝒢(𝒪)` of `𝒢(F)` is compact and open
(`TauCeti.DynkinType.ChevalleyDatum.isCompact_range_map_integer`,
`TauCeti.DynkinType.ChevalleyDatum.isOpen_range_map_integer`). The Hecke algebra of
`(𝒢(F), 𝒢(𝒪))` is commutative by Gelfand's trick for the Chevalley involution
(`TauCeti.DynkinType.ChevalleyDatum.isMulCommutative_heckeAlgebraLevel`). So the
`𝒢(𝒪)`-invariants of an irreducible representation of `𝒢(F)` over an algebraically closed field `k`
of characteristic zero have dimension at most one as soon as they are finite-dimensional
(`TauCeti.HeckeAlgebraLevel.finrank_invariants_le_one`). This is the case for an admissible
representation, and for every irreducible representation when `k` is uncountable. The Satake
transform is not used. Smoothness need not be assumed, because an irreducible representation with a
nonzero `𝒢(𝒪)`-invariant vector is smooth.

The other statements of `TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic`, on the vectors
spanning the invariants and on their Hecke character, apply to `𝒢(𝒪)` directly, because it is
compact open and has invertible pro-order in `k` (`TauCeti.hasUnitProOrder_of_algebra`).

## Main results

All in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `finrank_spherical_le_one`: the bound for an irreducible admissible representation.
* `rank_spherical_le_one_of_uncountable`: over an uncountable field, the bound without
  admissibility.

## References

* J. R. Getz, *An introduction to automorphic representations*, §8, Proposition 8.6.
* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
-/

public section

open Representation ValuativeRel

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The subgroup `𝒢(𝒪)` of `𝒢(F)`. -/
local notation "𝒢𝒪" => MonoidHom.range (GeneralLinear.IntegralPointsPresentation.map
  (pointsPresentation D 𝒪[F]) (pointsPresentation D F) (algebraMap 𝒪[F] F))

variable {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
  (ρ : Representation k (D.points F) V) [ρ.IsIrreducible]

/-- **The spherical line for a split Chevalley group of a local field.** Let `F` be a nonarchimedean
local field and `k` an algebraically closed field of characteristic zero, such as `ℂ`. The
`𝒢(𝒪)`-invariants of an irreducible admissible representation of `𝒢(F)` over `k` have dimension at
most one.

Admissibility is not a hypothesis. The invariants are finite-dimensional if the representation is
admissible (`Representation.IsAdmissible`); if they were infinite-dimensional, `Module.finrank`
would be `0` and the bound would say nothing. -/
theorem finrank_spherical_le_one :
    Module.finrank k (invariants (ρ.comp (𝒢𝒪).subtype)) ≤ 1 :=
  HeckeAlgebraLevel.finrank_invariants_le_one (D.isOpen_range_map_integer F)
    (hasUnitProOrder_of_algebra ℚ)

/-- **The spherical line for a split Chevalley group of a local field, without admissibility.** Let
`F` be a nonarchimedean local field and `k` an uncountable algebraically closed field of
characteristic zero, such as `ℂ`. The `𝒢(𝒪)`-invariants of every irreducible representation of
`𝒢(F)` over `k` have dimension at most one, so in particular they are finite-dimensional. -/
theorem rank_spherical_le_one_of_uncountable [Uncountable k] :
    Module.rank k (invariants (ρ.comp (𝒢𝒪).subtype)) ≤ 1 :=
  have : SecondCountableTopology (D.points F) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := QuotientGroup.countable_of_isOpen (D.isOpen_range_map_integer F)
  HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable (D.isOpen_range_map_integer F)
    (hasUnitProOrder_of_algebra ℚ)

end TauCeti.DynkinType.ChevalleyDatum

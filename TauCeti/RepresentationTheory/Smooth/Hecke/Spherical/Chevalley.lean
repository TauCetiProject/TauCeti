/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Chevalley
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix

/-!
# The spherical line of an irreducible representation of a split Chevalley group

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, and `𝒢` the split semisimple
Chevalley group scheme over `ℤ` of a Chevalley datum, of any type and any isogeny class. The
subgroup `𝒢(𝒪)` of `𝒢(F)` is compact and open. The Hecke algebra of `(𝒢(F), 𝒢(𝒪))` is commutative
by Gelfand's trick for the Chevalley involution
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

* `isOpen_range_map_integer`, `isCompact_range_map_integer`: `𝒢(𝒪)` is a compact open subgroup of
  `𝒢(F)`.
* `isGelfandPair_range_map_integer`: `(𝒢(F), 𝒢(𝒪))` is a Gelfand pair.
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
  (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The subgroup `𝒢(𝒪)` of `𝒢(F)`. -/
local notation "𝒢𝒪" => MonoidHom.range (GeneralLinear.IntegralPointsPresentation.map
  (pointsPresentation D 𝒪[F]) (pointsPresentation D F) (algebraMap 𝒪[F] F))

/-- `𝒢(𝒪)` is open in `𝒢(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_range_map_integer : IsOpen (𝒢𝒪 : Set (D.points F)) :=
  GeneralLinear.IntegralPointsPresentation.isOpen_range_map _ _
    (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal

/-- `𝒢(𝒪)` is a compact subset of `𝒢(F)` for a nonarchimedean local field `F`. -/
theorem isCompact_range_map_integer : IsCompact (𝒢𝒪 : Set (D.points F)) :=
  GeneralLinear.IntegralPointsPresentation.isCompact_range_map _ _ continuous_subtypeVal

/-- `𝒢(𝒪)` is a compact group for a nonarchimedean local field `F`. -/
instance compactSpace_range_map_integer : CompactSpace 𝒢𝒪 :=
  isCompact_iff_compactSpace.1 (D.isCompact_range_map_integer F)

/-- `𝒢(𝒪)` is commensurated by `𝒢(F)` for a nonarchimedean local field `F`, so every double coset of
it is a finite union of left cosets. -/
instance isHeckeTriple_range_map_integer : IsHeckeTriple (⊤ : Submonoid (D.points F)) 𝒢𝒪 𝒢𝒪 :=
  .top_of_isCompact_of_isOpen (D.isCompact_range_map_integer F) (D.isOpen_range_map_integer F)

open MeasureTheory in
/-- **`(𝒢(F), 𝒢(𝒪))` is a Gelfand pair** for a nonarchimedean local field `F`: convolution of
continuous compactly supported functions on `𝒢(F)` that are invariant under left and right
translation by `𝒢(𝒪)` is commutative, for every Haar measure. -/
theorem isGelfandPair_range_map_integer [MeasurableSpace (D.points F)] [BorelSpace (D.points F)]
    (μ : Measure (D.points F)) [μ.IsHaarMeasure] : μ.IsGelfandPair 𝒢𝒪 :=
  Measure.isGelfandPair_of_antiAut μ _ (σ := fun g ↦ D.chevalleyInvolution F g⁻¹)
    ((D.continuous_chevalleyInvolution F).comp continuous_inv) (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) D.exists_chevalleyInvolution_inv_eq_mul_mul

variable {F} {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
  (ρ : Representation k (D.points F) V) [hρ : ρ.IsIrreducible]

/-- **The spherical line for a split Chevalley group of a local field.** Let `F` be a nonarchimedean
local field and `k` an algebraically closed field of characteristic zero, such as `ℂ`. The
`𝒢(𝒪)`-invariants of an irreducible admissible representation of `𝒢(F)` over `k` have dimension at
most one.

Admissibility is not a hypothesis. The invariants are finite-dimensional if the representation is
admissible (`Representation.IsAdmissible`); if they were infinite-dimensional, `Module.finrank`
would be `0` and the bound would say nothing. -/
theorem finrank_spherical_le_one :
    Module.finrank k (invariants (ρ.comp (𝒢𝒪).subtype)) ≤ 1 := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp (𝒢𝒪).subtype)) with _ | _
  · simp [Module.finrank_zero_of_subsingleton]
  · have := hρ.isSmooth_of_nontrivial_invariants (D.isOpen_range_map_integer F)
    exact HeckeAlgebraLevel.finrank_invariants_le_one (D.isOpen_range_map_integer F)
      (hasUnitProOrder_of_algebra ℚ)

/-- **The spherical line for a split Chevalley group of a local field, without admissibility.** Let
`F` be a nonarchimedean local field and `k` an uncountable algebraically closed field of
characteristic zero, such as `ℂ`. The `𝒢(𝒪)`-invariants of every irreducible representation of
`𝒢(F)` over `k` have dimension at most one, so in particular they are finite-dimensional. -/
theorem rank_spherical_le_one_of_uncountable [Uncountable k] :
    Module.rank k (invariants (ρ.comp (𝒢𝒪).subtype)) ≤ 1 := by
  rcases subsingleton_or_nontrivial (invariants (ρ.comp (𝒢𝒪).subtype)) with _ | _
  · simp [rank_subsingleton']
  · have := hρ.isSmooth_of_nontrivial_invariants (D.isOpen_range_map_integer F)
    have : SecondCountableTopology (D.points F) :=
      Topology.IsInducing.subtypeVal.secondCountableTopology
    exact HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable (D.isOpen_range_map_integer F)
      (hasUnitProOrder_of_algebra ℚ) fun _ hW ↦ QuotientGroup.countable_of_isOpen hW

end TauCeti.DynkinType.ChevalleyDatum

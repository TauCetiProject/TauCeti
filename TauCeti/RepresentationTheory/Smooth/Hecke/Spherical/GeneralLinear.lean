/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The spherical line of an irreducible representation of `GL_n`

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, and `k` an algebraically closed
field of characteristic zero. The Hecke algebra of `(GL_n(F), GL_n(𝒪))` is commutative by Gelfand's
trick (`HeckeRing.GLn.isMulCommutative_heckeAlgebraLevel_integralGL`), so the `GL_n(𝒪)`-invariants
of an irreducible smooth representation of `GL_n(F)` over `k` have dimension at most one as soon as
they are finite-dimensional (`TauCeti.HeckeAlgebraLevel.finrank_invariants_le_one`). This is the
case for an admissible representation, and for every irreducible smooth representation when `k` is
uncountable.

The bound holds more generally for the integral points over any compact open valuation subring `𝒪`
of a topological field, and in every characteristic in which `GL_n(𝒪)` has invertible pro-order.

## Main results

* `HeckeRing.GLn.compactSpace_integralGL`: `GL_n(𝒪)` is compact.
* `HeckeRing.GLn.finrank_invariants_integralGL_le_one`,
  `HeckeRing.GLn.rank_invariants_integralGL_le_one_of_uncountable`: the bound for a compact open
  valuation subring.
* `HeckeRing.GLn.finrank_spherical_le_one`: the bound for an irreducible admissible representation
  of `GL_n` of a nonarchimedean local field.
* `HeckeRing.GLn.rank_spherical_le_one_of_uncountable`: over an uncountable field, the bound
  without admissibility.

## References

* J. R. Getz, *An introduction to automorphic representations*, §8, Proposition 8.6.
-/

public section

open Matrix Representation TauCeti ValuativeRel

namespace HeckeRing.GLn

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

section ValuationSubring

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {O : ValuationSubring F} [CompactSpace O]

/-- `GL_n(𝒪)` is a compact group when `𝒪` is a compact open valuation subring of `F`. -/
theorem compactSpace_integralGL (hO : IsOpen (O : Set F)) : CompactSpace (integralGL O F n) :=
  isCompact_iff_compactSpace.1 (O.isCompact_range_generalLinearGroup_map n hO)

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL n F) V} [IsSmooth ρ] [ρ.IsIrreducible]

/-- **The spherical line for `GL_n` over a compact open valuation subring.** Let `𝒪` be a compact
open valuation subring of a topological field `F`, and `k` an algebraically closed field in which
`GL_n(𝒪)` has invertible pro-order. If the `GL_n(𝒪)`-invariants of an irreducible smooth
representation of `GL_n(F)` over `k` are finite-dimensional, they have dimension at most one. In the
infinite-dimensional case `Module.finrank` is `0` and the bound says nothing. -/
theorem finrank_invariants_integralGL_le_one (hO : IsOpen (O : Set F))
    (hU : HasUnitProOrder k (integralGL O F n)) :
    Module.finrank k (invariants (ρ.comp (integralGL O F n).subtype)) ≤ 1 :=
  have := compactSpace_integralGL (n := n) hO
  have ho := O.isOpen_range_generalLinearGroup_map n hO
  have := IsHeckeTriple.top_of_isCompact_of_isOpen (U := integralGL O F n)
    (O.isCompact_range_generalLinearGroup_map n hO) ho
  have := isMulCommutative_heckeAlgebraLevel_integralGL (n := n) (A := k) O
  HeckeAlgebraLevel.finrank_invariants_le_one ho hU

/-- **The spherical line for `GL_n`, uncountable field.** Over an uncountable algebraically closed
field, and for a second countable field `F`, the bound of
`HeckeRing.GLn.finrank_invariants_integralGL_le_one` holds for every irreducible smooth
representation, with no finiteness assumed. -/
theorem rank_invariants_integralGL_le_one_of_uncountable [SecondCountableTopology F] [Uncountable k]
    (hO : IsOpen (O : Set F)) (hU : HasUnitProOrder k (integralGL O F n)) :
    Module.rank k (invariants (ρ.comp (integralGL O F n).subtype)) ≤ 1 :=
  have := compactSpace_integralGL (n := n) hO
  have ho := O.isOpen_range_generalLinearGroup_map n hO
  have := IsHeckeTriple.top_of_isCompact_of_isOpen (U := integralGL O F n)
    (O.isCompact_range_generalLinearGroup_map n hO) ho
  have := isMulCommutative_heckeAlgebraLevel_integralGL (n := n) (A := k) O
  have : SecondCountableTopology (Matrix n n F) :=
    inferInstanceAs (SecondCountableTopology (n → n → F))
  HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable ho hU
    fun _ hW ↦ QuotientGroup.countable_of_isOpen hW

end ValuationSubring

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup V] [Module k V]
  (ρ : Representation k (GL n F) V) [ρ.IsIrreducible]

/-- **The spherical line for `GL_n` of a local field.** Let `F` be a nonarchimedean local field and
`k` an algebraically closed field of characteristic zero, such as `ℂ`. The `GL_n(𝒪[F])`-invariants
of an irreducible admissible representation of `GL_n(F)` over `k` have dimension at most one.

Only smoothness is assumed. The invariants are finite-dimensional if the representation is
admissible (`Representation.IsAdmissible`); if they were infinite-dimensional, `Module.finrank`
would be `0` and the bound would say nothing. -/
theorem finrank_spherical_le_one [IsSmooth ρ] :
    Module.finrank k (invariants (ρ.comp (integralGL 𝒪[F] F n).subtype)) ≤ 1 := by
  rw [integralGL_integer_eq]
  have : CompactSpace (valuation F).valuationSubring := inferInstanceAs (CompactSpace 𝒪[F])
  have hO := (valuation F).isOpen_valuationSubring
  have := compactSpace_integralGL (n := n) hO
  exact finrank_invariants_integralGL_le_one hO (hasUnitProOrder_of_algebra ℚ)

/-- **The spherical line for `GL_n` of a local field, without admissibility.** Let `F` be a
nonarchimedean local field and `k` an uncountable algebraically closed field of characteristic zero,
such as `ℂ`. The `GL_n(𝒪[F])`-invariants of every irreducible smooth representation of `GL_n(F)`
over `k` have dimension at most one, so in particular they are finite-dimensional. -/
theorem rank_spherical_le_one_of_uncountable [Uncountable k] [IsSmooth ρ] :
    Module.rank k (invariants (ρ.comp (integralGL 𝒪[F] F n).subtype)) ≤ 1 := by
  rw [integralGL_integer_eq]
  have : CompactSpace (valuation F).valuationSubring := inferInstanceAs (CompactSpace 𝒪[F])
  have hO := (valuation F).isOpen_valuationSubring
  have := compactSpace_integralGL (n := n) hO
  exact rank_invariants_integralGL_le_one_of_uncountable hO (hasUnitProOrder_of_algebra ℚ)

end LocalField

end HeckeRing.GLn

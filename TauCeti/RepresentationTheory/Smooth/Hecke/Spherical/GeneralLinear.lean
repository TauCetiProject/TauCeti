/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Ring.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The spherical line of an irreducible representation of `GL_n`

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, and `k` an algebraically closed
field of characteristic zero. The Hecke algebra of `(GL_n(F), GL_n(𝒪))` is commutative by Gelfand's
trick (`Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`), so the
`GL_n(𝒪)`-invariants of an irreducible smooth representation of `GL_n(F)` over `k` have dimension at
most one as soon as they are finite-dimensional
(`TauCeti.HeckeAlgebraLevel.finrank_invariants_le_one`). This is the case for an admissible
representation, and for every irreducible smooth representation when `k` is uncountable.

The subgroup `GL_n(𝒪)` is compact open of invertible pro-order in `k`
(`HeckeRing.GLn.isOpen_integralGL_integer`, `TauCeti.hasUnitProOrder_of_algebra`), so
the other statements of `TauCeti.RepresentationTheory.Smooth.Hecke.Spherical.Basic`, on the vectors
spanning the invariants and on their Hecke character, apply to it directly.

These results are cases of statements for an open embedding `R → F` of a compact Hausdorff
topological ring into a topological field, with `k` of any characteristic in which `GL_n(R)` has
invertible pro-order, when the Hecke algebra of level `GL_n(R)` is commutative. This holds for
instance when `R` is a compact open valuation subring of `F`
(`ValuationSubring.isMulCommutative_heckeAlgebraLevel_integralGL`).

Over a commutative ring in which `GL_n(𝒪)` has invertible pro-order, the generalized Steinberg
representations of `GL_n(F)`, other than the trivial one, have no nonzero `GL_n(𝒪)`-invariants,
since `GL_n(𝒪)` is transitive on the flag varieties.

## Main results

* `HeckeRing.GLn.finrank_invariants_integralGL_le_one`,
  `HeckeRing.GLn.rank_invariants_integralGL_le_one_of_uncountable`: the bounds for a compact ring
  openly embedded in a topological field, with commutative Hecke algebra;
  `HeckeRing.GLn.finrank_invariants_integralGL_eq_one_of_uncountable`: over an uncountable field,
  nonzero invariants are a line.
* `Representation.finrank_spherical_le_one`: the bound for an irreducible admissible representation
  of `GL_n` of a nonarchimedean local field.
* `Representation.rank_spherical_le_one_of_uncountable`: over an uncountable field, the bound
  without admissibility; `Representation.finrank_spherical_eq_one_of_uncountable`: the invariants
  are a line if they are nonzero, and smoothness need not be assumed.
* `TauCeti.invariants_integralGL_generalizedSteinberg_eq_bot`: over a commutative ring in
  which `GL_n(𝒪)` has invertible pro-order, the generalized Steinberg representation of a set of
  simple reflections, not all of them, has no nonzero `GL_n(𝒪)`-invariants.

## References

* J. R. Getz, *An introduction to automorphic representations*, §8, Proposition 8.6.
-/

public section

open HeckeRing.GLn Matrix Representation TauCeti Topology ValuativeRel

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

namespace HeckeRing.GLn

variable {R F : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [CompactSpace R] [Field F] [TopologicalSpace F] [IsTopologicalRing F] [Algebra R F]
  [FiniteStabilizerOrbits (GL n F) (GL n F ⧸ integralGL R F n)]

variable {k V : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [IsMulCommutative (HeckeAlgebraLevel (GL n F) (integralGL R F n) k)]
  {ρ : Representation k (GL n F) V} [IsSmooth ρ] [ρ.IsIrreducible]

/-- **The spherical line for `GL_n` over a compact open subring.** Let `R → F` be an open
embedding of a compact Hausdorff topological ring into a topological field, and `k` an algebraically
closed field in which `GL_n(R)` has invertible pro-order, such that the Hecke algebra of level
`GL_n(R)` over `k` is commutative. If the `GL_n(R)`-invariants of an irreducible smooth
representation of `GL_n(F)` over `k` are finite-dimensional, they have dimension at most one. In the
infinite-dimensional case `Module.finrank` is `0` and the bound says nothing. -/
theorem finrank_invariants_integralGL_le_one (h : IsOpenEmbedding (algebraMap R F))
    (hU : HasUnitProOrder k (integralGL R F n)) :
    Module.finrank k (invariants (ρ.comp (integralGL R F n).subtype)) ≤ 1 :=
  have := compactSpace_integralGL n h.continuous
  HeckeAlgebraLevel.finrank_invariants_le_one (isOpen_integralGL n h) hU

/-- **The spherical line for `GL_n`, uncountable field.** Over an uncountable algebraically closed
field, and for a second countable field `F`, the bound of
`HeckeRing.GLn.finrank_invariants_integralGL_le_one` holds for every irreducible smooth
representation, with no finiteness assumed. -/
theorem rank_invariants_integralGL_le_one_of_uncountable [SecondCountableTopology F] [Uncountable k]
    (h : IsOpenEmbedding (algebraMap R F)) (hU : HasUnitProOrder k (integralGL R F n)) :
    Module.rank k (invariants (ρ.comp (integralGL R F n).subtype)) ≤ 1 :=
  have := compactSpace_integralGL n h.continuous
  HeckeAlgebraLevel.rank_invariants_le_one_of_uncountable (isOpen_integralGL n h) hU
    fun _ hW ↦ QuotientGroup.countable_of_isOpen hW

omit [IsTopologicalRing R] [IsSmooth ρ] in
/-- **The line of `GL_n(R)`-invariants, uncountable field.** Over an uncountable algebraically
closed field, and for a second countable field `F`, the `GL_n(R)`-invariants of an irreducible
representation of `GL_n(F)` are a line if they are nonzero, under the hypotheses on `R` of
`HeckeRing.GLn.finrank_invariants_integralGL_le_one`. Smoothness is not assumed. -/
theorem finrank_invariants_integralGL_eq_one_of_uncountable [SecondCountableTopology F]
    [Uncountable k] (h : IsOpenEmbedding (algebraMap R F))
    (hU : HasUnitProOrder k (integralGL R F n))
    (h0 : invariants (ρ.comp (integralGL R F n).subtype) ≠ ⊥) :
    Module.finrank k (invariants (ρ.comp (integralGL R F n).subtype)) = 1 :=
  have := h.isInducing.isTopologicalRing (algebraMap R F)
  have := compactSpace_integralGL n h.continuous
  HeckeAlgebraLevel.finrank_invariants_eq_one_of_uncountable (isOpen_integralGL n h) hU
    (fun _ hW ↦ QuotientGroup.countable_of_isOpen hW) h0

end HeckeRing.GLn

namespace Representation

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
    Module.finrank k (invariants (ρ.comp (integralGL 𝒪[F] F n).subtype)) ≤ 1 :=
  finrank_invariants_integralGL_le_one (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal
    (hasUnitProOrder_of_algebra ℚ)

/-- **The spherical line for `GL_n` of a local field, without admissibility.** Let `F` be a
nonarchimedean local field and `k` an uncountable algebraically closed field of characteristic zero,
such as `ℂ`. The `GL_n(𝒪[F])`-invariants of every irreducible smooth representation of `GL_n(F)`
over `k` have dimension at most one, so in particular they are finite-dimensional. -/
theorem rank_spherical_le_one_of_uncountable [Uncountable k] [IsSmooth ρ] :
    Module.rank k (invariants (ρ.comp (integralGL 𝒪[F] F n).subtype)) ≤ 1 :=
  rank_invariants_integralGL_le_one_of_uncountable
    (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal (hasUnitProOrder_of_algebra ℚ)

/-- **The spherical line of an unramified representation of `GL_n`.** Let `F` be a nonarchimedean
local field and `k` an uncountable algebraically closed field of characteristic zero, such as `ℂ`.
If an irreducible representation of `GL_n(F)` over `k` has a nonzero vector fixed by `GL_n(𝒪[F])`,
then the fixed vectors form a line. Smoothness is not a hypothesis, since it follows from the
existence of such a vector. -/
theorem finrank_spherical_eq_one_of_uncountable [Uncountable k]
    (h : invariants (ρ.comp (integralGL 𝒪[F] F n).subtype) ≠ ⊥) :
    Module.finrank k (invariants (ρ.comp (integralGL 𝒪[F] F n).subtype)) = 1 :=
  finrank_invariants_integralGL_eq_one_of_uncountable
    (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal (hasUnitProOrder_of_algebra ℚ) h

end Representation

namespace TauCeti

/-- **Generalized Steinberg representations have no spherical vector.** Let `M` be a module over a
commutative ring `R` in which `GL_{n+1}(𝒪[F])` has invertible pro-order. For a proper subset `J` of
the simple reflections of `GL_{n+1}(F)`, the representation `Sp_J(M)` has no nonzero
`GL_{n+1}(𝒪[F])`-fixed vector. -/
theorem invariants_integralGL_generalizedSteinberg_eq_bot {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {J : Set (glTitsSystem F n).simple} (hJ : J ≠ Set.univ)
    (hK : HasUnitProOrder R (integralGL 𝒪[F] F (Fin (n + 1)))) :
    invariants (((glTitsSystem F n).generalizedSteinberg R M J).comp
      (integralGL 𝒪[F] F (Fin (n + 1))).subtype) = ⊥ := by
  refine TitsSystem.invariants_generalizedSteinberg_eq_bot hJ hK
    (Set.eq_univ_of_forall fun g ↦ ?_)
  obtain ⟨a, ha, p, hp, rfl⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup id g
  rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id,
    ← glTitsSystem_subgroupB] at hp
  exact Set.mul_mem_mul ha ((glTitsSystem F n).subgroupB_le_standardParabolic J hp)

end TauCeti

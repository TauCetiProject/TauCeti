/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.CentralCharacter
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.RepresentationTheory.Smooth.Schur
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Topology.Instances.Matrix

/-!
# Central characters of representations of the points of an algebraic group

Let `G = Spec H` be an affine group scheme of finite type over a commutative ring `K`, and let `R`
be a second countable topological `K`-algebra, for instance a nonarchimedean local field `F ⊇ K`, or
the finite adele ring of a number field `K`. The group `G(R)` with the point topology is second
countable, so `G(R) ⧸ U` is countable for every open subgroup `U`. Schur's lemma for smooth
representations then applies to `G(R)` over an uncountable algebraically closed field `k`, such as
`ℂ`: the endomorphisms of an irreducible smooth representation are the scalars, and, if `H` is
projective over `K` (automatic when `K` is a field), the points `Z(R)` of the centre `Z` of `G` act
through a smooth character. No admissibility is assumed, and `G` need not be reductive or connected.

The points `Z(R)` are `TauCeti.CommHopfAlgCat.centerPointsSubgroup H (CommAlgCat.of K R)`, the
universally central points. They lie in the centre of the abstract group `G(R)`, on all of which
`Representation.IsIrreducible.existsUnique_centralCharacter_of_isSmooth` gives a character.

For `GL n R` with the topology of units of the matrix ring, the corresponding character is one of
`Rˣ`, through the scalar matrices.

## Main results

* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isSmooth_points`: Schur's
  lemma for the smooth representations of `G(R)`.
* `Representation.IsIrreducible.existsUnique_character_centerPointsSubgroup`: the central character
  `Z(R) →* kˣ` of an irreducible smooth representation of `G(R)`, for `H` projective over `K`.
* `Representation.IsIrreducible.existsUnique_character_scalar`: the central character `Rˣ →* kˣ` of
  an irreducible smooth representation of `GL n R`.

## References

* J. N. Bernstein, *Representations of p-adic groups*, lecture notes by K. E. Rumelhart, Harvard
  University, 1992, Chapter I, §4.2, Schur's Lemma.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §2.6.
-/

public section

open TauCeti TauCeti.CommHopfAlgCat

namespace Representation.IsIrreducible

universe u

variable {k V : Type*} [Field k] [IsAlgClosed k] [Uncountable k] [AddCommGroup V] [Module k V]
  {R : Type*} [CommRing R] [TopologicalSpace R] [SecondCountableTopology R]

section Points

variable {K : Type*} [CommRing K] [Algebra K R] [IsTopologicalSemiring R]
  {H : _root_.CommHopfAlgCat.{u} K} [Algebra.FiniteType K H]
  {ρ : Representation k (WithConv (H →ₐ[K] R)) V} [ρ.IsIrreducible] [ρ.IsSmooth]

/-- **Schur's lemma for the points of an algebraic group.** Let `H` be a commutative Hopf algebra
of finite type over `K`, let `R` be a second countable topological `K`-algebra, and let `k` be an
uncountable algebraically closed field. Every intertwining endomorphism of an irreducible smooth
representation over `k` of the group `G(R)` of `R`-points of `G = Spec H` is a scalar. -/
theorem algebraMap_intertwiningMap_bijective_of_isSmooth_points :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) :=
  algebraMap_intertwiningMap_bijective_of_isSmooth fun _ ↦ QuotientGroup.countable_of_isOpen

/-- **The central character for the points of an algebraic group.** Let `H` be a commutative Hopf
algebra over `K`, of finite type and projective as a module, let `Z` be the centre of the group
scheme `G = Spec H`, and let `R` be a second countable topological `K`-algebra. The group `Z(R)`
acts on an irreducible smooth representation of `G(R)` over an uncountable algebraically closed
field through a unique character, and this character is smooth. -/
theorem existsUnique_character_centerPointsSubgroup [Module.Projective K H] :
    ∃! ω : centerPointsSubgroup H (CommAlgCat.of K R) →* kˣ, IsSmoothCharacter ω ∧
      ∀ (z : centerPointsSubgroup H (CommAlgCat.of K R)) (v : V),
        ρ (z : WithConv (H →ₐ[K] R)) v = ω z • v :=
  existsUnique_character_of_forall_mem_center_of_isSmooth
    (fun _ ↦ QuotientGroup.countable_of_isOpen)
    (TauCeti.ContinuousMonoidHom.subgroupSubtype (centerPointsSubgroup H (CommAlgCat.of K R)))
    fun z ↦ HopfAlgebra.center_le_center <|
      (centerPointsSubgroup_eq_center H (CommAlgCat.of K R)).le z.property

end Points

/-- **The central character of an irreducible smooth representation of `GL n R`.** Let `R` be a
second countable commutative topological ring, such as a nonarchimedean local field or the finite
adele ring of a number field. The scalar matrices act on an irreducible smooth representation of
`GL n R` over an uncountable algebraically closed field through a unique character of `Rˣ`, and
this character is smooth. -/
theorem existsUnique_character_scalar {n : Type*} [Fintype n] [DecidableEq n]
    [IsTopologicalRing R] {ρ : Representation k (Matrix.GeneralLinearGroup n R) V}
    [ρ.IsIrreducible] [ρ.IsSmooth] :
    ∃! ω : Rˣ →* kˣ, IsSmoothCharacter ω ∧
      ∀ (a : Rˣ) (v : V), ρ (Matrix.GeneralLinearGroup.scalar n a) v = ω a • v :=
  existsUnique_character_of_forall_mem_center_of_isSmooth
    (fun _ ↦ QuotientGroup.countable_of_isOpen)
    ⟨Matrix.GeneralLinearGroup.scalar n, Matrix.GeneralLinearGroup.continuous_scalar⟩
    fun a ↦ Matrix.GeneralLinearGroup.center_eq_range_scalar.ge ⟨a, rfl⟩

end Representation.IsIrreducible

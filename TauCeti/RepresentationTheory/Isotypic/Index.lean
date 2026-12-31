/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Isotypic.Continuous
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Involution
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The index of an equivariant operator is the sum of the indices of its blocks

Let `G` act on `X` and `Y` by continuous linear maps over a field, and let `T : X → Y` be a
continuous linear map commuting with the actions. If the group algebra is semisimple, `T` is block
diagonal for the isotypic decompositions of `X` and `Y`. When the kernels and cokernels of the
blocks are finite-dimensional, the index `dim ker T - dim coker T` is the sum of the indices of the
blocks (`ContIntertwiningMap.index_eq_sum_isotypicMap`). If `g * g = 1`, `2 ≠ 0` in the field, and
the kernel and cokernel of `T` are finite-dimensional, the index of `T` is the sum of the indices of
its restrictions to the vectors fixed by `g` and to those negated by `g`
(`ContIntertwiningMap.index_eq_index_restrictEigenspace_add`).

The field carries no topology, and beyond these finiteness conditions no operator is assumed to be
Fredholm.
-/

public section

open scoped MonoidAlgebra

namespace ContIntertwiningMap

variable {k G X Y : Type*} [Field k] [Monoid G]
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [Module k X]
  [ContinuousConstSMul k X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [Module k Y]
  [ContinuousConstSMul k Y]
  {π : ContRepresentation k G X} {π' : ContRepresentation k G Y}

/-- **The index of an equivariant operator is the sum of the indices of its isotypic blocks**, over
a finite complete family of irreducible representations, when the blocks have finite-dimensional
kernels and cokernels. -/
theorem index_eq_sum_isotypicMap [IsSemisimpleRing k[G]] {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}
    (hσ : Representation.IsCompleteIrreducibleFamily σ) (T : ContIntertwiningMap π π')
    [∀ i, FiniteDimensional k (T.isotypicMap (σ i)).ker]
    [∀ i, FiniteDimensional k
      (π'.toRepresentation.isotypicComponent (σ i) ⧸ (T.isotypicMap (σ i)).range)] :
    T.toContinuousLinearMap.index = ∑ i, (T.isotypicMap (σ i)).index := by
  rw [← ContinuousLinearMap.index_equiv_comp T.toContinuousLinearMap (π'.isotypicEquivPi hσ),
    T.isotypicEquivPi_comp hσ, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearMap.index_piMap]

/-- If `g * g = 1`, the index of an equivariant operator with finite-dimensional kernel and cokernel
is the sum of the indices of its restrictions to the vectors fixed by `g` and to the vectors negated
by `g`. -/
theorem index_eq_index_restrictEigenspace_add [NeZero (2 : k)] (T : ContIntertwiningMap π π')
    [FiniteDimensional k T.toContinuousLinearMap.ker]
    [FiniteDimensional k (Y ⧸ T.toContinuousLinearMap.range)] {g : G} (hg : g * g = 1) :
    T.toContinuousLinearMap.index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index :=
  T.toContinuousLinearMap.index_eq_index_restrictEigenspace_add
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one]))
    (ContinuousLinearMap.involutive_of_mul_self_eq_one (by rw [← map_mul, hg, map_one])) _

end ContIntertwiningMap

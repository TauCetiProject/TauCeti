/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# The block upper triangular subgroups of `GL ι R` are closed

For a commutative topological ring `R` whose points are closed, the block upper triangular subgroup
`TauCeti.blockTriangularGroup R b` for a ranking `b` of the indices is a closed subset of `GL ι R`,
which carries the topology of `Units`: it is the preimage, under the continuous coercion to
matrices, of the vanishing locus of the entries below the diagonal blocks. In particular this holds
for the upper triangular subgroup `TauCeti.upperTriangularGroup ι R`. So the quotient
`GL ι R ⧸ upperTriangularGroup ι R` is Hausdorff whenever `GL ι R` is a topological group.

## Main results

* `TauCeti.isClosed_blockTriangularGroup`: the instance that the block upper triangular subgroups
  are closed.
* `TauCeti.isClosed_upperTriangularGroup`: the instance that the upper triangular subgroup is
  closed.
* `TauCeti.locallyCompactSpace_upperTriangularGroup`: it is locally compact if `GL ι R` is.
-/

public section

open Matrix

namespace TauCeti

/-- **The block upper triangular subgroups of `GL m R` are closed**: such a subgroup is cut out by
the vanishing of the entries below the diagonal blocks. -/
instance isClosed_blockTriangularGroup {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T1Space R] (b : m → α) :
    IsClosed (blockTriangularGroup R b : Set (GL m R)) := by
  have h : (blockTriangularGroup R b : Set (GL m R)) =
      Units.val ⁻¹' ⋂ (i : m) (j : m) (_ : b j < b i), {M : Matrix m m R | M i j = 0} := by
    ext g
    simp [mem_blockTriangularGroup_iff, BlockTriangular]
  rw [h]
  refine IsClosed.preimage Units.continuous_val
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  exact isClosed_singleton.preimage (continuous_id.matrix_elem i j)

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [CommRing R] [TopologicalSpace R] [T1Space R]

/-- **The upper triangular subgroup of `GL ι R` is closed**: it is cut out by the vanishing of the
entries below the diagonal. -/
instance isClosed_upperTriangularGroup :
    IsClosed (upperTriangularGroup ι R : Set (GL ι R)) := by
  rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  exact isClosed_blockTriangularGroup R id

/-- The upper triangular subgroup is locally compact if `GL ι R` is, for instance over a local
field. -/
instance locallyCompactSpace_upperTriangularGroup [LocallyCompactSpace (GL ι R)] :
    LocallyCompactSpace (upperTriangularGroup ι R) :=
  (isClosed_upperTriangularGroup ι R).locallyCompactSpace

end TauCeti

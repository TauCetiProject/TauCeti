/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Block upper triangular subgroups of `GL m R` are closed

For a commutative topological ring `R` whose points are closed and a ranking `b` of the finite index
type `m`, the block upper triangular subgroup `TauCeti.blockTriangularGroup R b` is a closed subset
of `GL m R`, which carries the topology of `Units`: it is the preimage, under the continuous
coercion to matrices, of the vanishing locus of the entries below the diagonal blocks. So the
quotient `GL m R ⧸ blockTriangularGroup R b` is Hausdorff whenever `GL m R` is a topological group.
The upper triangular subgroup `TauCeti.upperTriangularGroup ι R` is the case of the identity
ranking.

## Main results

* `TauCeti.isClosed_blockTriangularGroup`: the instance that the block upper triangular subgroup is
  closed.
* `TauCeti.locallyCompactSpace_blockTriangularGroup`: it is locally compact if `GL m R` is.
* `TauCeti.isClosed_upperTriangularGroup`: the instance that the upper triangular subgroup is
  closed.
* `TauCeti.locallyCompactSpace_upperTriangularGroup`: it is locally compact if `GL ι R` is.
* `TauCeti.UpperTriangularGroup.continuous_diag`: the projection to the diagonal is continuous, for
  every topology on `R`.
-/

public section

open Matrix

namespace TauCeti

/-- **The block upper triangular subgroup of `GL m R` is closed**: it is cut out by the vanishing of
the entries below the diagonal blocks. -/
instance isClosed_blockTriangularGroup {m α R : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    {b : m → α} [CommRing R] [TopologicalSpace R] [T1Space R] :
    IsClosed (blockTriangularGroup R b : Set (GL m R)) := by
  convert (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j < b i) (0 : Matrix m m R)).preimage
    Units.continuous_val
  ext g
  simp [mem_blockTriangularGroup_iff, BlockTriangular]

/-- The block upper triangular subgroup is locally compact if `GL m R` is, for instance over a local
field. -/
instance locallyCompactSpace_blockTriangularGroup {m α R : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] {b : m → α} [CommRing R] [TopologicalSpace R] [T1Space R]
    [LocallyCompactSpace (GL m R)] : LocallyCompactSpace (blockTriangularGroup R b) :=
  isClosed_blockTriangularGroup.locallyCompactSpace

/-- The block upper triangular subgroup is σ-compact if `GL m R` is, for instance over a local
field. -/
instance sigmaCompactSpace_blockTriangularGroup {m α R : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] {b : m → α} [CommRing R] [TopologicalSpace R] [T1Space R]
    [SigmaCompactSpace (GL m R)] : SigmaCompactSpace (blockTriangularGroup R b) :=
  isClosed_blockTriangularGroup.isClosedEmbedding_subtypeVal.sigmaCompactSpace

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [CommRing R] [TopologicalSpace R] [T1Space R]

/-- **The upper triangular subgroup of `GL ι R` is closed**. -/
instance isClosed_upperTriangularGroup :
    IsClosed (upperTriangularGroup ι R : Set (GL ι R)) :=
  blockTriangularGroup_eq_upperTriangularGroup_of_strictMono (R := R) (strictMono_id (α := ι)) ▸
    isClosed_blockTriangularGroup

/-- The upper triangular subgroup is locally compact if `GL ι R` is, for instance over a local
field. -/
instance locallyCompactSpace_upperTriangularGroup [LocallyCompactSpace (GL ι R)] :
    LocallyCompactSpace (upperTriangularGroup ι R) :=
  (isClosed_upperTriangularGroup ι R).locallyCompactSpace

/-- **The projection of the upper triangular subgroup to the diagonal is continuous**, for the
topology of `Units` on the diagonal entries. -/
@[continuity, fun_prop]
theorem UpperTriangularGroup.continuous_diag {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]
    [TopologicalSpace R] : Continuous (diag : upperTriangularGroup ι R →* (ι → Rˣ)) := by
  refine continuous_pi fun i ↦ Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, diag_apply_val]
    exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem i i
  · have (b : upperTriangularGroup ι R) :
        ((diag b i)⁻¹).val = (b⁻¹ : GL ι R).val i i := by
      rw [← Pi.inv_apply, ← map_inv, diag_apply_val, Subgroup.coe_inv]
    simp only [this]
    exact (Units.continuous_coe_inv.comp continuous_subtypeVal).matrix_elem i i

end TauCeti

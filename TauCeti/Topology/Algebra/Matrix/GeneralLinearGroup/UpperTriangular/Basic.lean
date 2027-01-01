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
ranking. The projection of the upper triangular subgroup onto the diagonal torus is continuous for
every topology on `R`.

## Main results

* `TauCeti.isClosed_blockTriangularGroup`: the instance that the block upper triangular subgroup is
  closed.
* `TauCeti.isClosed_upperTriangularGroup`: the instance that the upper triangular subgroup is
  closed.
* `TauCeti.locallyCompactSpace_upperTriangularGroup`: it is locally compact if `GL ι R` is.
* `TauCeti.UpperTriangularGroup.continuous_diag`: the projection to the diagonal entries is
  continuous.
-/

public section

open Matrix

namespace TauCeti

/-- Reading off the diagonal entries of an upper triangular matrix is continuous. -/
theorem UpperTriangularGroup.continuous_diag {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [TopologicalSpace R] :
    Continuous (UpperTriangularGroup.diag (m := ι) (R := R)) := by
  refine continuous_pi fun i ↦ Units.continuous_iff.2 ⟨?_, ?_⟩
  · have h : Units.val ∘ (fun g : upperTriangularGroup ι R ↦ UpperTriangularGroup.diag g i) =
        fun g : upperTriangularGroup ι R ↦ (g : GL ι R).val i i :=
      funext fun g ↦ UpperTriangularGroup.diag_apply_val g i
    rw [h]
    exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem i i
  · have h (g : upperTriangularGroup ι R) :
        ((UpperTriangularGroup.diag g i)⁻¹ : Rˣ).val = (g : GL ι R)⁻¹.val i i := by
      rw [← Pi.inv_apply, ← map_inv, UpperTriangularGroup.diag_apply_val, Subgroup.coe_inv]
    simp only [h]
    exact (Units.continuous_coe_inv.comp continuous_subtypeVal).matrix_elem i i

/-- **The block upper triangular subgroup of `GL m R` is closed**: it is cut out by the vanishing of
the entries below the diagonal blocks. -/
instance isClosed_blockTriangularGroup {m α R : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    {b : m → α} [CommRing R] [TopologicalSpace R] [T1Space R] :
    IsClosed (blockTriangularGroup R b : Set (GL m R)) := by
  convert (isClosed_setOfPred_forall_apply_eq (fun i j ↦ b j < b i) (0 : Matrix m m R)).preimage
    Units.continuous_val
  ext g
  simp [mem_blockTriangularGroup_iff, BlockTriangular]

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

end TauCeti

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
# The upper triangular subgroup of `GL ι R` is closed

For a commutative topological ring `R` whose points are closed, the upper triangular subgroup
`TauCeti.upperTriangularGroup ι R` is a closed subset of `GL ι R`, which carries the topology of
`Units`: it is the preimage, under the continuous coercion to matrices, of the vanishing locus of
the entries below the diagonal. So the quotient `GL ι R ⧸ upperTriangularGroup ι R` is Hausdorff
whenever `GL ι R` is a topological group. The projection of the upper triangular subgroup onto the
diagonal torus is continuous for every topology on `R`.

## Main results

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

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [CommRing R] [TopologicalSpace R] [T1Space R]

/-- **The upper triangular subgroup of `GL ι R` is closed**: it is cut out by the vanishing of the
entries below the diagonal. -/
instance isClosed_upperTriangularGroup :
    IsClosed (upperTriangularGroup ι R : Set (GL ι R)) := by
  have h : (upperTriangularGroup ι R : Set (GL ι R)) =
      Units.val ⁻¹' ⋂ (i : ι) (j : ι) (_ : j < i), {M : Matrix ι ι R | M i j = 0} := by
    ext g
    simp [UpperTriangularGroup.mem_iff, BlockTriangular]
  rw [h]
  refine IsClosed.preimage Units.continuous_val
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
  exact isClosed_singleton.preimage (continuous_id.matrix_elem i j)

/-- The upper triangular subgroup is locally compact if `GL ι R` is, for instance over a local
field. -/
instance locallyCompactSpace_upperTriangularGroup [LocallyCompactSpace (GL ι R)] :
    LocallyCompactSpace (upperTriangularGroup ι R) :=
  (isClosed_upperTriangularGroup ι R).locallyCompactSpace

end TauCeti

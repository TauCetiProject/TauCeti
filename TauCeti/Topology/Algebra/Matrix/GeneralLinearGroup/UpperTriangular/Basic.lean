/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo

/-!
# The upper triangular subgroup of `GL ι R` is closed

For a commutative topological ring `R` whose points are closed, the upper triangular subgroup
`TauCeti.upperTriangularGroup ι R` is a closed subset of `GL ι R`, which carries the topology of
`Units`: it is the preimage, under the continuous coercion to matrices, of the vanishing locus of
the entries below the diagonal. So the quotient `GL ι R ⧸ upperTriangularGroup ι R` is Hausdorff
whenever `GL ι R` is a topological group.

In size two over a field, the ratio of the entries `(0, 1)` and `(0, 0)` of an upper triangular
matrix is invariant under the centre, so it is bounded on sets that are compact modulo the centre.

## Main results

* `TauCeti.isClosed_upperTriangularGroup`: the instance that the upper triangular subgroup is
  closed.
* `TauCeti.locallyCompactSpace_upperTriangularGroup`: it is locally compact if `GL ι R` is.
* `TauCeti.exists_isCompact_forall_diagonal_mul_upperRightHom_mem`: the entries `x` of the matrices
  `t * !![1, x; 0, 1]`, for `t` diagonal, in a set that is compact modulo the centre lie in a
  compact set.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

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

/-- If `t * !![1, x; 0, 1]` with `t` diagonal lies in a subset `C * Z` of `GL₂` that is compact
modulo the centre `Z`, then `x` lies in a compact set that depends only on `C`: it is the ratio of
the entries `(0, 1)` and `(0, 0)` of an upper triangular element of `C`. -/
theorem exists_isCompact_forall_diagonal_mul_upperRightHom_mem {F : Type*} [Field F]
    [TopologicalSpace F] [T1Space F] [ContinuousMul F] [ContinuousInv₀ F] {C : Set (GL (Fin 2) F)}
    (hC : IsCompact C) : ∃ X : Set F, IsCompact X ∧ ∀ (t : Fin 2 → Fˣ) (x : F),
      GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x ∈
        C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) → x ∈ X := by
  have hcont (i j : Fin 2) :
      Continuous fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) i j :=
    Units.continuous_val.matrix_elem i j
  have hB₀ {g : GL (Fin 2) F} (hg : g ∈ upperTriangularGroup (Fin 2) F) :
      (g : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 :=
    apply_self_ne_zero_of_mem_blockTriangularGroup F
      (mem_blockTriangularGroup_iff.2 (UpperTriangularGroup.mem_iff.1 hg)) Function.injective_id 0
  have hD : IsCompact (C ∩ upperTriangularGroup (Fin 2) F) :=
    hC.inter_right (isClosed_upperTriangularGroup (Fin 2) F)
  refine ⟨_, hD.image_of_continuousOn (f := fun g : GL (Fin 2) F ↦
    (g : Matrix (Fin 2) (Fin 2) F) 0 1 / (g : Matrix (Fin 2) (Fin 2) F) 0 0)
    ((hcont 0 1).continuousOn.div (hcont 0 0).continuousOn fun g hg ↦ hB₀ hg.2), ?_⟩
  rintro t x ⟨c, hc, z, hz, h⟩
  obtain ⟨h01, h10, h11⟩ := GeneralLinearGroup.mem_center_iff_entries.1 hz
  have hz₀ : (z : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦ z.det_ne_zero <| by
    simp [Matrix.det_fin_two, h0, h01]
  have e (i j : Fin 2) := congr((($h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j)
  have e00 : (c : Matrix (Fin 2) (Fin 2) F) 0 0 * (z : Matrix (Fin 2) (Fin 2) F) 0 0 = t 0 := by
    simpa [Matrix.mul_apply, h10] using e 0 0
  have e01 : (c : Matrix (Fin 2) (Fin 2) F) 0 1 * (z : Matrix (Fin 2) (Fin 2) F) 0 0 = t 0 * x := by
    simpa [Matrix.mul_apply, h01, ← h11] using e 0 1
  have e10 : (c : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simpa [Matrix.mul_apply, h10, hz₀] using e 1 0
  have hcB : c ∈ upperTriangularGroup (Fin 2) F :=
    UpperTriangularGroup.mem_iff.2 fun i j hij ↦ by
      obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by simp only [id] at hij; omega
      exact e10
  refine ⟨c, ⟨hc, hcB⟩, ?_⟩
  rw [div_eq_iff (hB₀ hcB)]
  refine mul_right_cancel₀ hz₀ ?_
  rw [e01, mul_assoc, e00, mul_comm]

end TauCeti

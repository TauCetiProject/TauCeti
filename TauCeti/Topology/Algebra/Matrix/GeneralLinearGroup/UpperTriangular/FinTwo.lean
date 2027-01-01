/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo

/-!
# The topology of the upper triangular matrices in `GL₂`

The ratio of the entries `(0, 1)` and `(0, 0)` of an upper triangular matrix in `GL₂` over a field
is invariant under the centre, and it is continuous on the closed subgroup of the upper triangular
matrices. So it takes values in a compact set on the upper triangular matrices in a set that is
compact modulo the centre. For the matrix `t * !![1, x; 0, 1]` with `t` diagonal the ratio is `x`.

Two smooth characters of `Fˣ`, for a commutative topological ring `F`, give a smooth character of
the upper triangular Borel subgroup.

## Main results

* `TauCeti.exists_isCompact_forall_diagonal_mul_upperRightHom_mem`: the entries `x` of the matrices
  `t * !![1, x; 0, 1]`, for `t` diagonal, in a set that is compact modulo the centre lie in a
  compact set.
* `TauCeti.IsSmoothCharacter.coprod_comp_diag`: the character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d)` is
  smooth if `χ₁` and `χ₂` are.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti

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
  have hcB : c ∈ upperTriangularGroup (Fin 2) F := GL2Borel.mem_iff.2 <| by
    simpa [Matrix.mul_apply, h10, hz₀] using e 1 0
  refine ⟨c, ⟨hc, hcB⟩, ?_⟩
  rw [div_eq_iff (hB₀ hcB)]
  refine mul_right_cancel₀ hz₀ ?_
  rw [e01, mul_assoc, e00, mul_comm]

/-- For smooth characters `χ₁` and `χ₂` of `Fˣ`, the character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d)` of the
Borel subgroup is smooth. -/
theorem IsSmoothCharacter.coprod_comp_diag {A F : Type*} [CommMonoid A]
    [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] {χ₁ χ₂ : Fˣ →* Aˣ}
    (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter ((χ₁.coprod χ₂).comp (GL2Borel.diag (R := F))) := by
  have h (i : Fin 2) : Continuous
      ((Pi.evalMonoidHom _ i).comp (UpperTriangularGroup.diag (m := Fin 2) (R := F))) :=
    (continuous_apply i).comp UpperTriangularGroup.continuous_diag
  convert (h₁.comp (h 0)).mul (h₂.comp (h 1)) using 1
  ext p
  simp [GL2Borel.diag_eq]

end TauCeti

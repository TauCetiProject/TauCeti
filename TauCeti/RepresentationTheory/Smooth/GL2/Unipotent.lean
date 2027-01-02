/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Unipotent matrices in smooth representations of `GL₂`

Let `σ` be a smooth representation of `GL₂(F)` on a torsion-free group, for a nonarchimedean local
field `F`, and `n(y) = !![1, y; 0, 1]`. Every vector is fixed by `n(y) ^ m = n(m y)` for some
`m > 0`. So if `(σ(n(y)) - 1)² = 0`, then `n(y)` acts trivially. For `y ≠ 0` all matrices of
determinant one then act trivially, by
`Matrix.GeneralLinearGroup.map_eq_one_of_map_upperRightHom_eq_one`.

## Main results

* `Representation.apply_upperRightHom_eq_one_of_sub_one_sq_eq_zero`: `n(y)` acts trivially if
  `(σ(n(y)) - 1)² = 0`.
-/

public section

open Matrix Matrix.GeneralLinearGroup ValuativeRel TauCeti

namespace Representation

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] {k : Type*} [CommSemiring k]
  [Module k V] (σ : Representation k (GL (Fin 2) F) V) [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Let `σ` be a smooth representation of `GL₂(F)` on a torsion-free group and
`n = !![1, y; 0, 1]`. If `(σ(n) - 1)² = 0`, then `σ(n) = 1`. -/
theorem apply_upperRightHom_eq_one_of_sub_one_sq_eq_zero [HasUniqueDiv V] [IsSmooth σ] {y : F}
    (h : (σ (upperRightHom y) - 1) ^ 2 = 0) : σ (upperRightHom y) = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  -- Some positive multiple of `y` lies in the open subgroup of all `x` with `n(x) v = v`.
  let U : AddSubgroup F := (σ.stabilizer v).toAddSubgroup.comap upperRightHom.toAddMonoidHom
  let H : AddSubgroup 𝒪[F] := U.comap ((AddMonoidHom.mulRight y).comp 𝒪[F].subtype.toAddMonoidHom)
  have hH : IsOpen (H : Set 𝒪[F]) := (IsSmooth.isOpen_stabilizer v).preimage
    (continuous_upperRightHom.comp (continuous_subtypeVal.mul continuous_const))
  have := H.quotient_finite_of_isOpen hH
  obtain ⟨n, hn, -, hnH⟩ := H.exists_nsmul_mem_of_index_ne_zero H.index_ne_zero_of_finite 1
  have hv : σ (upperRightHom (n • y)) v = v := by simpa [H, U, mem_stabilizer] using hnH
  -- The matrix `n(y) ^ n` acts by `1 + n (σ(n(y)) - 1)`.
  rw [AddChar.map_nsmul_eq_pow, map_pow, ← add_sub_cancel 1 (σ (upperRightHom y)),
    one_add_pow_of_sq_eq_zero h] at hv
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    add_eq_left] at hv
  exact sub_eq_zero.1 ((smul_eq_zero.1 hv).resolve_left hn.ne')

end Representation

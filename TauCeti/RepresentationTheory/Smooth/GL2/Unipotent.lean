/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.Ring.SquareZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.FinTwo
import TauCeti.NumberTheory.LocalField.Topology

/-!
# Unipotent matrices in smooth representations of `GL₂`

Let `σ` be a representation of `GL₂(F)` for a field `F`, and `n(y) = !![1, y; 0, 1]`. If some `n(y)`
with `y ≠ 0` acts trivially, then so does `SL₂(F)`, because a normal subgroup that contains a
nontrivial unipotent matrix contains `SL₂(F)`. For a smooth representation of `GL₂` over a
nonarchimedean local field on a torsion-free group, it is enough that `(σ(n(y)) - 1)² = 0`.

## Main results

* `Representation.apply_eq_one_of_apply_upperRightHom_eq_one`: `SL₂(F)` acts trivially if some
  `n(y)` with `y ≠ 0` does.
* `Representation.apply_upperRightHom_eq_one_of_sub_one_sq_eq_zero`: in a smooth representation on a
  torsion-free group, `n(y)` acts trivially if `(σ(n(y)) - 1)² = 0`.
-/

public section

open Matrix Matrix.GeneralLinearGroup ValuativeRel TauCeti

namespace Representation

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] {k : Type*} [CommSemiring k]
  [Module k V] (σ : Representation k (GL (Fin 2) F) V)

/-- If a matrix `!![1, y; 0, 1]` with `y ≠ 0` acts trivially in a representation of `GL₂(F)`, then
all matrices of determinant one act trivially. -/
theorem apply_eq_one_of_apply_upperRightHom_eq_one {y : F} (hy : y ≠ 0)
    (h : σ (upperRightHom y) = 1) {g : GL (Fin 2) F} (hg : g.det = 1) : σ g = 1 :=
  ker_det_le_of_isNilpotent_sub_one_of_mem (N := MonoidHom.ker σ)
    ⟨2, by ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply]⟩
    (fun h1 ↦ hy (injective_upperRightHom (h1.trans (AddChar.map_zero_eq_one _).symm))) h hg

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- In a smooth representation of `GL₂(F)` on a torsion-free group, a matrix `n = !![1, y; 0, 1]`
with `(n - 1)² = 0` acts trivially. -/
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

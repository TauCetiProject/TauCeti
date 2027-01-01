/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsOpenUnits
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Mirabolic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.MulVec

/-!
# The topology of the mirabolic subgroup

Over a topological ring `F`, the matrix `[[a, x], [0, 1]]` of the mirabolic subgroup of
`GL (n + 1) F` depends continuously on the block `a` and the column `x`, and `a` depends
continuously on the matrix.

If `F` is a field in which the units are open and inversion is continuous on them, then the orbit
map `a ↦ y a` of a nonzero row `y` under `GL n F` is open
(`Matrix.GeneralLinearGroup.isOpenMap_vecMul`). Hence so is the orbit map of `y` under the mirabolic
subgroup, which acts on rows through the block `a`.

## Main results

* `TauCeti.mirabolicGL.continuous_block`, `Continuous.mirabolicGL_mk`: continuity of the block `a`
  and of `[[a, x], [0, 1]]`.
* `TauCeti.mirabolicGL.isOpenMap_vecMul_block`: the orbit map of a nonzero row under the mirabolic
  subgroup is open.
-/

public section

open Matrix Multiplicative Topology

namespace TauCeti.mirabolicGL

section Ring

variable {F : Type*} [Ring F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}

/-- The homomorphism `[[a, x], [0, 1]] ↦ a` is continuous. -/
@[fun_prop]
theorem continuous_block : Continuous (block F n) := by
  rw [MonoidHom.continuous_iff_continuous_matrix_elem]
  intro i j
  simp only [coe_block_apply, submatrix_apply]
  exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem _ _

/-- The matrix `[[a, x], [0, 1]]` depends continuously on `a` and `x`. -/
@[fun_prop]
theorem _root_.Continuous.mirabolicGL_mk {Z : Type*} [TopologicalSpace Z] {f : Z → GL (Fin n) F}
    {g : Z → Fin n → F} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z ↦ mk (f z) (g z) :=
  IsInducing.subtypeVal.continuous_iff.2 <|
    (hf.leftCornerGL hg).congr fun z ↦ (coe_mk (f z) (g z)).symm

/-- The identification of the column vectors with the unipotent radical is continuous. -/
@[fun_prop]
theorem continuous_unipotentEquiv : Continuous (unipotentEquiv F n) :=
  IsInducing.subtypeVal.continuous_iff.2 <|
    (continuous_const.mirabolicGL_mk continuous_toAdd).congr fun x ↦
      (coe_unipotentEquiv_apply x).symm

end Ring

/-- The orbit map of a nonzero row under the mirabolic subgroup is open. -/
theorem isOpenMap_vecMul_block {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [IsOpenUnits F] {n : ℕ} {y : Fin n → F} (hy : y ≠ 0) :
    IsOpenMap fun g : mirabolicGL F n ↦ y ᵥ* (block F n g : Matrix (Fin n) (Fin n) F) := by
  have hmk : Continuous fun p : GL (Fin n) F × (Fin n → F) ↦ mk p.1 p.2 :=
    continuous_fst.mirabolicGL_mk continuous_snd
  refine .of_comp hmk (fun g ↦ ?_) ?_
  · obtain ⟨a, x, rfl⟩ := exists_eq_mk g
    exact ⟨(a, x), rfl⟩
  · simpa [Function.comp_def] using
      (GeneralLinearGroup.isOpenMap_vecMul hy).comp (isOpenMap_fst (Y := Fin n → F))

end TauCeti.mirabolicGL

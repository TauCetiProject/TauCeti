/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.LinearAlgebra.Matrix.SimilarityClass
import TauCeti.Topology.Algebra.Group.Units

/-!
# The transpose and the inverse transpose as homeomorphisms of `GL n R`

Let `R` be a commutative semiring with a topology, and give `GL n R` the topology of the units of
`M_n(R)`. The inverse transpose `g ↦ (g⁻¹)ᵀ` of `GL n R` is continuous. It is a homomorphism out
of a group with continuous inversion (`Units.instContinuousInv`), so by
`MonoidHom.continuous_iff_continuous_val` it suffices that the matrix `(g⁻¹)ᵀ` depends continuously
on `g`, which holds because the matrix of `g⁻¹` does. So the inverse transpose is an automorphism of
the topological group `GL n R`.

Composing it with inversion gives the transpose `g ↦ gᵀ` as a homeomorphism of `GL n R`. This is an
involution, but it reverses products. It carries conjugation by `h` to conjugation by the inverse
transpose of `h`, and over a field it maps every `g` to a conjugate of `g`.

## Main definitions and results

* `Matrix.GeneralLinearGroup.continuous_inverseTranspose`: the inverse transpose of invertible
  matrices is continuous.
* `Matrix.GeneralLinearGroup.inverseTransposeContinuousMulEquiv`: the inverse transpose as an
  automorphism of the topological group `GL n R`.
* `Matrix.GeneralLinearGroup.transposeHomeomorph`: the transpose of invertible matrices as a
  homeomorphism.
* `Matrix.GeneralLinearGroup.transposeHomeomorph_mul`: transpose reverses products.
* `Matrix.GeneralLinearGroup.transposeHomeomorph_smul`: transpose intertwines conjugation by `h`
  with conjugation by the inverse transpose of `h`.
* `Matrix.GeneralLinearGroup.isConj_transposeHomeomorph`: over a field, `g` is conjugate to its
  transpose.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R n : Type*} [CommSemiring R] [TopologicalSpace R] [Fintype n] [DecidableEq n]

/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` of invertible matrices is continuous. -/
@[continuity, fun_prop]
theorem continuous_inverseTranspose : Continuous (inverseTranspose : GL n R ≃* GL n R) := by
  refine (MonoidHom.continuous_iff_continuous_val inverseTranspose.toMonoidHom).2 ?_
  simp only [MulEquiv.coe_toMonoidHom, coe_inverseTranspose]
  exact Units.continuous_coe_inv.matrix_transpose

variable (R n)

/-- The inverse transpose `g ↦ (g⁻¹)ᵀ` as an automorphism of the topological group `GL n R`. -/
def inverseTransposeContinuousMulEquiv : GL n R ≃ₜ* GL n R where
  toMulEquiv := inverseTranspose
  continuous_toFun := continuous_inverseTranspose
  continuous_invFun := by
    simpa only [MulEquiv.invFun_eq_symm, inverseTranspose_symm] using continuous_inverseTranspose

/-- The transpose of invertible matrices as a homeomorphism of `GL n R`. The isomorphism of
topological groups from `GL n R` to its opposite group given by transpose is
`Matrix.GeneralLinearGroup.transposeContinuousMulEquiv`. -/
def transposeHomeomorph : GL n R ≃ₜ GL n R :=
  (inverseTransposeContinuousMulEquiv R n).toHomeomorph.trans (Homeomorph.inv _)

variable {R n}

@[simp]
theorem inverseTransposeContinuousMulEquiv_apply (g : GL n R) :
    inverseTransposeContinuousMulEquiv R n g = inverseTranspose g :=
  (rfl)

/-- The isomorphism of groups underlying `inverseTransposeContinuousMulEquiv R n` is
`inverseTranspose`. -/
@[simp]
theorem toMulEquiv_inverseTransposeContinuousMulEquiv :
    (inverseTransposeContinuousMulEquiv R n : GL n R ≃* GL n R) = inverseTranspose :=
  (rfl)

@[simp]
theorem inverseTransposeContinuousMulEquiv_symm :
    (inverseTransposeContinuousMulEquiv R n).symm = inverseTransposeContinuousMulEquiv R n :=
  ContinuousMulEquiv.ext fun g ↦ by simp [ContinuousMulEquiv.symm_apply_eq]

/-- The transpose of `g`, as an element of `GL n R`, is the inverse of its inverse transpose. This
is not a simp lemma, so that `simp` rewrites the matrix of `transposeHomeomorph R n g` to the
transpose of that of `g`, by `coe_transposeHomeomorph_apply`. -/
theorem transposeHomeomorph_apply (g : GL n R) :
    transposeHomeomorph R n g = (inverseTranspose g)⁻¹ :=
  (rfl)

/-- The matrix of `transposeHomeomorph R n g` is the transpose of that of `g`. -/
@[simp]
theorem coe_transposeHomeomorph_apply (g : GL n R) :
    (transposeHomeomorph R n g : Matrix n n R) = (g : Matrix n n R)ᵀ := by
  rw [transposeHomeomorph_apply, coe_inv_inverseTranspose]

/-- Transpose of invertible matrices is an involution. -/
@[simp]
theorem transposeHomeomorph_transposeHomeomorph (g : GL n R) :
    transposeHomeomorph R n (transposeHomeomorph R n g) = g :=
  Units.ext <| by simp

@[simp]
theorem transposeHomeomorph_one : transposeHomeomorph R n 1 = 1 := by
  simp [transposeHomeomorph_apply]

/-- Transpose reverses products. -/
@[simp]
theorem transposeHomeomorph_mul (g h : GL n R) :
    transposeHomeomorph R n (g * h) = transposeHomeomorph R n h * transposeHomeomorph R n g := by
  simp [transposeHomeomorph_apply]

/-- Transpose commutes with inversion. -/
@[simp]
theorem transposeHomeomorph_inv (g : GL n R) :
    transposeHomeomorph R n g⁻¹ = (transposeHomeomorph R n g)⁻¹ := by
  simp [transposeHomeomorph_apply]

/-- Transpose is its own inverse homeomorphism. -/
@[simp]
theorem transposeHomeomorph_symm : (transposeHomeomorph R n).symm = transposeHomeomorph R n :=
  Homeomorph.ext fun g ↦ by simp [Homeomorph.symm_apply_eq]

/-- Transpose intertwines conjugation by `h` with conjugation by the inverse transpose of `h`. -/
theorem transposeHomeomorph_smul (h : ConjAct (GL n R)) (g : GL n R) :
    transposeHomeomorph R n (h • g) =
      ConjAct.toConjAct (inverseTranspose (ConjAct.ofConjAct h)) • transposeHomeomorph R n g := by
  simp [transposeHomeomorph_apply, ConjAct.smul_def, mul_assoc]

/-- An invertible matrix over a field is conjugate to its transpose. This is
`Matrix.GeneralLinearGroup.isConj_transpose` for `transposeHomeomorph`. -/
theorem isConj_transposeHomeomorph {K : Type*} [Field K] [TopologicalSpace K] (g : GL n K) :
    IsConj g (transposeHomeomorph K n g) := by
  simpa only [transposeHomeomorph_apply, unop_transposeMulEquiv_eq_inverseTranspose_inv,
    map_inv] using isConj_transpose g

end Matrix.GeneralLinearGroup

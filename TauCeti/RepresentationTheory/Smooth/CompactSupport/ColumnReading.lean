/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix

/-!
# Reading functions of matrices along an equivalence of the rows

Let `A` be a commutative topological ring and `e : m ≃ n` an equivalence of finite index sets. A
locally constant function `Ψ` with compact support on `Aⁿˣᵏ`, written as functions on `n × k`, reads
along `e` as the function `y ↦ Ψ((i, j) ↦ y (e⁻¹ i) j)` of the `m × k` matrices `y` over `A`. This
is an injective linear map (`TauCeti.colReading`), and the reading of `Ψ` is again locally constant
with compact support. It carries the translation by `(g, 1)`, for `g ∈ GL_n(A)`, to the translation
by `g` reindexed by `e` (`TauCeti.colReading_compactlySupportedRep`).

The case `e : b ⊕ a ≃ n` with `k = b` turns functions of `n × b` matrices into functions of the
first columns of `(b ⊕ a) × (b ⊕ a)` matrices, as matched functions (`Subring.AreMatrixPartners`)
require. The other member of a matched pair, a function of the last rows, is read along the columns
by `TauCeti.rowReadingHomeomorph`.

## Main definitions

* `TauCeti.colReading R M e`: the reading along `e`, as a linear map.

## Main results

* `TauCeti.colReading_injective`: the reading is injective.
* `TauCeti.isLocallyConstant_colReading`, `TauCeti.hasCompactSupport_colReading`: its values are
  locally constant with compact support.
* `TauCeti.mem_unimodularFrames_of_colReading`: if the reading vanishes off the matrices with a left
  inverse, then so does the function.
* `TauCeti.colReading_compactlySupportedRep`: it is equivariant for left multiplication by
  invertible matrices.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {A R M m n k : Type*} [TopologicalSpace A] [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The reading `Ψ ↦ (y ↦ Ψ((i, j) ↦ y (e⁻¹ i) j))` of functions on `n × k` vectors as functions of
`m × k` matrices, along an equivalence `e : m ≃ n` of the rows. -/
def colReading (e : m ≃ n) :
    LocallyConstant.compactlySupported R (n × k → A) M →ₗ[R] (Matrix m k A → M) where
  toFun Ψ y := Ψ.val fun p ↦ y (e.symm p.1) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem colReading_apply (e : m ≃ n) (Ψ : LocallyConstant.compactlySupported R (n × k → A) M)
    (y : Matrix m k A) : colReading R M e Ψ y = Ψ.val fun p ↦ y (e.symm p.1) p.2 :=
  (rfl)

/-- A function is determined by its reading. -/
theorem colReading_injective (e : m ≃ n) :
    Function.Injective (colReading (A := A) (k := k) R M e) := fun Ψ Ψ' h ↦
  Subtype.ext <| LocallyConstant.ext fun v ↦ by
    simpa using congrFun h (Matrix.of fun i j ↦ v (e i, j))

/-- The reading of a locally constant function is locally constant. -/
theorem isLocallyConstant_colReading (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    IsLocallyConstant (colReading R M e Ψ) := by
  rw [funext (colReading_apply e Ψ)]
  exact Ψ.val.isLocallyConstant.comp_continuous (by fun_prop)

/-- The reading of a function with compact support has compact support. -/
theorem hasCompactSupport_colReading (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    HasCompactSupport (colReading R M e Ψ) := by
  let h : Matrix m k A ≃ₜ (n × k → A) :=
    { toFun y p := y (e.symm p.1) p.2
      invFun v := Matrix.of fun i j ↦ v (e i, j)
      left_inv y := by ext; simp
      right_inv v := by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [funext (colReading_apply e Ψ)]
  exact (LocallyConstant.mem_compactlySupported.1 Ψ.property).comp_homeomorph h

/-- If the reading of `Ψ` along `e` vanishes off the matrices with a left inverse, then so does
`Ψ`. -/
theorem mem_unimodularFrames_of_colReading {A : Type*} [Ring A] [TopologicalSpace A] [Fintype m]
    [Fintype n] [DecidableEq k] (e : m ≃ n) {Ψ : LocallyConstant.compactlySupported R (n × k → A) M}
    (hΨ : ∀ Y, colReading R M e Ψ Y ≠ 0 → Y ∈ unimodularFrames A m k) {y : n × k → A}
    (hy : Ψ.val y ≠ 0) : Matrix.of (Function.curry y) ∈ unimodularFrames A n k :=
  (submatrix_equiv_id_mem_unimodularFrames_iff e).mp (hΨ _ (by simpa using hy))

/-- **The reading is equivariant.** Translating `Ψ` by `(g, 1)` translates its reading along `e` by
`g` reindexed by `e`. -/
theorem colReading_compactlySupportedRep {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (e : m ≃ n) (g : GL n A)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    colReading R M e (compactlySupportedRep R (GL (n × k) A) _ M (kroneckerHom (g, 1)) Ψ) =
      fun y ↦ colReading R M e Ψ ((GeneralLinearGroup.reindex A e.symm g)⁻¹.val * y) := by
  funext y
  rw [colReading_apply, compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk, inv_one,
    kroneckerHom_smul_rows_equiv, map_inv, colReading_apply]

end TauCeti

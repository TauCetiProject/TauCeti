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

Let `A` be a commutative topological ring and `e : m ≃ n` an equivalence of finite index sets. The
`m × k` matrices `y` over `A` are read as functions on `n × k` along `e`, as `(i, j) ↦ y (e⁻¹ i) j`.
This is a homeomorphism (`TauCeti.colReadingHomeomorph`), so composing with it is an injective
linear map from the locally constant functions `Ψ` with compact support on `Aⁿˣᵏ` to the functions
of `m × k` matrices (`TauCeti.colReading`), whose values are again locally constant with compact
support. It carries the translation by `(g, 1)`, for `g ∈ GL_n(A)`, to the translation
by `g` reindexed by `e` (`TauCeti.colReading_compactlySupportedRep`).

The case `e : b ⊕ a ≃ n` with `k = b` turns functions of `n × b` matrices into functions of the
first columns of `(b ⊕ a) × (b ⊕ a)` matrices, as matched functions (`Subring.AreMatrixPartners`)
require. The other member of a matched pair, a function of the last rows, is read along the columns
by `TauCeti.rowReadingHomeomorph`.

## Main definitions

* `TauCeti.colReadingHomeomorph e`: the reading of `m × k` matrices as functions on `n × k`.
* `TauCeti.colReading R M e`: composition with the reading along `e`, as a linear map.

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

variable {A R M m n k : Type*} [TopologicalSpace A]

/-- The reading `y ↦ ((i, j) ↦ y (e⁻¹ i) j)` of `m × k` matrices as functions on `n × k`, along an
equivalence `e : m ≃ n` of the rows. -/
def colReadingHomeomorph (e : m ≃ n) : Matrix m k A ≃ₜ (n × k → A) :=
  (Homeomorph.piCurry.symm : Matrix m k A ≃ₜ (m × k → A)).trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ A) (e.prodCongr (Equiv.refl k)))

@[simp]
theorem colReadingHomeomorph_symm_apply (e : m ≃ n) (y : n × k → A) :
    (colReadingHomeomorph e).symm y = Matrix.of fun i j ↦ y (e i, j) :=
  -- `Homeomorph.piCongrLeft` reindexes the rows by `e`, and `Homeomorph.piCurry` curries
  (rfl)

@[simp]
theorem colReadingHomeomorph_apply (e : m ≃ n) (y : Matrix m k A) :
    colReadingHomeomorph e y = fun p ↦ y (e.symm p.1) p.2 := by
  refine (colReadingHomeomorph e).symm.injective ?_
  rw [Homeomorph.symm_apply_apply, colReadingHomeomorph_symm_apply]
  ext
  simp

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The reading `Ψ ↦ (y ↦ Ψ((i, j) ↦ y (e⁻¹ i) j))` of functions on `n × k` vectors as functions of
`m × k` matrices, along an equivalence `e : m ≃ n` of the rows: composition with
`TauCeti.colReadingHomeomorph e`. -/
def colReading (e : m ≃ n) :
    LocallyConstant.compactlySupported R (n × k → A) M →ₗ[R] (Matrix m k A → M) :=
  FunLike.coeLinearMap R (LocallyConstant (Matrix m k A) M) ∘ₗ
    (LocallyConstant.compactlySupported R (Matrix m k A) M).subtype ∘ₗ
      (LocallyConstant.compactlySupported.congrLeftₗ R M (colReadingHomeomorph e).symm).toLinearMap

/-- The reading of `Ψ` is the underlying function of a locally constant function with compact
support. -/
private theorem colReading_eq_coe (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    colReading R M e Ψ = (LocallyConstant.compactlySupported.congrLeftₗ R M
      (colReadingHomeomorph e).symm Ψ : LocallyConstant (Matrix m k A) M) := by
  rw [colReading, LinearMap.comp_apply, LinearMap.comp_apply, FunLike.coeLinearMap_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]

@[simp]
theorem colReading_apply (e : m ≃ n) (Ψ : LocallyConstant.compactlySupported R (n × k → A) M)
    (y : Matrix m k A) : colReading R M e Ψ y = Ψ.val fun p ↦ y (e.symm p.1) p.2 := by
  rw [colReading_eq_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.symm_symm,
    colReadingHomeomorph_apply]

/-- A function is determined by its reading. -/
theorem colReading_injective (e : m ≃ n) :
    Function.Injective (colReading (A := A) (k := k) R M e) := by
  intro Ψ Ψ' h
  rw [colReading_eq_coe, colReading_eq_coe] at h
  exact LinearEquiv.injective _ (LocallyConstant.compactlySupported.coeFn_injective h)

/-- The reading of a locally constant function is locally constant. -/
theorem isLocallyConstant_colReading (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    IsLocallyConstant (colReading R M e Ψ) := by
  rw [colReading_eq_coe]
  exact LocallyConstant.isLocallyConstant _

/-- The reading of a function with compact support has compact support. -/
theorem hasCompactSupport_colReading (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    HasCompactSupport (colReading R M e Ψ) := by
  rw [colReading_eq_coe]
  exact LocallyConstant.mem_compactlySupported.1 (Subtype.property _)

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

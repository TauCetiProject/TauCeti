/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix

/-!
# Reading functions of matrices along an equivalence of the columns

Let `A` be a commutative topological ring and `e : m ≃ n` an equivalence of finite index sets. The
`k × m` matrices `x` over `A` are read as functions on `k × n` along `e`, as `(i, j) ↦ x i (e⁻¹ j)`.
This is a homeomorphism (`TauCeti.rowReadingHomeomorph`), so the locally constant functions with
compact support on `k × m` matrices are the readings of those on `Aᵏˣⁿ`
(`TauCeti.exists_eq_comp_rowReadingHomeomorph`). It carries the action of
`(g, h) ∈ GL_k(A) × GL_n(A)` to `x ↦ g x hᵀ`, with `h` reindexed by `e`
(`TauCeti.kroneckerHom_smul_rowReadingHomeomorph`).

The case `e : b ⊕ a ≃ n` with `k = a` turns functions of `a × n` matrices into functions of the
last rows of `(b ⊕ a) × (b ⊕ a)` matrices, as matched functions (`Subring.AreMatrixPartners`)
require. The other member of a matched pair, a function of the first columns, is read along the
rows by `TauCeti.colReading`.

## Main definitions

* `TauCeti.rowReadingHomeomorph e`: the reading of `k × m` matrices as functions on `k × n`.

## Main results

* `TauCeti.transpose_rowReadingHomeomorph_symm_mem_unimodularFrames_iff`: the reading preserves
  whether the transpose of a matrix has a left inverse.
* `TauCeti.transpose_mem_unimodularFrames_of_rowReadingHomeomorph`: if the reading of a function
  vanishes off the matrices whose transpose has a left inverse, then so does the function.
* `TauCeti.exists_eq_comp_rowReadingHomeomorph`: a locally constant function with compact support
  on matrices is the reading of one on `k × n` vectors.
* `TauCeti.compactlySupportedRep_apply_rowReadingHomeomorph`: the reading of a translate, with the
  one-sided forms `TauCeti.comp_rowReadingHomeomorph_mul_left` and
  `TauCeti.comp_rowReadingHomeomorph_mul_right`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {A R M m n k : Type*} [TopologicalSpace A]

/-- The reading `x ↦ ((i, j) ↦ x i (e⁻¹ j))` of `k × m` matrices as functions on `k × n`, along an
equivalence `e : m ≃ n` of the columns. -/
def rowReadingHomeomorph (e : m ≃ n) : Matrix k m A ≃ₜ (k × n → A) :=
  (Homeomorph.piCurry.symm : Matrix k m A ≃ₜ (k × m → A)).trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ A) ((Equiv.refl k).prodCongr e))

@[simp]
theorem rowReadingHomeomorph_symm_apply (e : m ≃ n) (x : k × n → A) :
    (rowReadingHomeomorph e).symm x = Matrix.of fun i j ↦ x (i, e j) :=
  -- `Homeomorph.piCongrLeft` reindexes the columns by `e`, and `Homeomorph.piCurry` curries
  (rfl)

@[simp]
theorem rowReadingHomeomorph_apply (e : m ≃ n) (x : Matrix k m A) :
    rowReadingHomeomorph e x = fun p ↦ x p.1 (e.symm p.2) := by
  refine (rowReadingHomeomorph e).symm.injective ?_
  rw [Homeomorph.symm_apply_apply, rowReadingHomeomorph_symm_apply]
  ext
  simp

/-- The transpose of the matrix read as `x` has a left inverse exactly when `xᵀ` has one. -/
theorem transpose_rowReadingHomeomorph_symm_mem_unimodularFrames_iff [Ring A] [Fintype m]
    [Fintype n] [DecidableEq k] (e : m ≃ n) {x : k × n → A} :
    ((rowReadingHomeomorph e).symm x)ᵀ ∈ unimodularFrames A m k ↔
      (Matrix.of (Function.curry x))ᵀ ∈ unimodularFrames A n k := by
  have h : ((rowReadingHomeomorph e).symm x)ᵀ = (Matrix.of (Function.curry x))ᵀ.submatrix e id := by
    ext
    simp
  rw [h, submatrix_equiv_id_mem_unimodularFrames_iff]

/-- If the reading of `f` along `e` vanishes off the matrices whose transpose has a left inverse,
then so does `f`. -/
theorem transpose_mem_unimodularFrames_of_rowReadingHomeomorph [Ring A] [Fintype m] [Fintype n]
    [DecidableEq k] [Zero M] (e : m ≃ n) {f : (k × n → A) → M}
    (hf : ∀ x, f (rowReadingHomeomorph e x) ≠ 0 → xᵀ ∈ unimodularFrames A m k) {y : k × n → A}
    (hy : f y ≠ 0) : (Matrix.of (Function.curry y))ᵀ ∈ unimodularFrames A n k :=
  (transpose_rowReadingHomeomorph_symm_mem_unimodularFrames_iff e).mp <|
    hf _ (by rwa [Homeomorph.apply_symm_apply])

section CompactSupport

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R) in
/-- A locally constant function with compact support on `k × m` matrices is read along `e` from one
on `k × n` vectors. -/
theorem exists_eq_comp_rowReadingHomeomorph (e : m ≃ n) {Φ : Matrix k m A → M}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ∃ f : LocallyConstant.compactlySupported R (k × n → A) M,
      Φ = fun x ↦ f.val (rowReadingHomeomorph e x) :=
  ⟨LocallyConstant.compactlySupported.congrLeftₗ R M (rowReadingHomeomorph e)
      ⟨⟨Φ, hl⟩, LocallyConstant.mem_compactlySupported.2 hc⟩,
    funext fun x ↦ by
      rw [LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.symm_apply_apply,
        LocallyConstant.coe_mk]⟩

end CompactSupport

section Translate

variable [CommRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k]

/-- Read along `e`, the action of `(g, h)` through `kroneckerHom` is `x ↦ g x hᵀ`, with `h`
reindexed by `e`. -/
theorem kroneckerHom_smul_rowReadingHomeomorph (e : m ≃ n) (g : GL k A) (h : GL n A)
    (x : Matrix k m A) :
    kroneckerHom (g, h) • rowReadingHomeomorph e x =
      rowReadingHomeomorph e (g.val * x * (GeneralLinearGroup.reindex A e.symm h).valᵀ) := by
  simpa using kroneckerHom_smul_equiv (.refl k) e g h x

variable [IsTopologicalRing A] [Semiring R] [AddCommMonoid M] [Module R M]

/-- **The reading of a translate.** Read along `e`, the translate of `f` by `(g, h)` is
`x ↦ f(g⁻¹ x h⁻ᵀ)`, with `h` reindexed by `e`. -/
theorem compactlySupportedRep_apply_rowReadingHomeomorph (e : m ≃ n) (g : GL k A) (h : GL n A)
    (f : LocallyConstant.compactlySupported R (k × n → A) M) (x : Matrix k m A) :
    (compactlySupportedRep R (GL (k × n) A) _ M (kroneckerHom (g, h)) f).val
        (rowReadingHomeomorph e x) =
      f.val (rowReadingHomeomorph e
        (g⁻¹.val * x * (GeneralLinearGroup.reindex A e.symm h⁻¹).valᵀ)) := by
  rw [compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk,
    kroneckerHom_smul_rowReadingHomeomorph]

omit [Fintype m] [DecidableEq m] in
/-- Read along `e`, the translate of `f` by `(g⁻¹, 1)` is `x ↦ f(g x)`. -/
theorem comp_rowReadingHomeomorph_mul_left (e : m ≃ n) (g : GL k A)
    (f : LocallyConstant.compactlySupported R (k × n → A) M) :
    (fun x : Matrix k m A ↦ f.val (rowReadingHomeomorph e (g.val * x))) =
      fun x ↦ (compactlySupportedRep R (GL (k × n) A) _ M
        (kroneckerHom (g⁻¹, 1)) f).val (rowReadingHomeomorph e x) := by
  classical
  have := Fintype.ofEquiv n e.symm
  funext x
  rw [compactlySupportedRep_apply_rowReadingHomeomorph, inv_inv, inv_one, map_one, Units.val_one,
    transpose_one, Matrix.mul_one]

/-- Read along `e`, the translate of `f` by `(1, h⁻ᵀ)` is `x ↦ f(x h)`, with `h` reindexed by
`e`. -/
theorem comp_rowReadingHomeomorph_mul_right (e : m ≃ n) (h : GL n A)
    (f : LocallyConstant.compactlySupported R (k × n → A) M) :
    (fun x : Matrix k m A ↦
        f.val (rowReadingHomeomorph e (x * (GeneralLinearGroup.reindex A e.symm h).val))) =
      fun x ↦ (compactlySupportedRep R (GL (k × n) A) _ M
        (kroneckerHom (1, inverseTranspose h)) f).val (rowReadingHomeomorph e x) := by
  have hh : (GeneralLinearGroup.reindex A e.symm (inverseTranspose h)⁻¹).valᵀ =
      (GeneralLinearGroup.reindex A e.symm h).val := by
    simp [← map_inv]
  funext x
  rw [compactlySupportedRep_apply_rowReadingHomeomorph, inv_one, Units.val_one, Matrix.one_mul, hh]

end Translate

end TauCeti

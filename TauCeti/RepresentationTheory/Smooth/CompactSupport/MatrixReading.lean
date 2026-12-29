/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.Instances.Matrix.Reading

/-!
# Reading functions of matrices along equivalences of their indices

The homeomorphism `TauCeti.matrixReadingHomeomorph` reads a matrix as a function on pairs of
indices after reindexing its rows and columns. It identifies locally constant functions with
compact support on the two spaces. Under the reading, the Kronecker action of `(g, h)` on
coordinates corresponds to multiplication by the reindexed `g` on the left and `hᵀ` on the right.

For matched matrix functions, one reads the last rows along the column equivalence and the first
columns along the row equivalence. The formula for translating a reading and the preservation of
the support conditions on left invertible matrices let these operations be used on matched data.

## Main results

* `TauCeti.kroneckerHom_smul_matrixReadingHomeomorph` and
  `TauCeti.compactlySupportedRep_apply_matrixReadingHomeomorph` give the action and translation
  formulas in matrix coordinates.
* `TauCeti.matrixReading` reads locally constant functions with compact support as functions of
  matrices, along equivalences of both index types. Its reading is injective and preserves local
  constancy and compact support.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

variable {A R M m m' n n' k : Type*} [TopologicalSpace A]

/-- If the reading of `f` along `e` and `e'` vanishes off the matrices whose transpose has a left
inverse, then `f y ≠ 0` implies that the transpose of the `m' × n'` matrix with entries `y` has a
left inverse. -/
theorem transpose_mem_unimodularFrames_of_matrixReadingHomeomorph [Ring A] [Fintype n]
    [Fintype n'] [DecidableEq m] [DecidableEq m'] [Zero M] (e : m ≃ m') (e' : n ≃ n')
    {f : (m' × n' → A) → M}
    (hf : ∀ x, f (matrixReadingHomeomorph e e' x) ≠ 0 → xᵀ ∈ unimodularFrames A n m)
    {y : m' × n' → A} (hy : f y ≠ 0) :
    (Matrix.of (Function.curry y))ᵀ ∈ unimodularFrames A n' m' := by
  have h := hf ((matrixReadingHomeomorph e e').symm y) (by rwa [Homeomorph.apply_symm_apply])
  have he : ((matrixReadingHomeomorph e e').symm y)ᵀ =
      (Matrix.of (Function.curry y))ᵀ.submatrix e' e := by
    ext i j
    simp
  rwa [he, submatrix_equiv_mem_unimodularFrames_iff] at h

section CompactSupport

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R) in
/-- A locally constant function with compact support on matrices is the reading, along any
equivalences of the row and column indices, of a locally constant function with compact support on
the space `m' × n' → A` of functions on pairs of indices. -/
theorem exists_eq_comp_matrixReadingHomeomorph (e : m ≃ m') (e' : n ≃ n') {Φ : Matrix m n A → M}
    (hl : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ∃ f : LocallyConstant.compactlySupported R (m' × n' → A) M,
      Φ = fun x ↦ f.val (matrixReadingHomeomorph e e' x) :=
  ⟨LocallyConstant.compactlySupported.congrLeftₗ R M (matrixReadingHomeomorph e e')
      ⟨⟨Φ, hl⟩, LocallyConstant.mem_compactlySupported.2 hc⟩,
    funext fun x ↦ by
      rw [LocallyConstant.compactlySupported.congrLeftₗ_apply, Homeomorph.symm_apply_apply,
        LocallyConstant.coe_mk]⟩

end CompactSupport

section Translate

variable [CommRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- Under matrix reading, the Kronecker action of `(g, h)` is multiplication on the left by the
reindexed `g` and on the right by the transpose of the reindexed `h`. -/
theorem kroneckerHom_smul_matrixReadingHomeomorph (e : m ≃ m') (e' : n ≃ n') (g : GL m' A)
    (h : GL n' A) (x : Matrix m n A) :
    kroneckerHom (g, h) • matrixReadingHomeomorph e e' x =
      matrixReadingHomeomorph e e' ((GeneralLinearGroup.reindex A e.symm g).val * x *
        (GeneralLinearGroup.reindex A e'.symm h).valᵀ) := by
  simpa only [matrixReadingHomeomorph_apply] using kroneckerHom_smul_equiv e e' g h x

variable [IsTopologicalRing A] [Semiring R] [AddCommMonoid M] [Module R M]

/-- The reading of a translate by `(g, h)` evaluates the function on `g⁻¹ x h⁻ᵀ`, with both group
factors reindexed to the original matrix indices. -/
theorem compactlySupportedRep_apply_matrixReadingHomeomorph (e : m ≃ m') (e' : n ≃ n')
    (g : GL m' A) (h : GL n' A) (f : LocallyConstant.compactlySupported R (m' × n' → A) M)
    (x : Matrix m n A) :
    (compactlySupportedRep R (GL (m' × n') A) _ M (kroneckerHom (g, h)) f).val
        (matrixReadingHomeomorph e e' x) =
      f.val (matrixReadingHomeomorph e e' ((GeneralLinearGroup.reindex A e.symm g⁻¹).val * x *
        (GeneralLinearGroup.reindex A e'.symm h⁻¹).valᵀ)) := by
  rw [compactlySupportedRep_apply_coe, ← map_inv, Prod.inv_mk,
    kroneckerHom_smul_matrixReadingHomeomorph]

end Translate

section RowTranslate

variable [CommRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
  [DecidableEq k] [IsTopologicalRing A] [Semiring R] [AddCommMonoid M] [Module R M]

omit [Fintype m] [DecidableEq m] in
/-- Read along `e`, the translate of `f` by `(g⁻¹, 1)` is `x ↦ f(g x)`. -/
theorem comp_matrixReadingHomeomorph_mul_left (e : m ≃ n) (g : GL k A)
    (f : LocallyConstant.compactlySupported R (k × n → A) M) :
    (fun x : Matrix k m A ↦ f.val (matrixReadingHomeomorph (.refl k) e (g.val * x))) =
      fun x ↦ (compactlySupportedRep R (GL (k × n) A) _ M
        (kroneckerHom (g⁻¹, 1)) f).val (matrixReadingHomeomorph (.refl k) e x) := by
  classical
  have := Fintype.ofEquiv n e.symm
  funext x
  simp only [compactlySupportedRep_apply_matrixReadingHomeomorph, Equiv.refl_symm,
    GeneralLinearGroup.reindex_refl, MulEquiv.refl_apply, inv_inv, inv_one, map_one, Units.val_one,
    transpose_one, Matrix.mul_one]

/-- Read along `e`, the translate of `f` by `(1, h⁻ᵀ)` is `x ↦ f(x h)`, with `h` reindexed by
`e`. -/
theorem comp_matrixReadingHomeomorph_mul_right (e : m ≃ n) (h : GL n A)
    (f : LocallyConstant.compactlySupported R (k × n → A) M) :
    (fun x : Matrix k m A ↦
        f.val (matrixReadingHomeomorph (.refl k) e
          (x * (GeneralLinearGroup.reindex A e.symm h).val))) =
      fun x ↦ (compactlySupportedRep R (GL (k × n) A) _ M
        (kroneckerHom (1, inverseTranspose h)) f).val (matrixReadingHomeomorph (.refl k) e x) := by
  have hh : (GeneralLinearGroup.reindex A e.symm (inverseTranspose h)⁻¹).valᵀ =
      (GeneralLinearGroup.reindex A e.symm h).val := by
    simp [← map_inv]
  funext x
  simp only [compactlySupportedRep_apply_matrixReadingHomeomorph, inv_one, map_one, Units.val_one,
    Matrix.one_mul, hh]

end RowTranslate

section MatrixReading

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- Read a locally constant function with compact support as a function of matrices, relabelling
rows by `e` and columns by `e'`. -/
def matrixReading (e : m ≃ m') (e' : n ≃ n') :
    LocallyConstant.compactlySupported R (m' × n' → A) M →ₗ[R] (Matrix m n A → M) :=
  FunLike.coeLinearMap R (LocallyConstant (Matrix m n A) M) ∘ₗ
    (LocallyConstant.compactlySupported R (Matrix m n A) M).subtype ∘ₗ
      (LocallyConstant.compactlySupported.congrLeftₗ R M
        (matrixReadingHomeomorph e e').symm).toLinearMap

private theorem matrixReading_eq_coe (e : m ≃ m') (e' : n ≃ n')
    (Ψ : LocallyConstant.compactlySupported R (m' × n' → A) M) :
    matrixReading R M e e' Ψ = (LocallyConstant.compactlySupported.congrLeftₗ R M
      (matrixReadingHomeomorph e e').symm Ψ : LocallyConstant (Matrix m n A) M) := by
  rw [matrixReading, LinearMap.comp_apply, LinearMap.comp_apply, FunLike.coeLinearMap_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]

/-- Evaluate a reading at the entries with the original row and column indices. -/
@[simp]
theorem matrixReading_apply (e : m ≃ m') (e' : n ≃ n')
    (Ψ : LocallyConstant.compactlySupported R (m' × n' → A) M) (y : Matrix m n A) :
    matrixReading R M e e' Ψ y = Ψ.val fun p ↦ y (e.symm p.1) (e'.symm p.2) := by
  simp only [matrixReading_eq_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply,
    Homeomorph.symm_symm, matrixReadingHomeomorph_apply]

/-- A function is determined by its reading. -/
theorem matrixReading_injective (e : m ≃ m') (e' : n ≃ n') :
    Function.Injective (matrixReading (A := A) R M e e') := by
  intro Ψ Ψ' h
  rw [matrixReading_eq_coe, matrixReading_eq_coe] at h
  exact LinearEquiv.injective _ (LocallyConstant.compactlySupported.coeFn_injective h)

/-- The reading of a locally constant function is locally constant. -/
theorem isLocallyConstant_matrixReading (e : m ≃ m') (e' : n ≃ n')
    (Ψ : LocallyConstant.compactlySupported R (m' × n' → A) M) :
    IsLocallyConstant (matrixReading R M e e' Ψ) := by
  rw [matrixReading_eq_coe]
  exact LocallyConstant.isLocallyConstant _

/-- The reading of a function with compact support has compact support. -/
theorem hasCompactSupport_matrixReading (e : m ≃ m') (e' : n ≃ n')
    (Ψ : LocallyConstant.compactlySupported R (m' × n' → A) M) :
    HasCompactSupport (matrixReading R M e e' Ψ) := by
  rw [matrixReading_eq_coe]
  exact LocallyConstant.mem_compactlySupported.1 (Subtype.property _)

/-- If the reading of `Ψ` vanishes off the matrices with a left inverse, then so does `Ψ`. -/
theorem mem_unimodularFrames_of_matrixReading {A : Type*} [Ring A] [TopologicalSpace A]
    [Fintype m] [Fintype m'] [DecidableEq n] [DecidableEq n'] (e : m ≃ m') (e' : n ≃ n')
    {Ψ : LocallyConstant.compactlySupported R (m' × n' → A) M}
    (hΨ : ∀ Y, matrixReading R M e e' Ψ Y ≠ 0 → Y ∈ unimodularFrames A m n) {y : m' × n' → A}
    (hy : Ψ.val y ≠ 0) : Matrix.of (Function.curry y) ∈ unimodularFrames A m' n' :=
  (submatrix_equiv_mem_unimodularFrames_iff e e').mp (hΨ _ (by simpa using hy))

/-- Translating `Ψ` by `(g, 1)` translates its reading by the reindexed `g` on the left. -/
theorem matrixReading_compactlySupportedRep_left {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (e : m ≃ n) (g : GL n A)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    matrixReading R M e (.refl k)
        (compactlySupportedRep R (GL (n × k) A) _ M (kroneckerHom (g, 1)) Ψ) =
      fun y ↦ matrixReading R M e (.refl k) Ψ
        ((GeneralLinearGroup.reindex A e.symm g)⁻¹.val * y) := by
  funext y
  simp only [matrixReading_eq_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply,
    Homeomorph.symm_symm, compactlySupportedRep_apply_matrixReadingHomeomorph, inv_one, map_one,
    Units.val_one, transpose_one, Matrix.mul_one, map_inv]

end MatrixReading

end TauCeti

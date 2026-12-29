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
* `TauCeti.colReading` is the linear map that reads locally constant functions of the entries as
  functions of matrices, reindexing the rows.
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

section ColumnReading

variable [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- The reading `Ψ ↦ (y ↦ Ψ((i, j) ↦ y (e⁻¹ i) j))` of functions on `n × k` vectors as functions of
`m × k` matrices, along an equivalence `e : m ≃ n` of the rows: composition with
`TauCeti.matrixReadingHomeomorph e (.refl k)`. -/
def colReading (e : m ≃ n) :
    LocallyConstant.compactlySupported R (n × k → A) M →ₗ[R] (Matrix m k A → M) :=
  FunLike.coeLinearMap R (LocallyConstant (Matrix m k A) M) ∘ₗ
    (LocallyConstant.compactlySupported R (Matrix m k A) M).subtype ∘ₗ
      (LocallyConstant.compactlySupported.congrLeftₗ R M
        (matrixReadingHomeomorph e (.refl k)).symm).toLinearMap

/-- The reading of `Ψ` is the underlying function of a locally constant function with compact
support. -/
private theorem colReading_eq_coe (e : m ≃ n)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    colReading R M e Ψ = (LocallyConstant.compactlySupported.congrLeftₗ R M
      (matrixReadingHomeomorph e (.refl k)).symm Ψ : LocallyConstant (Matrix m k A) M) := by
  rw [colReading, LinearMap.comp_apply, LinearMap.comp_apply, FunLike.coeLinearMap_apply,
    Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]

@[simp]
theorem colReading_apply (e : m ≃ n) (Ψ : LocallyConstant.compactlySupported R (n × k → A) M)
    (y : Matrix m k A) : colReading R M e Ψ y = Ψ.val fun p ↦ y (e.symm p.1) p.2 := by
  simp only [colReading_eq_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply,
    Homeomorph.symm_symm, matrixReadingHomeomorph_apply, Equiv.refl_symm, Equiv.refl_apply]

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
  (submatrix_equiv_mem_unimodularFrames_iff e (.refl k)).mp (hΨ _ (by simpa using hy))

/-- **The reading is equivariant.** Translating `Ψ` by `(g, 1)` translates its reading along `e` by
`g` reindexed by `e`. -/
theorem colReading_compactlySupportedRep {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k]
    [DecidableEq k] (e : m ≃ n) (g : GL n A)
    (Ψ : LocallyConstant.compactlySupported R (n × k → A) M) :
    colReading R M e (compactlySupportedRep R (GL (n × k) A) _ M (kroneckerHom (g, 1)) Ψ) =
      fun y ↦ colReading R M e Ψ ((GeneralLinearGroup.reindex A e.symm g)⁻¹.val * y) := by
  funext y
  simp only [colReading_eq_coe, LocallyConstant.compactlySupported.congrLeftₗ_apply,
    Homeomorph.symm_symm, compactlySupportedRep_apply_matrixReadingHomeomorph, inv_one, map_one,
    Units.val_one, transpose_one, Matrix.mul_one, map_inv]

end ColumnReading

end TauCeti

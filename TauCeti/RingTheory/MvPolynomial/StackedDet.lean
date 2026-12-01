/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.Block.Subst

/-!
# Two-sided matrix substitutions and stacked determinants

Let `R` be a commutative semiring. On the polynomial ring `MvPolynomial (N × L) R` in the entries
of an `N × L` matrix of indeterminates `x`, the two-sided linear substitution
`MvPolynomial.matrixTwoSidedSubst c g` is `MvPolynomial.linearSubst (cᵀ ⊗ₖ g)`, which replaces
`x` by `cᵀ * x * gᵀ`. When `R` is a commutative ring, given a constant `a × L` matrix `B` and an
indexing map `j : a ⊕ N → L`, the **stacked determinant** `MvPolynomial.stackedDet B j` is the
determinant of `B` stacked over `Matrix.mvPolynomialX N L R`, with columns selected by `j`. When
`e : a ⊕ N ≃ L` is a bijection, the substitution sends `stackedDet (B * gᵀ) e` to
`(det c * det g) • stackedDet B e` (`MvPolynomial.matrixTwoSidedSubst_stackedDet`).

Lifting along `MvPolynomial.rename (Prod.mk τ)` extends both constructions to families of variable
matrices `x_τ` indexed by `τ : Φ` (`MvPolynomial.familyTwoSidedSubst`,
`MvPolynomial.stackedDetAt`, `MvPolynomial.stackedDetProd`), where products of stacked determinants
transform by `∏ τ, (det (c τ) * det (g τ)) ^ Fintype.card (ι τ)`
(`MvPolynomial.familyTwoSidedSubst_stackedDetProd`).

## Main definitions

* `MvPolynomial.matrixTwoSidedSubst`: the `R`-algebra endomorphism `x ↦ cᵀ * x * gᵀ` on
  `MvPolynomial (N × L) R`, defined as `MvPolynomial.linearSubst (cᵀ ⊗ₖ g)`.
* `MvPolynomial.stackedDet`: the determinant of a constant matrix `B` stacked over the variable
  matrix `Matrix.mvPolynomialX N L R`.
* `MvPolynomial.familyTwoSidedSubst`: the simultaneous substitution `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ`
  on `MvPolynomial (Φ × N × L) R`, defined via `MvPolynomial.blockLinearForm`.
* `MvPolynomial.stackedDetAt`, `MvPolynomial.stackedDetProd`: a stacked determinant in block `τ`
  and a product of stacked determinants over `τ : Φ` and `k : ι τ`.

## Main results

* `MvPolynomial.matrixTwoSidedSubst_one`, `MvPolynomial.matrixTwoSidedSubst_comp`,
  `MvPolynomial.aeval_matrixTwoSidedSubst`: functoriality and evaluation of `matrixTwoSidedSubst`.
* `MvPolynomial.aeval_stackedDet`, `MvPolynomial.matrixTwoSidedSubst_stackedDet`: evaluation and
  determinant scaling of `stackedDet`.
* `MvPolynomial.aeval_familyTwoSidedSubst`, `MvPolynomial.aeval_stackedDetAt`,
  `MvPolynomial.aeval_stackedDetProd`, `MvPolynomial.familyTwoSidedSubst_stackedDetAt`,
  `MvPolynomial.familyTwoSidedSubst_stackedDetProd`: evaluation and determinant scaling for
  families and products of stacked determinants.

## Provenance

Adapted from `New.Rows.stackedDet` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` and
`New.Rows.twoSidedSubst`, `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Finset
open scoped Kronecker

namespace MvPolynomial

/-! ### Single-matrix two-sided substitution -/

section SingleMatrixSubst

variable {R N L : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial (N × L) R` substituting `x ↦ cᵀ * x * gᵀ`,
defined as `linearSubst (cᵀ ⊗ₖ g)`. -/
noncomputable def matrixTwoSidedSubst [Fintype N] [Fintype L]
    (c : Matrix N N R) (g : Matrix L L R) :
    MvPolynomial (N × L) R →ₐ[R] MvPolynomial (N × L) R :=
  linearSubst (cᵀ ⊗ₖ g)

/-- Action of `matrixTwoSidedSubst c g` on a single indeterminate `X (p, q)`. -/
@[simp]
theorem matrixTwoSidedSubst_X [Fintype N] [Fintype L]
    (c : Matrix N N R) (g : Matrix L L R) (p : N) (q : L) :
    matrixTwoSidedSubst c g (X (p, q)) =
      ∑ i : N, ∑ j : L, (c i p * g q j) • X (R := R) (i, j) := by
  rw [matrixTwoSidedSubst, linearSubst_X, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, transpose_apply, smul_eq_C_mul]

/-- Substituting the identity matrices on both sides is the identity endomorphism. -/
@[simp]
theorem matrixTwoSidedSubst_one [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] :
    matrixTwoSidedSubst (1 : Matrix N N R) (1 : Matrix L L R) = AlgHom.id R _ := by
  rw [matrixTwoSidedSubst, transpose_one, one_kronecker_one, linearSubst_one]

/-- Composing two-sided substitutions multiplies the row matrices in the same order and the column
matrices in reverse order: `c₁ᵀ (c₂ᵀ x g₂ᵀ) g₁ᵀ = (c₂ c₁)ᵀ x (g₁ g₂)ᵀ`. -/
theorem matrixTwoSidedSubst_comp [Fintype N] [Fintype L]
    (c₁ c₂ : Matrix N N R) (g₁ g₂ : Matrix L L R) :
    (matrixTwoSidedSubst c₂ g₂).comp (matrixTwoSidedSubst c₁ g₁) =
      matrixTwoSidedSubst (c₂ * c₁) (g₁ * g₂) := by
  rw [matrixTwoSidedSubst, matrixTwoSidedSubst, matrixTwoSidedSubst, ← linearSubst_mul,
    ← mul_kronecker_mul, ← transpose_mul]

/-- Evaluating `matrixTwoSidedSubst c g f` at a matrix `M` over an `R`-algebra `S` equals
evaluating `f` at `cᵀ * M * gᵀ`. -/
theorem aeval_matrixTwoSidedSubst [Fintype N] [Fintype L] {S : Type*} [CommSemiring S]
    [Algebra R S] (c : Matrix N N R) (g : Matrix L L R) (M : Matrix N L S)
    (f : MvPolynomial (N × L) R) :
    aeval (Function.uncurry M) (matrixTwoSidedSubst c g f) =
      aeval (Function.uncurry
        ((c.map (algebraMap R S))ᵀ * M * (g.map (algebraMap R S))ᵀ)) f := by
  rw [matrixTwoSidedSubst, aeval_linearSubst]
  congr 2
  funext ⟨p, q⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply, kroneckerMap_apply,
    transpose_apply, Function.uncurry, Matrix.mul_apply, Finset.sum_mul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end SingleMatrixSubst

/-! ### Single-matrix stacked determinant -/

section SingleMatrixDet

variable {R N L a : Type*} [CommRing R]

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `B`
(rows `a`) stacked over the variable matrix `Matrix.mvPolynomialX N L R` (rows `N`), both with
columns `L`. -/
noncomputable def stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (N × L) R :=
  (((B.map C).fromRows (mvPolynomialX N L R)).submatrix id j).det

/-- Unfolding lemma for `MvPolynomial.stackedDet`. -/
theorem stackedDet_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDet B j = (((B.map C).fromRows (mvPolynomialX N L R)).submatrix id j).det :=
  (rfl)

/-- Evaluating `stackedDet B j` at a matrix `M` over an `R`-algebra `S` gives the determinant of
`B` stacked over `M` with columns selected by `j`. -/
theorem aeval_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (B : Matrix a L R) (j : a ⊕ N → L) (M : Matrix N L S) :
    aeval (Function.uncurry M) (stackedDet B j) =
      (((B.map (algebraMap R S)).fromRows M).submatrix id j).det := by
  rw [stackedDet_def, AlgHom.map_det]
  congr 1
  ext (i | i) k <;> simp [mvPolynomialX_apply, Function.uncurry]

/-- Matrix factorization underlying `matrixTwoSidedSubst_stackedDet`: applying
`matrixTwoSidedSubst c g` entrywise to `(B * gᵀ; x)` (with columns ordered by `e`) produces
`diag(1, c)ᵀ * (B; x) * (g.submatrix e e)ᵀ`. -/
private theorem map_matrixTwoSidedSubst_stackedMatrix [Fintype a] [Fintype N] [Fintype L]
    [DecidableEq a] [DecidableEq N]
    (e : a ⊕ N ≃ L) (B : Matrix a L R) (c : Matrix N N R) (g : Matrix L L R) :
    (matrixTwoSidedSubst c g).mapMatrix
        ((((B * gᵀ).map C).fromRows (mvPolynomialX N L R)).submatrix id e) =
      C.mapMatrix (fromBlocks 1 0 0 c)ᵀ *
        ((((B.map C).fromRows (mvPolynomialX N L R)).submatrix id e) *
          C.mapMatrix (g.submatrix e e)ᵀ) := by
  refine Matrix.ext fun i j ↦ ?_
  cases i with
  | inl i =>
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      fromRows_apply_inl, algHom_C, algebraMap_eq, Matrix.mul_apply, RingHom.mapMatrix_apply,
      fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Fintype.sum_sum_type, Matrix.one_apply, Matrix.zero_apply, apply_ite C, map_one, map_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, transpose_apply, ← e.sum_comp, map_add, map_sum, map_mul]
  | inr i =>
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      fromRows_apply_inr, mvPolynomialX_apply, matrixTwoSidedSubst_X, RingHom.mapMatrix_apply,
      Matrix.mul_apply, fromBlocks_transpose, transpose_one, transpose_zero, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Fintype.sum_sum_type, Matrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add, transpose_apply, ← e.sum_comp, smul_eq_C_mul, map_mul,
      mul_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Substituting `x ↦ cᵀ * x * gᵀ` sends `stackedDet (B * gᵀ) e` to
`(det c * det g) • stackedDet B e`. -/
@[simp]
theorem matrixTwoSidedSubst_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (B : Matrix a L R) (c : Matrix N N R) (g : Matrix L L R) :
    matrixTwoSidedSubst c g (stackedDet (B * gᵀ) e) =
      (c.det * g.det) • stackedDet B e := by
  rw [stackedDet_def, AlgHom.map_det, map_matrixTwoSidedSubst_stackedMatrix]
  simp only [det_mul, ← RingHom.map_det, det_transpose, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_submatrix_equiv_self, smul_eq_C_mul, map_mul, stackedDet_def]
  ring

end SingleMatrixDet

/-! ### Families of variable matrices -/

section FamilySubst

variable {R Φ N L : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial (Φ × N × L) R` substituting
`x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` simultaneously in each block `τ : Φ`, defined via
`MvPolynomial.blockLinearForm`. -/
noncomputable def familyTwoSidedSubst [Fintype N] [Fintype L]
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    MvPolynomial (Φ × N × L) R →ₐ[R] MvPolynomial (Φ × N × L) R :=
  aeval (blockLinearForm fun τ p q ↦ ((c τ)ᵀ ⊗ₖ g τ) p q)

/-- Action of `familyTwoSidedSubst c g` on a single indeterminate `X (τ, p, q)`. -/
@[simp]
theorem familyTwoSidedSubst_X [Fintype N] [Fintype L]
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) (τ : Φ) (p : N) (q : L) :
    familyTwoSidedSubst c g (X (τ, p, q)) =
      ∑ i : N, ∑ j : L, (c τ i p * g τ q j) • X (R := R) (τ, i, j) := by
  rw [familyTwoSidedSubst, aeval_X, blockLinearForm_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, transpose_apply, smul_eq_C_mul]

/-- Substituting the identity matrices in every block is the identity endomorphism. -/
@[simp]
theorem familyTwoSidedSubst_one [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] :
    familyTwoSidedSubst (fun _ : Φ ↦ (1 : Matrix N N R)) (fun _ : Φ ↦ (1 : Matrix L L R)) =
      AlgHom.id R _ := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  simp [Matrix.one_apply]

/-- On polynomials depending only on block `τ`, `familyTwoSidedSubst c g` agrees with
`matrixTwoSidedSubst (c τ) (g τ)`. -/
theorem familyTwoSidedSubst_rename [Fintype N] [Fintype L]
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) (τ : Φ) (f : MvPolynomial (N × L) R) :
    familyTwoSidedSubst c g (rename (Prod.mk τ) f) =
      rename (Prod.mk τ) (matrixTwoSidedSubst (c τ) (g τ) f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨p, q⟩ ↦ ?_) f
  simp

/-- Composing simultaneous two-sided substitutions multiplies the row matrices in the same order
and the column matrices in reverse order in each block `τ`. -/
theorem familyTwoSidedSubst_comp [Fintype N] [Fintype L]
    (c₁ c₂ : Φ → Matrix N N R) (g₁ g₂ : Φ → Matrix L L R) :
    (familyTwoSidedSubst c₂ g₂).comp (familyTwoSidedSubst c₁ g₁) =
      familyTwoSidedSubst (fun τ ↦ c₂ τ * c₁ τ) (fun τ ↦ g₁ τ * g₂ τ) := by
  refine algHom_ext fun ⟨τ, p, q⟩ ↦ ?_
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyTwoSidedSubst_rename, familyTwoSidedSubst_rename,
    familyTwoSidedSubst_rename]
  exact congrArg (rename (Prod.mk τ))
    (AlgHom.congr_fun (matrixTwoSidedSubst_comp (c₁ τ) (c₂ τ) (g₁ τ) (g₂ τ)) (X (p, q)))

/-- Evaluating `familyTwoSidedSubst c g f` at a family of matrices `M` over an `R`-algebra `S`
equals evaluating `f` at `τ ↦ (c τ)ᵀ * M τ * (g τ)ᵀ`. -/
theorem aeval_familyTwoSidedSubst [Fintype N] [Fintype L] {S : Type*} [CommSemiring S]
    [Algebra R S] (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) (M : Φ → Matrix N L S)
    (f : MvPolynomial (Φ × N × L) R) :
    aeval (fun v : Φ × N × L ↦ M v.1 v.2.1 v.2.2) (familyTwoSidedSubst c g f) =
      aeval (fun v : Φ × N × L ↦
        (((c v.1).map (algebraMap R S))ᵀ * M v.1 * ((g v.1).map (algebraMap R S))ᵀ)
          v.2.1 v.2.2) f := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨τ, p, q⟩ ↦ ?_) f
  have hX : X (R := R) (τ, p, q) = rename (Prod.mk τ) (X (p, q)) := (rename_X _ _).symm
  rw [AlgHom.comp_apply, hX, familyTwoSidedSubst_rename, aeval_rename, aeval_rename]
  exact aeval_matrixTwoSidedSubst (c τ) (g τ) (M τ) (X (p, q))

end FamilySubst

/-! ### Products of stacked determinants -/

section FamilyDet

variable {R Φ N L a : Type*} [CommRing R]

/-- The stacked determinant of a constant matrix `B` over the `τ`-th variable matrix `x_τ`. -/
noncomputable def stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (stackedDet B j)

/-- Unfolding lemma for `MvPolynomial.stackedDetAt`. -/
theorem stackedDetAt_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDetAt τ B j = rename (Prod.mk τ) (stackedDet B j) :=
  (rfl)

/-- `stackedDetAt τ B j` is the determinant of `B` stacked over
`(mvPolynomialX N L R).map (rename (Prod.mk τ))`. -/
theorem stackedDetAt_eq_det [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDetAt τ B j =
      (((B.map C).fromRows ((mvPolynomialX N L R).map (rename (Prod.mk τ)))).submatrix id j).det :=
  by
  rw [stackedDetAt_def, stackedDet_def, AlgHom.map_det]
  congr 1
  ext (i | i) k <;> simp

/-- Evaluating `stackedDetAt τ B j` at a family of matrices `M` over an `R`-algebra `S` gives the
determinant of `B` stacked over `M τ` with columns selected by `j`. -/
theorem aeval_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) (M : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ M v.1 v.2.1 v.2.2) (stackedDetAt τ B j) =
      (((B.map (algebraMap R S)).fromRows (M τ)).submatrix id j).det := by
  rw [stackedDetAt_def, aeval_rename]
  exact aeval_stackedDet B j (M τ)

/-- Substituting `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` sends `stackedDetAt τ (B * (g τ)ᵀ) e` to
`(det (c τ) * det (g τ)) • stackedDetAt τ B e`. -/
@[simp]
theorem familyTwoSidedSubst_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (τ : Φ) (B : Matrix a L R)
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    familyTwoSidedSubst c g (stackedDetAt τ (B * (g τ)ᵀ) e) =
      ((c τ).det * (g τ).det) • stackedDetAt τ B e := by
  rw [stackedDetAt_def, familyTwoSidedSubst_rename, matrixTwoSidedSubst_stackedDet, map_smul,
    ← stackedDetAt_def]

/-- The product over `τ : Φ` and `k : ι τ` of the stacked determinants of `M τ k` over `x_τ`. -/
noncomputable def stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) : MvPolynomial (Φ × N × L) R :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j

/-- Unfolding lemma for `MvPolynomial.stackedDetProd`. -/
theorem stackedDetProd_def [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) :
    stackedDetProd j M = ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j :=
  (rfl)

/-- Evaluating `stackedDetProd j M` at a family of matrices `Y` over an `R`-algebra `S` gives the
product of the stacked determinants of `M τ k` over `Y τ` with columns selected by `j`. -/
theorem aeval_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    {S : Type*} [CommRing S] [Algebra R S]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) (Y : Φ → Matrix N L S) :
    aeval (fun v : Φ × N × L ↦ Y v.1 v.2.1 v.2.2) (stackedDetProd j M) =
      ∏ τ : Φ, ∏ k : ι τ,
        ((((M τ k).map (algebraMap R S)).fromRows (Y τ)).submatrix id j).det := by
  simp only [stackedDetProd_def, map_prod, aeval_stackedDetAt]

/-- Substituting `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` sends the product of stacked determinants for
`M τ k * (g τ)ᵀ` to `(∏ τ, (det (c τ) * det (g τ)) ^ Fintype.card (ι τ)) • stackedDetProd e M`. -/
@[simp]
theorem familyTwoSidedSubst_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (e : a ⊕ N ≃ L) (M : (τ : Φ) → ι τ → Matrix a L R)
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    familyTwoSidedSubst c g (stackedDetProd e fun τ k ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  simp only [stackedDetProd_def, map_prod, familyTwoSidedSubst_stackedDetAt, Finset.prod_smul,
    Finset.prod_const, Finset.card_univ]

end FamilyDet

end MvPolynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Two-sided matrix substitutions and stacked determinants

Let `R` be a commutative semiring. On the polynomial ring `MvPolynomial (N × L) R` in the entries
of an `N × L` matrix of indeterminates `x`, the two-sided linear substitution
`MvPolynomial.matrixTwoSidedSubst c g` replaces `x` by `cᵀ * x * gᵀ`. When `R` is a commutative
ring, given a constant `a × L` matrix `B` and an indexing map `j : a ⊕ N → L`, the **stacked
determinant** `MvPolynomial.stackedDet B j` is the determinant of `B` stacked over `x`, with
columns selected by `j`. When `e : a ⊕ N ≃ L` is a bijection, the substitution multiplies
`stackedDet (B * gᵀ) e` by `det c * det g` (`MvPolynomial.matrixTwoSidedSubst_stackedDet`).

Lifting along `MvPolynomial.rename (Prod.mk τ)` extends both constructions to families of variable
matrices `x_τ` indexed by `τ : Φ` (`MvPolynomial.familyTwoSidedSubst`,
`MvPolynomial.stackedDetAt`, `MvPolynomial.stackedDetProd`), where products of stacked determinants
transform by `∏ τ, (det (c τ) * det (g τ)) ^ Fintype.card (ι τ)`
(`MvPolynomial.familyTwoSidedSubst_stackedDetProd`).

## Main definitions

* `MvPolynomial.matrixTwoSidedSubst`: the `R`-algebra endomorphism `x ↦ cᵀ * x * gᵀ` on
  `MvPolynomial (N × L) R`.
* `MvPolynomial.stackedDet`: the determinant of a constant matrix `B` stacked over the variable
  matrix `x`.
* `MvPolynomial.familyTwoSidedSubst`: the simultaneous substitution `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ`
  on `MvPolynomial (Φ × N × L) R`.
* `MvPolynomial.stackedDetAt`, `MvPolynomial.stackedDetProd`: a stacked determinant in block `τ`
  and a product of stacked determinants over `τ : Φ` and `k : ι τ`.

## Main results

* `MvPolynomial.matrixTwoSidedSubst_one`, `MvPolynomial.matrixTwoSidedSubst_comp`,
  `MvPolynomial.aeval_matrixTwoSidedSubst`: functoriality and evaluation of `matrixTwoSidedSubst`.
* `MvPolynomial.aeval_stackedDet`, `MvPolynomial.matrixTwoSidedSubst_stackedDet`: evaluation and
  determinant scaling of `stackedDet`.
* `MvPolynomial.familyTwoSidedSubst_stackedDetAt`,
  `MvPolynomial.familyTwoSidedSubst_stackedDetProd`: determinant scaling for families and products
  of stacked determinants.

## Provenance

Adapted from `New.Rows.stackedDet` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean` and
`New.Rows.twoSidedSubst`, `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd` in
`src/New/OneLift/ComparisonOperator/DeterminantProducts.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Finset

namespace MvPolynomial

/-! ### Single-matrix two-sided substitution -/

section SingleMatrixSubst

variable {R N L : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial (N × L) R` substituting `x ↦ cᵀ * x * gᵀ`, i.e.,
sending `X (p, q)` to `∑ i, ∑ j, (c i p * g q j) • X (i, j)`. -/
noncomputable def matrixTwoSidedSubst [Fintype N] [Fintype L]
    (c : Matrix N N R) (g : Matrix L L R) :
    MvPolynomial (N × L) R →ₐ[R] MvPolynomial (N × L) R :=
  aeval (R := R) fun (p, q) ↦ ∑ i : N, ∑ j : L, (c i p * g q j) • X (R := R) (i, j)

/-- Action of `matrixTwoSidedSubst c g` on a single indeterminate `X (p, q)`. -/
@[simp]
theorem matrixTwoSidedSubst_X [Fintype N] [Fintype L]
    (c : Matrix N N R) (g : Matrix L L R) (p : N) (q : L) :
    matrixTwoSidedSubst c g (X (p, q)) =
      ∑ i : N, ∑ j : L, (c i p * g q j) • X (R := R) (i, j) :=
  aeval_X _ (p, q)

/-- Substituting the identity matrices on both sides is the identity endomorphism. -/
@[simp]
theorem matrixTwoSidedSubst_one [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] :
    matrixTwoSidedSubst (1 : Matrix N N R) (1 : Matrix L L R) = AlgHom.id R _ := by
  refine algHom_ext fun ⟨p, q⟩ ↦ ?_
  simp [Matrix.one_apply]

/-- Composing two-sided substitutions multiplies the row matrices in the same order and the column
matrices in reverse order: `c₁ᵀ (c₂ᵀ x g₂ᵀ) g₁ᵀ = (c₂ c₁)ᵀ x (g₁ g₂)ᵀ`. -/
theorem matrixTwoSidedSubst_comp [Fintype N] [Fintype L]
    (c₁ c₂ : Matrix N N R) (g₁ g₂ : Matrix L L R) :
    (matrixTwoSidedSubst c₂ g₂).comp (matrixTwoSidedSubst c₁ g₁) =
      matrixTwoSidedSubst (c₂ * c₁) (g₁ * g₂) := by
  refine algHom_ext fun ⟨p, q⟩ ↦ ?_
  simp only [AlgHom.comp_apply, matrixTwoSidedSubst_X, map_sum, map_smul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, smul_smul,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun ⟨⟨i, j⟩, ⟨r, s⟩⟩ ↦ (r, s, j, i)
      invFun := fun ⟨r, s, j, i⟩ ↦ ((i, j), (r, s))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl } _ _ fun ⟨⟨i, j⟩, ⟨r, s⟩⟩ ↦ ?_
  simp only [Equiv.coe_fn_mk]
  congr 1
  ring

/-- Evaluating `matrixTwoSidedSubst c g f` at a matrix `M` over an `R`-algebra `S` equals
evaluating `f` at `cᵀ * M * gᵀ`. -/
theorem aeval_matrixTwoSidedSubst [Fintype N] [Fintype L] {S : Type*} [CommSemiring S]
    [Algebra R S] (c : Matrix N N R) (g : Matrix L L R) (M : Matrix N L S)
    (f : MvPolynomial (N × L) R) :
    aeval (Function.uncurry M) (matrixTwoSidedSubst c g f) =
      aeval (Function.uncurry
        ((c.map (algebraMap R S))ᵀ * M * (g.map (algebraMap R S))ᵀ)) f := by
  rw [← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun ⟨p, q⟩ ↦ ?_) f
  simp only [AlgHom.comp_apply, matrixTwoSidedSubst_X, map_sum, aeval_X, Function.uncurry,
    Algebra.smul_def, map_mul, AlgHom.commutes, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end SingleMatrixSubst

/-! ### Single-matrix stacked determinant -/

section SingleMatrixDet

variable {R N L a : Type*} [CommRing R]

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `B`
(rows `a`) stacked over the variable matrix `X (i, l)` (rows `N`), both with columns `L`. -/
noncomputable def stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (N × L) R :=
  (((B.map C).fromRows (Matrix.of fun (i : N) (l : L) ↦ X (i, l))).submatrix id j).det

/-- Evaluating `stackedDet B j` at a matrix `M` over an `R`-algebra `S` gives the determinant of
`B` stacked over `M` with columns selected by `j`. -/
theorem aeval_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    {S : Type*} [CommRing S] [Algebra R S]
    (B : Matrix a L R) (j : a ⊕ N → L) (M : Matrix N L S) :
    aeval (Function.uncurry M) (stackedDet B j) =
      (((B.map (algebraMap R S)).fromRows M).submatrix id j).det := by
  rw [stackedDet, AlgHom.map_det]
  congr 1
  ext (i | i) k <;> simp [Function.uncurry]

/-- Substituting `x ↦ cᵀ * x * gᵀ` in `stackedDet (B * gᵀ) e` multiplies `stackedDet B e` by
`det c * det g`. -/
theorem matrixTwoSidedSubst_stackedDet [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (B : Matrix a L R) (c : Matrix N N R) (g : Matrix L L R) :
    matrixTwoSidedSubst c g (stackedDet (B * gᵀ) e) =
      (c.det * g.det) • stackedDet B e := by
  let A : Matrix (a ⊕ N) (a ⊕ N) (MvPolynomial (N × L) R) :=
    ((B.map C).fromRows (Matrix.of fun i l ↦ X (i, l))).submatrix id e
  have h_left : matrixTwoSidedSubst c g (stackedDet (B * gᵀ) e) =
      (C.mapMatrix (fromBlocks 1 0 0 c)ᵀ * (A * C.mapMatrix (g.submatrix e e)ᵀ)).det := by
    rw [stackedDet, AlgHom.map_det]
    congr 1
    ext (i | i) j
    · simp [A, Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp]
    · simp [A, Matrix.mul_apply, Finset.mul_sum, mul_add, mul_assoc, mul_comm, ← e.sum_comp,
        smul_eq_C_mul]
  rw [h_left]
  simp only [det_mul, ← RingHom.map_det, det_transpose, det_fromBlocks_zero₂₁, det_one, one_mul,
    det_submatrix_equiv_self, smul_eq_C_mul, map_mul, A, stackedDet]
  ring

end SingleMatrixDet

/-! ### Families of variable matrices -/

section FamilySubst

variable {R Φ N L : Type*} [CommSemiring R]

/-- The `R`-algebra endomorphism of `MvPolynomial (Φ × N × L) R` substituting
`x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` simultaneously in each block `τ : Φ`. -/
noncomputable def familyTwoSidedSubst [Fintype N] [Fintype L]
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    MvPolynomial (Φ × N × L) R →ₐ[R] MvPolynomial (Φ × N × L) R :=
  aeval (R := R) fun (τ, p, q) ↦
    ∑ i : N, ∑ j : L, (c τ i p * g τ q j) • X (R := R) (τ, i, j)

/-- Action of `familyTwoSidedSubst c g` on a single indeterminate `X (τ, p, q)`. -/
@[simp]
theorem familyTwoSidedSubst_X [Fintype N] [Fintype L]
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) (τ : Φ) (p : N) (q : L) :
    familyTwoSidedSubst c g (X (τ, p, q)) =
      ∑ i : N, ∑ j : L, (c τ i p * g τ q j) • X (R := R) (τ, i, j) :=
  aeval_X _ (τ, p, q)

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

end FamilySubst

/-! ### Products of stacked determinants -/

section FamilyDet

variable {R Φ N L a : Type*} [CommRing R]

/-- The stacked determinant of a constant matrix `B` over the `τ`-th variable matrix `x_τ`. -/
noncomputable def stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) : MvPolynomial (Φ × N × L) R :=
  rename (Prod.mk τ) (stackedDet B j)

/-- `stackedDetAt τ B j` is the determinant of `B` stacked over `X (τ, i, l)`. -/
theorem stackedDetAt_eq_det [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    (τ : Φ) (B : Matrix a L R) (j : a ⊕ N → L) :
    stackedDetAt τ B j =
      (((B.map C).fromRows (Matrix.of fun (i : N) (l : L) ↦ X (τ, i, l))).submatrix id j).det := by
  rw [stackedDetAt, stackedDet, AlgHom.map_det]
  congr 1
  ext (i | i) k <;> simp

/-- Substituting `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` in `stackedDetAt τ (B * (g τ)ᵀ) e` multiplies
`stackedDetAt τ B e` by `det (c τ) * det (g τ)`. -/
theorem familyTwoSidedSubst_stackedDetAt [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L]
    (e : a ⊕ N ≃ L) (τ : Φ) (B : Matrix a L R)
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    familyTwoSidedSubst c g (stackedDetAt τ (B * (g τ)ᵀ) e) =
      ((c τ).det * (g τ).det) • stackedDetAt τ B e := by
  rw [stackedDetAt, familyTwoSidedSubst_rename, matrixTwoSidedSubst_stackedDet, map_smul,
    ← stackedDetAt]

/-- The product over `τ : Φ` and `k : ι τ` of the stacked determinants of `M τ k` over `x_τ`. -/
noncomputable def stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (j : a ⊕ N → L) (M : (τ : Φ) → ι τ → Matrix a L R) : MvPolynomial (Φ × N × L) R :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDetAt τ (M τ k) j

/-- Substituting `x_τ ↦ (c τ)ᵀ * x_τ * (g τ)ᵀ` in the product of stacked determinants for
`M τ k * (g τ)ᵀ` multiplies `stackedDetProd e M` by
`∏ τ, (det (c τ) * det (g τ)) ^ Fintype.card (ι τ)`. -/
theorem familyTwoSidedSubst_stackedDetProd [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] [Fintype Φ] {ι : Φ → Type*} [∀ τ : Φ, Fintype (ι τ)]
    (e : a ⊕ N ≃ L) (M : (τ : Φ) → ι τ → Matrix a L R)
    (c : Φ → Matrix N N R) (g : Φ → Matrix L L R) :
    familyTwoSidedSubst c g (stackedDetProd e fun τ k ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  simp only [stackedDetProd, map_prod, familyTwoSidedSubst_stackedDetAt, Finset.prod_smul,
    Finset.prod_const, Finset.card_univ]

end FamilyDet

end MvPolynomial

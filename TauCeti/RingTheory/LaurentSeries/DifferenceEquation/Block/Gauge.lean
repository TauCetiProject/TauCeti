/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.RowScaling
import TauCeti.Data.Int.Bounds
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Formal
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.Data.Matrix.Mul
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart.Triangular
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-!
# Formal upper block unipotent gauges for integral-slope q-difference systems

Let `K` be a field, `q : Kˣ`, and `μ : ι → ℤ` an integral slope labelling on a finite index
type `ι`. For a constant matrix `C`, the formal graded model `scaleRowsBySlope μ C` has entries
`X ^ (-μ i) * C i j` over the formal Laurent series field `K⸨X⸩`.

This file constructs the formal single-block `q`-difference operator
`Y ↦ Y(qX) (X^(-n) B) - (X^(-m) A) Y(X)` (`blockDiffOp`), records its coefficientwise forward
recurrence (`coeff_blockDiffOp_apply`), and proves that for `m < n` and invertible `B` it is a
bijection on `Matrix α β K⸨X⸩` (`blockDiffOp_bijective`, `blockDiffEquiv`) by reduction to
`Matrix.rescale_map_sub_mul_mul_bijective`.

By induction on the slope gap `μ j - μ i`, any two block upper triangular systems `A₁, A₂` over
`K⸨X⸩` sharing the diagonal blocks of `scaleRowsBySlope μ C.val` (for `C ∈ GL ι K` block upper
triangular) are connected by a unique block upper unitriangular formal gauge `G` satisfying
`G.map (rescale q) * A₁ = A₂ * G` (`existsUnique_blockUnitriangular_map_rescale_mul_eq`). In
particular, every such system `A` admits a unique formal upper block unipotent trivialization
`formalGauge` from the block-diagonal model to `A`, compatible with inversion, composition,
and Levi conjugation.

Transposition with inverse dilation (`blockDiffOp_transpose_rescale`) gives the reverse
strict inequality case `blockDiffOp_bijective_of_gt` when the target block is invertible.

## References

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §3.1 and Appendix A.7.
-/

public noncomputable section

open Matrix TauCeti.BlockTriangularGroup
open scoped LaurentSeries

namespace TauCeti.LaurentSeries

section Model

variable {R ι κ : Type*}

/-- The formal matrix `X ^ (-μ i) * C i j` over `R⸨X⸩` obtained by scaling the `i`-th row of
the constant matrix `C` by `X ^ (-μ i)`. -/
def scaleRowsBySlope [Zero R] (μ : ι → ℤ) (C : Matrix ι κ R) : Matrix ι κ R⸨X⸩ :=
  Matrix.of fun i j ↦ HahnSeries.single (-μ i) (C i j)

/-- Entrywise formula for scaling rows by powers of `X`. -/
@[simp]
theorem scaleRowsBySlope_apply [Zero R] (μ : ι → ℤ) (C : Matrix ι κ R) (i : ι) (j : κ) :
    scaleRowsBySlope μ C i j = HahnSeries.single (-μ i) (C i j) := (rfl)

theorem scaleRowsBySlope_eq_scaleRowsByWeight [Semiring R] (μ : ι → ℤ) (C : Matrix ι κ R) :
    scaleRowsBySlope μ C = RingHom.scaleRowsByWeight HahnSeries.C
      (fun d ↦ HahnSeries.single (-d) (1 : R)) μ C := by
  ext i j
  simp only [scaleRowsBySlope_apply, RingHom.scaleRowsByWeight_apply, HahnSeries.C_apply,
    HahnSeries.single_mul_single, add_zero, one_mul]
/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlope μ C`. -/
theorem blockTriangular_scaleRowsBySlope [Zero R] (μ : ι → ℤ) {C : Matrix ι ι R}
    (hC : C.BlockTriangular μ) : (scaleRowsBySlope μ C).BlockTriangular μ := fun i j hij ↦ by
  simp [hC hij]

/-- If `A` agrees with `scaleRowsBySlope μ C` on equal-slope entries, its diagonal block
at slope `m` is `X ^ (-m)` times the constant-series image of the corresponding block of `C`. -/
theorem toSquareBlock_eq_smul_of_eq_scaleRowsBySlope [Semiring R] {μ : ι → ℤ} {C : Matrix ι ι R}
    {A : Matrix ι ι R⸨X⸩} (m : ℤ)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    A.toSquareBlock μ m =
      HahnSeries.single (-m) (1 : R) • (C.toSquareBlock μ m).map HahnSeries.C := by
  simp only [scaleRowsBySlope_eq_scaleRowsByWeight] at hA
  exact RingHom.toSquareBlock_eq_smul_of_eq_scaleRowsByWeight _ _ m hA

/-- Row scaling is multiplication by a diagonal matrix of Laurent monomials. -/
theorem scaleRowsBySlope_eq_diagonal_mul [Semiring R] [Fintype ι] [DecidableEq ι]
    (μ : ι → ℤ) (C : Matrix ι κ R) :
    scaleRowsBySlope μ C =
      Matrix.diagonal (fun i ↦ HahnSeries.single (-μ i) (1 : R)) * C.map HahnSeries.C := by
  simp only [scaleRowsBySlope_eq_scaleRowsByWeight, RingHom.scaleRowsByWeight_eq_diagonal_mul,
    Function.comp_def]

/-- Scaling rows by powers of `X` preserves invertibility of a constant invertible matrix. -/
theorem isUnit_scaleRowsBySlope [Semiring R] [Fintype ι] [DecidableEq ι] (μ : ι → ℤ)
    (C : GL ι R) : IsUnit (scaleRowsBySlope μ C.val) := by
  rw [scaleRowsBySlope_eq_scaleRowsByWeight]
  refine RingHom.isUnit_scaleRowsByWeight _ _ _ _ (fun i ↦ ?_)
  rw [← val_unitX_zpow]
  exact Units.isUnit _

/-- Conjugating `scaleRowsBySlope μ C` by a constant Levi element `D ∈ leviSubgroup μ R`
conjugates `C` by `D`. -/
theorem conj_scaleRowsBySlope_of_mem_leviSubgroup
    [CommRing R] [Fintype ι] [DecidableEq ι]
    {μ : ι → ℤ} (C : Matrix ι ι R) {D : GL ι R} (hD : D ∈ leviSubgroup μ R) :
    D.val.map (algebraMap R R⸨X⸩) * scaleRowsBySlope μ C *
        D⁻¹.val.map (algebraMap R R⸨X⸩) =
      scaleRowsBySlope μ (D.val * C * D⁻¹.val) := by
  rw [algebraMap_eq_C]
  have hcomm : Commute (Matrix.diagonal (fun i ↦ HahnSeries.single (-μ i) (1 : R)))
      (D.val.map HahnSeries.C) := by
    apply TauCeti.commute_diagonal_of_apply_eq_zero
    intro i j hij
    rw [Matrix.map_apply, (mem_leviSubgroup μ).mp hD i j (fun h ↦ hij (by rw [h])), map_zero]
  rw [scaleRowsBySlope_eq_diagonal_mul, scaleRowsBySlope_eq_diagonal_mul,
    Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← hcomm.eq]
  simp only [Matrix.mul_assoc]

section
variable [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Conjugation by a Levi element transports the prescribed graded diagonal blocks. -/
theorem conj_apply_eq_scaleRowsBySlope_of_mem_leviSubgroup {μ : ι → ℤ} {C : Matrix ι ι R}
    {D : GL ι R}
    (hD : D ∈ leviSubgroup μ R) {A : Matrix ι ι R⸨X⸩}
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j)
    (i j : ι) (h : μ i = μ j) :
    (D.val.map (algebraMap R R⸨X⸩) * A * D⁻¹.val.map (algebraMap R R⸨X⸩)) i j =
      scaleRowsBySlope μ (D.val * C * D⁻¹.val) i j := by
  rw [algebraMap_eq_C]
  simp only [scaleRowsBySlope_eq_scaleRowsByWeight] at hA ⊢
  exact RingHom.map_mul_mul_map_apply_eq_scaleRowsByWeight _ _ ((mem_leviSubgroup μ).mp hD)
    ((mem_leviSubgroup μ).mp ((leviSubgroup μ R).inv_mem hD)) hA i j h

end

end Model

section BlockDiff

-- Rescaling is linear for the coefficientwise Hahn-series module. Use its algebra instance
-- for the weighted difference operator and its inverse construction. In this section,
-- `HahnSeries.C_eq_algebraMap` describes that instance's coefficient map.
attribute [local instance 1100] HahnSeries.instAlgebra

section BlockDiffOp

variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]

/-- The formal linear block difference operator
`Y ↦ Y(qX) (X^(-n) B) - (X^(-m) A) Y(X)` on `α × β` matrices over `R⸨X⸩`. -/
def blockDiffOp (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R) :
    Matrix α β R⸨X⸩ →ₗ[R] Matrix α β R⸨X⸩ :=
  LinearMap.weightedBlockDiff (K := R) (L := R⸨X⸩) (rescale q).toLinearMap
    (fun d ↦ HahnSeries.single (-d) (1 : R)) m n A B

/-- Evaluation of the formal block difference operator. -/
@[simp]
theorem blockDiffOp_apply (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R)
    (X : Matrix α β R⸨X⸩) :
    blockDiffOp q m n A B X =
      X.map (rescale q) * (HahnSeries.single (-n) (1 : R) • B.map HahnSeries.C) -
        (HahnSeries.single (-m) (1 : R) • A.map HahnSeries.C) * X := by
  have hrescale : ((rescale q).toLinearMap : R⸨X⸩ → R⸨X⸩) = ⇑(rescale q) :=
    funext ((rescale q).toLinearMap_apply)
  simp only [blockDiffOp, LinearMap.weightedBlockDiff_apply, LinearMap.mapMatrix_apply,
    hrescale, ← HahnSeries.C_eq_algebraMap]

/-- Multiplying the formal block difference operator by `X ^ n` removes the shift on the
rescaled term and leaves the slope gap `n - m` on the second term. -/
theorem single_smul_blockDiffOp (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R)
    (X : Matrix α β R⸨X⸩) :
    HahnSeries.single n (1 : R) • blockDiffOp q m n A B X =
      X.map (rescale q) * B.map HahnSeries.C -
        (HahnSeries.single (n - m) (1 : R) • A.map HahnSeries.C) * X := by
  simp only [blockDiffOp_apply, Matrix.mul_smul, Matrix.smul_mul, sub_eq_add_neg, smul_add,
    smul_neg, smul_smul, HahnSeries.single_mul_single, mul_one, add_neg_cancel,
    HahnSeries.single_zero_one, one_smul]

/-- If `Y_ℓ` is the coefficient matrix of the input in degree `ℓ`, the degree-`k` coefficient
of the output is `q ^ (k + n) Y_{k + n} B - A Y_{k + m}`. This gives a forward recurrence
when `m < n`. -/
theorem coeff_blockDiffOp_apply (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R)
    (X : Matrix α β R⸨X⸩) (i : α) (j : β) (k : ℤ) :
    (blockDiffOp q m n A B X i j).coeff k =
      ↑(q ^ (k + n)) * ((X.map fun f ↦ f.coeff (k + n)) * B) i j -
        (A * (X.map fun f ↦ f.coeff (k + m))) i j := by
  have h1 : (X.map (rescale q) *
        (HahnSeries.single (-n) (1 : R) • B.map (HahnSeries.C (Γ := ℤ) (R := R)))) i j =
      HahnSeries.single (-n) (1 : R) *
        (X.map (rescale q) * B.map (HahnSeries.C (Γ := ℤ) (R := R))) i j := by
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have h2 : ((HahnSeries.single (-m) (1 : R) • A.map (HahnSeries.C (Γ := ℤ) (R := R))) * X) i j =
      HahnSeries.single (-m) (1 : R) * (A.map (HahnSeries.C (Γ := ℤ) (R := R)) * X) i j := by
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [blockDiffOp_apply, Matrix.sub_apply, h1, h2, HahnSeries.coeff_sub,
    HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add, Matrix.mul_apply, Matrix.map_apply,
    HahnSeries.coeff_sum, HahnSeries.C_apply,
    HahnSeries.coeff_mul_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    coeff_rescale, smul_eq_mul, Finset.mul_sum, mul_assoc]

end BlockDiffOp

section BlockDiffEquiv

variable {K α β : Type*} [Field K] [Fintype β] [DecidableEq β]

/-- For a positive slope gap `m < n` and invertible `B`, the formal block difference operator
`blockDiffOp q m n A B.val` is bijective on `Matrix α β K⸨X⸩`. -/
theorem blockDiffOp_bijective [Fintype α] (q : Kˣ) {m n : ℤ} (hmn : m < n)
    (A : Matrix α α K) (B : GL β K) :
    Function.Bijective (blockDiffOp q m n A B.val) := by
  let L : Matrix α β K⸨X⸩ ≃ₗ[K] Matrix α β K⸨X⸩ :=
    Matrix.smulMulRightInvLinearEquiv α (HahnSeries.single n (1 : K))
      (HahnSeries.single_ne_zero one_ne_zero) B
  let A' : Matrix α α K⸨X⸩ := HahnSeries.single (n - m) (1 : K) • A.map HahnSeries.C
  let B' : Matrix β β K⸨X⸩ := B⁻¹.val.map HahnSeries.C
  have hA' : ∀ i j, A' i j ∈ lattice K K 1 := fun i j ↦ by
    have hentry : A' i j = HahnSeries.single (n - m) (A i j) := by
      simp only [A', Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, HahnSeries.C_apply,
        HahnSeries.single_mul_single, add_zero, one_mul]
    rw [hentry]
    exact single_mem_lattice (by omega) (A i j)
  have hB' : ∀ i j, B' i j ∈ lattice K K 0 := fun i j ↦ by
    have hentry : B' i j = HahnSeries.single 0 (B⁻¹.val i j) := by
      simp only [B', Matrix.map_apply, HahnSeries.C_apply]
    rw [hentry]
    exact single_mem_lattice le_rfl (B⁻¹.val i j)
  have hcomp : ⇑L ∘ ⇑(blockDiffOp q m n A B.val) =
      fun X : Matrix α β K⸨X⸩ ↦ X.map (rescale q) - A' * X * B' := by
    funext X
    have hB'_eq : B⁻¹.val.map (algebraMap K K⸨X⸩) = B' := by
      rw [← HahnSeries.C_eq_algebraMap]
    dsimp only [L, Function.comp_apply]
    rw [Matrix.smulMulRightInvLinearEquiv_apply, hB'_eq, single_smul_blockDiffOp]
    simpa only [A', B'] using (HahnSeries.C (Γ := ℤ) (R := K)).mul_map_sub_mul_map_cancel
      B.mul_inv (X.map (rescale q)) (A' * X)
  exact (L.bijective.of_comp_iff' _).mp
    (hcomp ▸ Matrix.rescale_map_sub_mul_mul_bijective A' B' q hA' hB')

omit [DecidableEq β] in
variable {K : Type*} [CommRing K] [Fintype α] in
/-- Transposing the rescaled unknown exchanges the blocks and inverts the dilation.
The operator value changes by negative transpose. -/
theorem blockDiffOp_transpose_rescale (q : Kˣ) (m n : ℤ)
    (A : Matrix α α K) (B : Matrix β β K) (X : Matrix α β K⸨X⸩) :
    blockDiffOp q⁻¹ n m Bᵀ Aᵀ (X.map (rescale q))ᵀ = -(blockDiffOp q m n A B X)ᵀ := by
  have he : (X.map (rescale q)).map (rescale q⁻¹) = X := by
    ext i j : 1
    rw [Matrix.map_apply, Matrix.map_apply, map_inv, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
  simp only [blockDiffOp_apply, he, transpose_sub, transpose_mul, transpose_smul,
    transpose_map, neg_sub]

omit [DecidableEq β] in
/-- For `n < m`, invertibility of the target block suffices for formal bijectivity. -/
theorem blockDiffOp_bijective_of_gt [Fintype α] [DecidableEq α] (q : Kˣ) {m n : ℤ}
    (hmn : n < m)
    (A : Matrix α α K) (B : Matrix β β K) (hA : IsUnit A) :
    Function.Bijective (blockDiffOp q m n A B) := by
  have ht := blockDiffOp_bijective q⁻¹ hmn Bᵀ ((isUnit_transpose A).mpr hA).unit
  have hd : Function.Bijective (fun X : Matrix α β K⸨X⸩ ↦ (X.map (rescale q))ᵀ) :=
    ((Matrix.transposeAddEquiv α β K⸨X⸩).bijective).comp ((rescale q).toEquiv.mapMatrix.bijective)
  have he : Function.Bijective (fun X : Matrix α β K⸨X⸩ ↦ -Xᵀ) :=
    (Equiv.neg _).bijective.comp (Matrix.transposeAddEquiv α β K⸨X⸩).bijective
  rw [← Function.Bijective.of_comp_iff' he]
  convert ht.comp hd using 1
  funext X
  exact (blockDiffOp_transpose_rescale q m n A B X).symm

/-- The formal block difference operator as a `K`-linear equivalence for `m < n` and invertible
`B`. -/
def blockDiffEquiv [Fintype α] (q : Kˣ) {m n : ℤ} (hmn : m < n) (A : Matrix α α K) (B : GL β K) :
    Matrix α β K⸨X⸩ ≃ₗ[K] Matrix α β K⸨X⸩ :=
  LinearEquiv.ofBijective (blockDiffOp q m n A B.val) (blockDiffOp_bijective q hmn A B)

/-- The forward map of `blockDiffEquiv` is `blockDiffOp`. -/
@[simp]
theorem blockDiffEquiv_apply [Fintype α] (q : Kˣ) {m n : ℤ} (hmn : m < n) (A : Matrix α α K)
    (B : GL β K) (X : Matrix α β K⸨X⸩) :
    blockDiffEquiv q hmn A B X = blockDiffOp q m n A B.val X := (rfl)

/-- Applying `blockDiffOp` to the inverse solution recovers the right-hand side. -/
@[simp↓] theorem blockDiffOp_blockDiffEquiv_symm [Fintype α] (q : Kˣ) {m n : ℤ} (hmn : m < n)
    (A : Matrix α α K) (B : GL β K) (Y : Matrix α β K⸨X⸩) :
    blockDiffOp q m n A B.val ((blockDiffEquiv q hmn A B).symm Y) = Y :=
  (blockDiffEquiv q hmn A B).apply_symm_apply Y

@[simp↓] theorem blockDiffEquiv_symm_blockDiffOp [Fintype α] (q : Kˣ) {m n : ℤ} (hmn : m < n)
    (A : Matrix α α K) (B : GL β K) (X : Matrix α β K⸨X⸩) :
    (blockDiffEquiv q hmn A B).symm (blockDiffOp q m n A B.val X) = X :=
  (blockDiffEquiv q hmn A B).symm_apply_apply X

end BlockDiffEquiv

end BlockDiff

section FormalGauge

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

private theorem toBlock_map_rescale_mul_sub_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) (m n : ℤ) {A₁ A₂ D : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (hD : ∀ i j, μ j - μ i < n - m → D i j = 0) :
    (D.map (rescale q) * A₁ - A₂ * D).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      blockDiffOp q m n (diagBlock μ m ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩).val
        (diagBlock μ n ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩).val
        (D.toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n)) := by
  rw [Matrix.toBlock_map_mul_sub_mul (rescale q) (map_zero _) m n hA₁_tri hA₂_tri hD,
    toSquareBlock_eq_smul_of_eq_scaleRowsBySlope n hA₁_diag,
    toSquareBlock_eq_smul_of_eq_scaleRowsBySlope m hA₂_diag,
    blockDiffOp_apply, BlockTriangularGroup.coe_diagBlock, BlockTriangularGroup.coe_diagBlock]

private theorem step_blockUnitriangular_upto (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (N : ℕ) (hG : G.BlockUnitriangular μ)
    (heq : ∀ i j, μ j - μ i ≤ N → (G.map (rescale q) * A₁) i j = (A₂ * G) i j) :
    ∃ G' : Matrix ι ι K⸨X⸩, G'.BlockUnitriangular μ ∧
      ∀ i j, μ j - μ i ≤ (N + 1 : ℕ) → (G'.map (rescale q) * A₁) i j = (A₂ * G') i j := by
  let Cbt : blockTriangularGroup K μ := ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩
  let sol (m : ℤ) :=
    (blockDiffEquiv q (by omega : m < m + (N + 1 : ℤ))
      (diagBlock μ m Cbt).val (diagBlock μ (m + (N + 1 : ℤ)) Cbt)).symm
      ((A₂ * G - G.map (rescale q) * A₁).toBlock
        (fun i ↦ μ i = m) (fun j ↦ μ j = m + (N + 1 : ℤ)))
  let ΔG := ofGradeBlocks μ μ (N + 1) sol
  have hΔG_zero : ∀ a b, μ b - μ a < (N + 1 : ℤ) → ΔG a b = 0 :=
    fun a b h ↦ ofGradeBlocks_apply_of_ne μ μ (N + 1) sol h.ne
  refine ⟨G + ΔG, ?_, fun i j hij ↦ ?_⟩
  · refine blockUnitriangular_of_apply_eq_one_apply_of_not_lt fun i j h ↦ ?_
    rw [Matrix.add_apply, hΔG_zero i j (by omega), add_zero]
    exact (blockUnitriangular_iff_forall_le.mp hG) i j (not_lt.mp h)
  · have hexp : ((G + ΔG).map (rescale q) * A₁) i j - (A₂ * (G + ΔG)) i j =
        ((G.map (rescale q) * A₁) i j - (A₂ * G) i j) +
          ((ΔG.map (rescale q) * A₁ - A₂ * ΔG) i j) := by
      rw [Matrix.map_add _ (map_add _), Matrix.add_mul, Matrix.mul_add]
      simp only [Matrix.add_apply, Matrix.sub_apply]
      ring
    apply sub_eq_zero.mp
    rw [hexp]
    by_cases hle : μ j - μ i ≤ N
    · have hlin := toBlock_map_rescale_mul_sub_mul q hC (μ i) (μ j)
        hA₁_tri hA₁_diag hA₂_tri hA₂_diag (D := ΔG) (fun a b h ↦ hΔG_zero a b (by omega))
      have hz : ΔG.toBlock (fun a ↦ μ a = μ i) (fun b ↦ μ b = μ j) = 0 := by
        refine Matrix.ext fun a b ↦ ?_
        exact hΔG_zero a b (by rw [a.property, b.property]; omega)
      rw [hz, map_zero] at hlin
      have hentry := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, rfl⟩) hlin
      rw [heq i j hle, sub_self, zero_add]
      exact hentry
    · let m := μ i
      let n := m + (N + 1 : ℤ)
      have hj : μ j = n := by dsimp [m, n]; omega
      have hlin := toBlock_map_rescale_mul_sub_mul q hC m n hA₁_tri hA₁_diag hA₂_tri hA₂_diag
        (by simpa [m, n] using hΔG_zero)
      have hΔG_block : ΔG.toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) = sol m :=
        ofGradeBlocks_toBlock μ μ (N + 1) sol m
      rw [hΔG_block, blockDiffOp_blockDiffEquiv_symm] at hlin
      have hentry := congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, hj⟩) hlin
      simp only [Matrix.toBlock_apply, Matrix.sub_apply] at hentry
      rw [Matrix.sub_apply, hentry]
      ring

private theorem exists_blockUnitriangular_upto (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j) (N : ℕ) :
    ∃ G : Matrix ι ι K⸨X⸩, G.BlockUnitriangular μ ∧
      ∀ i j, μ j - μ i ≤ N → (G.map (rescale q) * A₁) i j = (A₂ * G) i j := by
  induction N with
  | zero =>
    refine ⟨1, blockUnitriangular_one, fun i j hij ↦ ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one]
    have hle : μ j ≤ μ i := by omega
    rcases hle.lt_or_eq with hlt | heq
    · rw [hA₁_tri hlt, hA₂_tri hlt]
    · rw [hA₁_diag i j heq.symm, hA₂_diag i j heq.symm]
  | succ N ih =>
    obtain ⟨G, hG, heq⟩ := ih
    exact step_blockUnitriangular_upto q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag N hG heq

private theorem eq_of_blockUnitriangular_upto (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G₁ G₂ : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (hG₁ : G₁.BlockUnitriangular μ) (heq₁ : G₁.map (rescale q) * A₁ = A₂ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A₁ = A₂ * G₂) (N : ℕ) :
    ∀ i j, μ j - μ i ≤ N → G₁ i j = G₂ i j := by
  refine sub_le_induction μ (fun i j ↦ G₁ i j = G₂ i j) ?_ ?_ N
  · intro i j hij
    rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
      (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
  · intro N ih i j hij
    let m := μ i
    let n := m + (N + 1 : ℤ)
    have hj : μ j = n := by dsimp [m, n]; omega
    have hD : ∀ a b, μ b - μ a < n - m → (G₁ - G₂) a b = 0 := fun a b h ↦ by
      rw [Matrix.sub_apply, ih a b (by omega), sub_self]
    have hlin := toBlock_map_rescale_mul_sub_mul q hC m n hA₁_tri hA₁_diag hA₂_tri hA₂_diag hD
    have hzero : (G₁ - G₂).map (rescale q) * A₁ - A₂ * (G₁ - G₂) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.mul_sub, heq₁, heq₂, sub_self]
    rw [hzero] at hlin
    have hzero' : blockDiffOp q m n
        (diagBlock μ m ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩).val
        (diagBlock μ n ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩).val
        ((G₁ - G₂).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n)) = 0 := by
      rw [← hlin]
      ext i j
      simp
    have hbij := blockDiffOp_bijective q (by omega : m < n)
      (diagBlock μ m ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩).val
      (diagBlock μ n ⟨C, mem_blockTriangularGroup_iff.mpr hC⟩)
    have hblock : (G₁ - G₂).toBlock (fun a ↦ μ a = m) (fun b ↦ μ b = n) = 0 :=
      hbij.1 (hzero'.trans (map_zero _).symm)
    exact sub_eq_zero.mp (congrFun (congrFun hblock ⟨i, rfl⟩) ⟨j, hj⟩)

/-- **Existence and uniqueness of formal upper block unipotent gauges.** For any unit dilation
`q : Kˣ`, any two block upper triangular systems `A₁, A₂` over `K⸨X⸩` sharing the diagonal
blocks of `scaleRowsBySlope μ C.val` (with `C ∈ GL ι K` block upper triangular) are linked by a
unique block upper unitriangular matrix `G` satisfying `G.map (rescale q) * A₁ = A₂ * G`. -/
theorem existsUnique_blockUnitriangular_map_rescale_mul_eq (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j) :
    ∃! G : Matrix ι ι K⸨X⸩, G.BlockUnitriangular μ ∧ G.map (rescale q) * A₁ = A₂ * G := by
  obtain ⟨N, hN⟩ := exists_forall_sub_le μ
  obtain ⟨G, hG, heq⟩ :=
    exists_blockUnitriangular_upto q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag N
  have hGeq : G.map (rescale q) * A₁ = A₂ * G := Matrix.ext fun i j ↦ heq i j (hN i j)
  refine ⟨G, ⟨hG, hGeq⟩, fun G' ⟨hG', hG'eq⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  exact eq_of_blockUnitriangular_upto q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag
    hG' hG'eq hG hGeq N i j (hN i j)

private theorem existsUnique_formalGauge_aux (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    ∃! F : Matrix ι ι K⸨X⸩, F.BlockUnitriangular μ ∧
      F.map (rescale q) * scaleRowsBySlope μ (C.val.blockDiagonalPart μ) = A * F :=
  existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (blockTriangular_scaleRowsBySlope μ
      (Matrix.blockTriangular_blockDiagonalPart C.val)) (fun i j h ↦ by simp [h]) hA_tri hA_diag

/-- The canonical formal upper block unipotent gauge from the block-diagonal model to `A`. -/
def formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) : Matrix ι ι K⸨X⸩ :=
  (existsUnique_formalGauge_aux q hC hA_tri hA_diag).exists.choose

/-- `formalGauge` is block upper unitriangular for `μ`. -/
theorem blockUnitriangular_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).BlockUnitriangular μ :=
  (existsUnique_formalGauge_aux q hC hA_tri hA_diag).exists.choose_spec.1

/-- `formalGauge` is invertible over `K⸨X⸩`. -/
theorem isUnit_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    IsUnit (formalGauge q hC hA_tri hA_diag) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (blockUnitriangular_formalGauge q hC hA_tri hA_diag).isUnit_det

/-- `formalGauge` satisfies the gauge equation from the block-diagonal model to `A`. -/
theorem formalGauge_map_rescale_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).map (rescale q) *
        scaleRowsBySlope μ (C.val.blockDiagonalPart μ) =
      A * formalGauge q hC hA_tri hA_diag :=
  (existsUnique_formalGauge_aux q hC hA_tri hA_diag).exists.choose_spec.2

/-- Any block upper unitriangular formal gauge from the block-diagonal model to `A` equals
`formalGauge`. -/
theorem eq_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    {F : Matrix ι ι K⸨X⸩} (hF : F.BlockUnitriangular μ)
    (heq : F.map (rescale q) * scaleRowsBySlope μ (C.val.blockDiagonalPart μ) = A * F) :
    F = formalGauge q hC hA_tri hA_diag :=
  (existsUnique_formalGauge_aux q hC hA_tri hA_diag).unique
    ⟨hF, heq⟩
    ⟨blockUnitriangular_formalGauge q hC hA_tri hA_diag,
      formalGauge_map_rescale_mul q hC hA_tri hA_diag⟩

/-- The formal gauge of the graded model itself is the identity matrix. -/
@[simp]
theorem formalGauge_scaleRowsBySlope (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) :
    formalGauge q hC (blockTriangular_scaleRowsBySlope μ
      (Matrix.blockTriangular_blockDiagonalPart C.val)) (fun i j h ↦ by simp [h]) = 1 :=
  (eq_formalGauge q hC (blockTriangular_scaleRowsBySlope μ
      (Matrix.blockTriangular_blockDiagonalPart C.val)) (fun i j h ↦ by simp [h])
    blockUnitriangular_one (by simp [Matrix.map_one _ (map_zero _) (map_one _)])).symm

/-- The inverse of `formalGauge` gauges `A` back to the block-diagonal model. -/
theorem formalGauge_inv_map_rescale_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag)⁻¹.map (rescale q) * A =
      scaleRowsBySlope μ (C.val.blockDiagonalPart μ) * (formalGauge q hC hA_tri hA_diag)⁻¹ := by
  exact Matrix.map_nonsing_inv_mul_eq_of_map_mul_eq (rescale q)
    (formalGauge_map_rescale_mul q hC hA_tri hA_diag)

/-- For two systems sharing the same graded diagonal blocks, `F₂ * F₁⁻¹` gauges `A₁` to `A₂`. -/
theorem formalGauge_mul_inv_map_rescale_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA₂_tri hA₂_diag * (formalGauge q hC hA₁_tri hA₁_diag)⁻¹).map (rescale q) *
        A₁ =
      A₂ * (formalGauge q hC hA₂_tri hA₂_diag * (formalGauge q hC hA₁_tri hA₁_diag)⁻¹) := by
  exact Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (rescale q)
    (formalGauge_inv_map_rescale_mul q hC hA₁_tri hA₁_diag)
    (formalGauge_map_rescale_mul q hC hA₂_tri hA₂_diag)

/-- Any block upper unitriangular formal gauge from `A₁` to `A₂` equals `F₂ * F₁⁻¹`. -/
theorem eq_formalGauge_mul_inv (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    G = formalGauge q hC hA₂_tri hA₂_diag * (formalGauge q hC hA₁_tri hA₁_diag)⁻¹ :=
  (existsUnique_blockUnitriangular_map_rescale_mul_eq q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag).unique
    ⟨hG, heq⟩
    ⟨(blockUnitriangular_formalGauge q hC hA₂_tri hA₂_diag).mul
      (blockUnitriangular_formalGauge q hC hA₁_tri hA₁_diag).inv,
      formalGauge_mul_inv_map_rescale_mul q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag⟩

/-- If a block upper unitriangular matrix `G` gauges `A₁` to `A₂`, then the formal gauge of `A₂`
factors as `G * F₁`. -/
theorem formalGauge_eq_mul_of_gauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G : Matrix ι ι K⸨X⸩}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    formalGauge q hC hA₂_tri hA₂_diag = G * formalGauge q hC hA₁_tri hA₁_diag := by
  refine (eq_formalGauge q hC hA₂_tri hA₂_diag
    (hG.mul (blockUnitriangular_formalGauge q hC hA₁_tri hA₁_diag)) ?_).symm
  exact Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq (rescale q)
    (formalGauge_map_rescale_mul q hC hA₁_tri hA₁_diag) heq

/-- Conjugating a system by a constant Levi element `D ∈ leviSubgroup μ K` conjugates its
`formalGauge` by `D`. -/
theorem formalGauge_conj_of_mem_leviSubgroup (q : Kˣ) {μ : ι → ℤ} {C D : GL ι K}
    (hC : C.val.BlockTriangular μ) (hD : D ∈ leviSubgroup μ K) {A : Matrix ι ι K⸨X⸩}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    formalGauge q (C := D * C * D⁻¹)
        (mem_blockTriangularGroup_iff.mp (mul_mem (mul_mem
          (leviSubgroup_le_blockTriangularGroup hD) (mem_blockTriangularGroup_iff.mpr hC))
          (inv_mem (leviSubgroup_le_blockTriangularGroup hD))))
        (RingHom.blockTriangular_map_conj (algebraMap K K⸨X⸩)
          (leviSubgroup_le_blockTriangularGroup hD) hA_tri)
        (conj_apply_eq_scaleRowsBySlope_of_mem_leviSubgroup hD hA_diag) =
      D.val.map (algebraMap K K⸨X⸩) * formalGauge q hC hA_tri hA_diag *
        D⁻¹.val.map (algebraMap K K⸨X⸩) := by
  set D' := D.val.map (algebraMap K K⸨X⸩) with hD'
  set Di' := D⁻¹.val.map (algebraMap K K⸨X⸩) with hDi'
  let F := formalGauge q hC hA_tri hA_diag
  have hDFD_uni : (D' * F * Di').BlockUnitriangular μ :=
    RingHom.blockUnitriangular_map_conj (algebraMap K K⸨X⸩)
      (leviSubgroup_le_blockTriangularGroup hD)
      (blockUnitriangular_formalGauge q hC hA_tri hA_diag)
  have heq : (D' * F * Di').map (rescale q) *
      scaleRowsBySlope μ ((D * C * D⁻¹).val.blockDiagonalPart μ) =
      (D' * A * Di') * (D' * F * Di') := by
    have hmap : (D' * F * Di').map (rescale q) = D' * F.map (rescale q) * Di' := by
      dsimp only [D', Di']
      rw [algebraMap_eq_C, HahnSeries.C_eq_algebraMap]
      -- The matrix transport lemma needs the coefficientwise algebra for the linear rescaling map.
      let _ : Algebra K K⸨X⸩ := HahnSeries.instAlgebra
      exact Matrix.map_map_algebraMap_mul_mul_map_algebraMap (rescale q) D.val F D⁻¹.val
    have hmodel := conj_scaleRowsBySlope_of_mem_leviSubgroup (C.val.blockDiagonalPart μ) hD
    rw [← hD', ← hDi'] at hmodel
    rw [Units.val_mul, Units.val_mul,
      Matrix.blockDiagonalPart_mul_mul_of_blockDiagonal C.val ((mem_leviSubgroup μ).mp hD)
        ((mem_leviSubgroup μ).mp (inv_mem hD)),
      ← hmodel, hmap]
    have hDiD : Di' * D' = 1 :=
      Matrix.map_mul_map_eq_one _ (algebraMap K K⸨X⸩) D.inv_mul
    have hF : F.map (rescale q) * scaleRowsBySlope μ (C.val.blockDiagonalPart μ) = A * F :=
      formalGauge_map_rescale_mul q hC hA_tri hA_diag
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc Di' D', hDiD, Matrix.one_mul,
      ← Matrix.mul_assoc (F.map (rescale q)) (scaleRowsBySlope μ (C.val.blockDiagonalPart μ)),
      ← Matrix.mul_assoc A F, hF]
  exact (eq_formalGauge q _ _ _ hDFD_uni heq).symm

end FormalGauge

end TauCeti.LaurentSeries

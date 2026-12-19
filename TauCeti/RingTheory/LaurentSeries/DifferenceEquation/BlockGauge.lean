/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Formal
public import TauCeti.RingTheory.LaurentSeries.Matrix
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import TauCeti.LinearAlgebra.Matrix.RaisesDegree

/-!
# Formal upper block unipotent gauges for integral-slope q-difference systems

Let `K` be a field, `q : Kˣ`, and `μ : ι → ℤ` an integral slope labelling on a finite index
type `ι`. For a constant matrix `C`, the formal graded model `scaleRowsBySlope μ C` has entries
`X ^ (-μ i) * C i j` over the formal Laurent series field `K⸨X⸩`.

This file constructs the formal single-block `q`-difference operator
`X ↦ X(qX) (X^(-n) B) - (X^(-m) A) X(X)` (`blockDiffOp`), records its coefficientwise forward
recurrence (`coeff_blockDiffOp_apply`), and proves that for `m < n` and invertible `B` it is a
bijection on `Matrix α β K⸨X⸩` (`blockDiffOp_bijective`, `blockDiffEquiv`) by reduction to
`Matrix.rescale_map_sub_mul_mul_bijective`.

By induction on the slope gap `μ j - μ i`, any two block upper triangular systems `A₁, A₂` over
`K⸨X⸩` sharing the diagonal blocks of `scaleRowsBySlope μ C.val` (for `C ∈ GL ι K` block upper
triangular) are connected by a unique block upper unitriangular formal gauge `G` satisfying
`G.map (rescale q) * A₁ = A₂ * G` (`existsUnique_blockUnitriangular_map_rescale_mul_eq`). In
particular, every such system `A` admits a unique formal upper block unipotent trivialization
`formalGauge` from `scaleRowsBySlope μ C.val` to `A`, compatible with inversion, composition,
and Levi conjugation.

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

variable {R ι : Type*}

/-- The formal matrix `X ^ (-μ i) * C i j` over `R⸨X⸩` obtained by scaling the `i`-th row of
the constant matrix `C` by `X ^ (-μ i)`. -/
def scaleRowsBySlope [Zero R] (μ : ι → ℤ) (C : Matrix ι ι R) : Matrix ι ι R⸨X⸩ :=
  Matrix.of fun i j ↦ HahnSeries.single (-μ i) (C i j)

/-- Entrywise formula for scaling rows by powers of `X`. -/
@[simp]
theorem scaleRowsBySlope_apply [Zero R] (μ : ι → ℤ) (C : Matrix ι ι R) (i j : ι) :
    scaleRowsBySlope μ C i j = HahnSeries.single (-μ i) (C i j) := (rfl)

/-- If `C` is block upper triangular for `μ`, then so is `scaleRowsBySlope μ C`. -/
theorem blockTriangular_scaleRowsBySlope [Zero R] (μ : ι → ℤ) {C : Matrix ι ι R}
    (hC : C.BlockTriangular μ) : (scaleRowsBySlope μ C).BlockTriangular μ := fun i j hij ↦ by
  simp [hC hij]

/-- On the diagonal block of slope `m`, `scaleRowsBySlope μ C` is `X ^ (-m)` times the constant
diagonal block of `C`. -/
theorem toSquareBlock_scaleRowsBySlope [CommSemiring R] (μ : ι → ℤ) (C : Matrix ι ι R) (m : ℤ) :
    (scaleRowsBySlope μ C).toSquareBlock μ m =
      HahnSeries.single (-m) (1 : R) • (C.toSquareBlock μ m).map HahnSeries.C := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.toSquareBlock_def, Matrix.toBlock_apply, scaleRowsBySlope_apply, i.property,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, HahnSeries.C_apply,
    HahnSeries.single_mul_single, add_zero, one_mul]

/-- Scaling rows by powers of `X` preserves invertibility of a constant invertible matrix. -/
theorem isUnit_scaleRowsBySlope [CommRing R] [Fintype ι] [DecidableEq ι] (μ : ι → ℤ)
    (C : GL ι R) : IsUnit (scaleRowsBySlope μ C.val) := by
  let z : ι → R⸨X⸩ˣ := fun i ↦
    { val := HahnSeries.single (-μ i) (1 : R)
      inv := HahnSeries.single (μ i) (1 : R)
      val_inv := by simp [HahnSeries.single_mul_single]
      inv_val := by simp [HahnSeries.single_mul_single] }
  have heq : scaleRowsBySlope μ C.val =
      (Matrix.GeneralLinearGroup.diagonal z).val * C.val.map HahnSeries.C := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [z, scaleRowsBySlope_apply, Matrix.GeneralLinearGroup.coe_diagonal_apply,
      Matrix.diagonal_mul, Matrix.map_apply, HahnSeries.C_apply, HahnSeries.single_mul_single,
      add_zero, one_mul]
  have hCmap : IsUnit (C.val.map (HahnSeries.C (Γ := ℤ) (R := R))) := by
    rw [← Matrix.GeneralLinearGroup.val_map_apply (f := HahnSeries.C (Γ := ℤ) (R := R))]
    exact (Matrix.GeneralLinearGroup.map (HahnSeries.C (Γ := ℤ) (R := R)) C).isUnit
  rw [heq]
  exact (Matrix.GeneralLinearGroup.diagonal z).isUnit.mul hCmap

/-- Conjugating `scaleRowsBySlope μ C` by a constant Levi element `D ∈ leviSubgroup μ R`
conjugates `C` by `D`. -/
theorem conj_scaleRowsBySlope_of_mem_leviSubgroup [CommRing R] [Fintype ι] [DecidableEq ι]
    {μ : ι → ℤ} (C : Matrix ι ι R) {D : GL ι R} (hD : D ∈ leviSubgroup μ R) :
    D.val.map (HahnSeries.C (Γ := ℤ) (R := R)) * scaleRowsBySlope μ C *
        D⁻¹.val.map (HahnSeries.C (Γ := ℤ) (R := R)) =
      scaleRowsBySlope μ (D.val * C * D⁻¹.val) := by
  have hD_off : ∀ i k, μ i ≠ μ k → D.val i k = 0 := (mem_leviSubgroup μ).mp hD
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, scaleRowsBySlope_apply]
  have hsum : (∑ l, (D.val.map (HahnSeries.C (Γ := ℤ) (R := R)) * scaleRowsBySlope μ C) i l *
        D⁻¹.val.map (HahnSeries.C (Γ := ℤ) (R := R)) l j) =
      ∑ l, ∑ k, HahnSeries.single (-μ i) (D.val i k * C k l * D⁻¹.val l j) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : μ i = μ k
    · simp only [Matrix.map_apply, scaleRowsBySlope_apply, HahnSeries.C_apply,
        HahnSeries.single_mul_single, zero_add, add_zero, hik]
    · simp only [Matrix.map_apply, hD_off i k hik, map_zero, zero_mul]
  rw [hsum, Matrix.mul_apply]
  have hs (r : R) : HahnSeries.single (-μ i) r = HahnSeries.single.addMonoidHom (-μ i) r := rfl
  simp only [Matrix.mul_apply, Finset.sum_mul, hs, map_sum]

end Model

section BlockDiffOp

variable {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]

/-- The formal linear block difference operator
`X ↦ X(qX) (X^(-n) B) - (X^(-m) A) X(X)` on `α × β` matrices over `R⸨X⸩`. -/
def blockDiffOp (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R) :
    Matrix α β R⸨X⸩ →ₗ[R] Matrix α β R⸨X⸩ :=
  (mulRightLinearMap α R
      (HahnSeries.single (-n) (1 : R) • B.map HahnSeries.C)).comp
      (rescale q).toLinearMap.mapMatrix -
    mulLeftLinearMap β R (HahnSeries.single (-m) (1 : R) • A.map HahnSeries.C)

/-- Evaluation of the formal block difference operator. -/
@[simp]
theorem blockDiffOp_apply (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R)
    (X : Matrix α β R⸨X⸩) :
    blockDiffOp q m n A B X =
      X.map (rescale q) * (HahnSeries.single (-n) (1 : R) • B.map HahnSeries.C) -
        (HahnSeries.single (-m) (1 : R) • A.map HahnSeries.C) * X := (rfl)

/-- Multiplying the formal block difference operator by `X ^ n` removes the shift on the
rescaled term and leaves the slope gap `n - m` on the second term. -/
theorem single_smul_blockDiffOp (q : Rˣ) (m n : ℤ) (A : Matrix α α R) (B : Matrix β β R)
    (X : Matrix α β R⸨X⸩) :
    HahnSeries.single n (1 : R) • blockDiffOp q m n A B X =
      X.map (rescale q) * B.map HahnSeries.C -
        (HahnSeries.single (n - m) (1 : R) • A.map HahnSeries.C) * X := by
  have hcancel : (HahnSeries.single n (1 : R) : R⸨X⸩) * HahnSeries.single (-n) (1 : R) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  rw [blockDiffOp_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul, smul_smul,
    hcancel, one_smul, HahnSeries.single_mul_single, mul_one, ← sub_eq_add_neg, Matrix.smul_mul]

/-- In Laurent degree `k`, the formal block difference operator acts by
`X_{k + n} ↦ q ^ (k + n) X_{k + n} B - A X_{k + m}`, giving a forward recurrence when `m < n`. -/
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
  rw [blockDiffOp_apply, Matrix.sub_apply, h1, h2, HahnSeries.coeff_sub,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul,
    sub_neg_eq_add, sub_neg_eq_add]
  simp only [Matrix.mul_apply, Matrix.map_apply, HahnSeries.coeff_sum, HahnSeries.C_apply,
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
    ((LinearEquiv.smulOfNeZero K⸨X⸩ (Matrix α β K⸨X⸩) (HahnSeries.single n (1 : K))
      (HahnSeries.single_ne_zero one_ne_zero)).restrictScalars K).trans
      ((B⁻¹.map (algebraMap K K⸨X⸩)).mulRightMatrixLinearEquiv α K)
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
    have hcancel : (X.map (rescale q) * B.val.map HahnSeries.C) * B' = X.map (rescale q) := by
      rw [Matrix.mul_assoc, ← Matrix.map_mul, B.mul_inv,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    have hLapp : L (blockDiffOp q m n A B.val X) =
        (HahnSeries.single n (1 : K) • blockDiffOp q m n A B.val X) * B' := by
      have hB'_eq : B⁻¹.val.map (algebraMap K K⸨X⸩) = B' :=
        Matrix.ext fun i j ↦ _root_.LaurentSeries.algebraMap_apply K (B⁻¹.val i j)
      simp only [L, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
        LinearEquiv.smulOfNeZero_apply, Matrix.GeneralLinearGroup.mulRightMatrixLinearEquiv_apply,
        Matrix.GeneralLinearGroup.val_map_apply, hB'_eq]
    rw [Function.comp_apply, hLapp, single_smul_blockDiffOp, Matrix.sub_mul, hcancel]
  exact (L.bijective.of_comp_iff' _).mp
    (hcomp ▸ Matrix.rescale_map_sub_mul_mul_bijective A' B' q hA' hB')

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

end BlockDiffEquiv

section FormalGauge

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem toSquareBlock_eq_smul_of_apply_eq {μ : ι → ℤ} {C : Matrix ι ι K}
    {A : Matrix ι ι K⸨X⸩} (m : ℤ)
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    A.toSquareBlock μ m =
      HahnSeries.single (-m) (1 : K) • (C.toSquareBlock μ m).map HahnSeries.C := by
  rw [← toSquareBlock_scaleRowsBySlope μ C m]
  exact Matrix.ext fun i j ↦ hA i.val j.val (i.property.trans j.property.symm)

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
  have hsub : (D.map (rescale q) * A₁ - A₂ * D).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) =
      (D.map (rescale q) * A₁).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) -
        (A₂ * D).toBlock (fun i ↦ μ i = m) (fun j ↦ μ j = n) :=
    Matrix.ext fun _ _ ↦ by simp
  have hDmap : ∀ i j, μ j - μ i < n - m → D.map (rescale q) i j = 0 := fun i j h ↦ by
    rw [Matrix.map_apply, hD i j h, map_zero]
  rw [hsub, hA₁_tri.toBlock_mul_of_left_support m n hDmap,
    hA₂_tri.toBlock_mul_of_right_support m n hD,
    toSquareBlock_eq_smul_of_apply_eq n hA₁_diag,
    toSquareBlock_eq_smul_of_apply_eq m hA₂_diag,
    blockDiffOp_apply, BlockTriangularGroup.coe_diagBlock, BlockTriangularGroup.coe_diagBlock]
  -- Restricting the mapped matrix to a block maps the same entries as restricting first.
  congr 2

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
    · have hA₁R : RaisesDegree (fun a ↦ -μ a) 0 A₁ :=
        raisesDegree_neg_of_apply_eq_zero fun a b h ↦ hA₁_tri (by omega)
      have hA₂R : RaisesDegree (fun a ↦ -μ a) 0 A₂ :=
        raisesDegree_neg_of_apply_eq_zero fun a b h ↦ hA₂_tri (by omega)
      have hΔR : RaisesDegree (fun a ↦ -μ a) (N + 1) ΔG :=
        raisesDegree_neg_of_apply_eq_zero hΔG_zero
      have hΔMap : RaisesDegree (fun a ↦ -μ a) (N + 1) (ΔG.map (rescale q)) :=
        raisesDegree_neg_of_apply_eq_zero fun a b h ↦ by
          rw [Matrix.map_apply, hΔG_zero a b h, map_zero]
      rw [heq i j hle, sub_self, Matrix.sub_apply,
        (hΔMap.mul hA₁R).apply_eq_zero (r := i) (s := j) (by omega),
        (hA₂R.mul hΔR).apply_eq_zero (r := i) (s := j) (by omega), sub_self, add_zero]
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
  induction N with
  | zero =>
    intro i j hij
    rw [(blockUnitriangular_iff_forall_le.mp hG₁) i j (by omega),
      (blockUnitriangular_iff_forall_le.mp hG₂) i j (by omega)]
  | succ N ih =>
    intro i j hij
    by_cases hle : μ j - μ i ≤ N
    · exact ih i j hle
    · let m := μ i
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
  let gap (p : ι × ι) := (μ p.2 - μ p.1).toNat
  let N := Finset.univ.sup gap
  have hN (i j : ι) : μ j - μ i ≤ N :=
    (Int.self_le_toNat _).trans (Int.ofNat_le.mpr
      (Finset.le_sup (f := gap) (Finset.mem_univ (i, j))))
  obtain ⟨G, hG, heq⟩ :=
    exists_blockUnitriangular_upto q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag N
  have hGeq : G.map (rescale q) * A₁ = A₂ * G := Matrix.ext fun i j ↦ heq i j (hN i j)
  refine ⟨G, ⟨hG, hGeq⟩, fun G' ⟨hG', hG'eq⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  exact eq_of_blockUnitriangular_upto q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag
    hG' hG'eq hG hGeq N i j (hN i j)

/-- The canonical formal upper block unipotent gauge from `scaleRowsBySlope μ C.val` to `A`. -/
def formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) : Matrix ι ι K⸨X⸩ :=
  (existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) hA_tri hA_diag).exists.choose

/-- `formalGauge` is block upper unitriangular for `μ`. -/
theorem blockUnitriangular_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).BlockUnitriangular μ :=
  (existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) hA_tri hA_diag).exists.choose_spec.1

/-- `formalGauge` is invertible over `K⸨X⸩`. -/
theorem isUnit_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    IsUnit (formalGauge q hC hA_tri hA_diag) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (blockUnitriangular_formalGauge q hC hA_tri hA_diag).isUnit_det

/-- `formalGauge` satisfies the gauge equation from `scaleRowsBySlope μ C.val` to `A`. -/
theorem formalGauge_map_rescale_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).map (rescale q) * scaleRowsBySlope μ C.val =
      A * formalGauge q hC hA_tri hA_diag :=
  (existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) hA_tri hA_diag).exists.choose_spec.2

/-- Any block upper unitriangular formal gauge from `scaleRowsBySlope μ C.val` to `A` equals
`formalGauge`. -/
theorem eq_formalGauge (q : Kˣ) {μ : ι → ℤ} {C : GL ι K} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    {F : Matrix ι ι K⸨X⸩} (hF : F.BlockUnitriangular μ)
    (heq : F.map (rescale q) * scaleRowsBySlope μ C.val = A * F) :
    F = formalGauge q hC hA_tri hA_diag :=
  (existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) hA_tri hA_diag).unique
    ⟨hF, heq⟩
    ⟨blockUnitriangular_formalGauge q hC hA_tri hA_diag,
      formalGauge_map_rescale_mul q hC hA_tri hA_diag⟩

/-- The formal gauge of the graded model itself is the identity matrix. -/
@[simp]
theorem formalGauge_scaleRowsBySlope (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) :
    formalGauge q hC (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) = 1 :=
  (eq_formalGauge q hC (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl)
    blockUnitriangular_one (by simp [Matrix.map_one _ (map_zero _) (map_one _)])).symm

/-- The inverse of `formalGauge` gauges `A` back to `scaleRowsBySlope μ C.val`. -/
theorem formalGauge_inv_map_rescale_mul (q : Kˣ) {μ : ι → ℤ} {C : GL ι K}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K⸨X⸩} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag)⁻¹.map (rescale q) * A =
      scaleRowsBySlope μ C.val * (formalGauge q hC hA_tri hA_diag)⁻¹ := by
  let F := formalGauge q hC hA_tri hA_diag
  have hdet : IsUnit F.det := (blockUnitriangular_formalGauge q hC hA_tri hA_diag).isUnit_det
  have hcancel : F⁻¹.map (rescale q) * F.map (rescale q) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul F hdet, Matrix.map_one _ (map_zero _) (map_one _)]
  calc
    F⁻¹.map (rescale q) * A
        = F⁻¹.map (rescale q) * (A * F) * F⁻¹ := by
            simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv F hdet]
    _ = F⁻¹.map (rescale q) * (F.map (rescale q) * scaleRowsBySlope μ C.val) * F⁻¹ := by
            rw [← formalGauge_map_rescale_mul q hC hA_tri hA_diag]
    _ = scaleRowsBySlope μ C.val * F⁻¹ := by
            rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul]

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
  rw [Matrix.map_mul, Matrix.mul_assoc, formalGauge_inv_map_rescale_mul q hC hA₁_tri hA₁_diag,
    ← Matrix.mul_assoc, formalGauge_map_rescale_mul q hC hA₂_tri hA₂_diag, Matrix.mul_assoc]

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
  rw [Matrix.map_mul, Matrix.mul_assoc, formalGauge_map_rescale_mul q hC hA₁_tri hA₁_diag,
    ← Matrix.mul_assoc, heq, Matrix.mul_assoc]

private theorem blockUnitriangular_conj_levi {μ : ι → ℤ} {D : GL ι K}
    (hD : D ∈ leviSubgroup μ K) {F : Matrix ι ι K⸨X⸩} (hF : F.BlockUnitriangular μ) :
    (D.val.map (algebraMap K K⸨X⸩) * F * D⁻¹.val.map (algebraMap K K⸨X⸩)).BlockUnitriangular μ := by
  have hd : D.map (algebraMap K K⸨X⸩) ∈ blockTriangularGroup K⸨X⸩ μ :=
    mem_blockTriangularGroup_iff.mpr ((blockTriangular_of_mem_leviSubgroup hD).map _)
  simpa only [← map_inv, Matrix.GeneralLinearGroup.val_map_apply, RingHom.mapMatrix_apply]
    using blockUnitriangular_conj hd hF

/-- Conjugation by a constant Levi element preserves block triangularity over Laurent series. -/
theorem blockTriangular_conj_of_mem_leviSubgroup {μ : ι → ℤ} {D : GL ι K}
    (hD : D ∈ leviSubgroup μ K) {A : Matrix ι ι K⸨X⸩} (hA : A.BlockTriangular μ) :
    (D.val.map (algebraMap K K⸨X⸩) * A * D⁻¹.val.map (algebraMap K K⸨X⸩)).BlockTriangular μ :=
  (((blockTriangular_of_mem_leviSubgroup hD).map _).mul hA).mul
    ((blockTriangular_of_mem_leviSubgroup ((leviSubgroup μ K).inv_mem hD)).map _)

/-- Conjugation by a Levi element transports the prescribed graded diagonal blocks. -/
theorem conj_apply_of_mem_leviSubgroup {μ : ι → ℤ} {C : Matrix ι ι K} {D : GL ι K}
    (hD : D ∈ leviSubgroup μ K) {A : Matrix ι ι K⸨X⸩}
    (hA : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j)
    (i j : ι) (h : μ i = μ j) :
    (D.val.map (algebraMap K K⸨X⸩) * A * D⁻¹.val.map (algebraMap K K⸨X⸩)) i j =
      scaleRowsBySlope μ (D.val * C * D⁻¹.val) i j := by
  rw [map_algebraMap_eq_map_C, map_algebraMap_eq_map_C,
    ← conj_scaleRowsBySlope_of_mem_leviSubgroup C hD]
  have hoff {E : GL ι K} (hE : E ∈ leviSubgroup μ K) (a b : ι) (hab : μ a ≠ μ b) :
      E.val.map (HahnSeries.C (Γ := ℤ)) a b = 0 := by
    rw [Matrix.map_apply, (mem_leviSubgroup μ).mp hE a b hab, map_zero]
  have step (M : Matrix ι ι K⸨X⸩) := Matrix.toSquareBlock_mul_mul_of_blockDiagonal
    (μ i) _ M _ (hoff hD) (hoff ((leviSubgroup μ K).inv_mem hD))
  have he := step A
  rw [toSquareBlock_eq_smul_of_apply_eq _ hA, ← toSquareBlock_scaleRowsBySlope,
    ← step (scaleRowsBySlope μ C)] at he
  exact congrFun (congrFun he ⟨i, rfl⟩) ⟨j, h.symm⟩

/-- Conjugating a system by a constant Levi element `D ∈ leviSubgroup μ K` conjugates its
`formalGauge` by `D`. -/
theorem formalGauge_conj_of_mem_leviSubgroup (q : Kˣ) {μ : ι → ℤ} {C D : GL ι K}
    (hC : C.val.BlockTriangular μ) (hD : D ∈ leviSubgroup μ K) {A : Matrix ι ι K⸨X⸩}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    let hC' : (D * C * D⁻¹).val.BlockTriangular μ :=
      ((blockTriangular_of_mem_leviSubgroup hD).mul hC).mul
        (blockTriangular_of_mem_leviSubgroup ((leviSubgroup μ K).inv_mem hD))
    let hA'_tri := blockTriangular_conj_of_mem_leviSubgroup hD hA_tri
    let hA'_diag := conj_apply_of_mem_leviSubgroup hD hA_diag
    formalGauge q hC' hA'_tri hA'_diag =
      D.val.map (algebraMap K K⸨X⸩) * formalGauge q hC hA_tri hA_diag *
        D⁻¹.val.map (algebraMap K K⸨X⸩) := by
  intro hC' hA'_tri hA'_diag
  let D' : Matrix ι ι K⸨X⸩ := D.val.map (algebraMap K K⸨X⸩)
  let Di' : Matrix ι ι K⸨X⸩ := D⁻¹.val.map (algebraMap K K⸨X⸩)
  let F := formalGauge q hC hA_tri hA_diag
  have hDFD_uni : (D' * F * Di').BlockUnitriangular μ :=
    blockUnitriangular_conj_levi hD (blockUnitriangular_formalGauge q hC hA_tri hA_diag)
  have hDiD : Di' * D' = 1 := by
    dsimp only [D', Di']
    rw [← Matrix.map_mul, D.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hD_C : D' = D.val.map HahnSeries.C := map_algebraMap_eq_map_C _
  have hDi_C : Di' = D⁻¹.val.map HahnSeries.C := map_algebraMap_eq_map_C _
  have heq : (D' * F * Di').map (rescale q) * scaleRowsBySlope μ (D * C * D⁻¹).val =
      (D' * A * Di') * (D' * F * Di') := by
    rw [Units.val_mul, Units.val_mul, ← conj_scaleRowsBySlope_of_mem_leviSubgroup C.val hD,
      ← hD_C, ← hDi_C, Matrix.map_mul, Matrix.map_mul, map_rescale_map_algebraMap,
      map_rescale_map_algebraMap]
    calc
      D' * F.map (rescale q) * Di' * (D' * scaleRowsBySlope μ C.val * Di')
          = D' * (F.map (rescale q) * (Di' * D') * scaleRowsBySlope μ C.val) * Di' := by
              simp [Matrix.mul_assoc]
      _ = D' * (A * F) * Di' := by
              rw [hDiD, Matrix.mul_one, formalGauge_map_rescale_mul q hC hA_tri hA_diag]
      _ = (D' * A * Di') * (D' * F * Di') := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Di' D' (F * Di'), hDiD, Matrix.one_mul]
  exact (eq_formalGauge q hC' hA'_tri hA'_diag hDFD_uni heq).symm

end FormalGauge

end TauCeti.LaurentSeries

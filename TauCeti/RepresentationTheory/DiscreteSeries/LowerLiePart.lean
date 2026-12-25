/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The lower Lie part for `U(ε)`

Let `n` be a finite index type, `ε, ε' : n → ℤˣ` sign vectors and `o : n → ℤ` an ordering
of the indices. The lower Lie part `lowerLiePart ε ε' o c` is a real-linear map from complex
matrices into the unitary Lie algebra `𝔲(J)` of `J = TauCeti.Fock.signMatrix ε`: it takes the
part of a matrix strictly below the diagonal for `o` inside the blocks of `ε'`, adds `c` times
its diagonal, and sends the result into `𝔲(J)` by `N ↦ N - J Nᴴ J`, which is twice the
projection onto `𝔲(J)` along the `J`-Hermitian matrices. It is built from the entry masks
`Matrix.entryMask` of `TauCeti/Topology/Algebra/Module/Matrix.lean`.

These are the real Lie algebra directions of an exponential chart for the coefficient of a
highest vector: the opposite root directions inside the blocks of `ε'` (the `E_ab` with
`ε' a = ε' b` and `o a < o b`) annihilate the highest vector, so among the
`ε'`-block-diagonal directions only the strictly lower part inside the blocks and the
diagonal contribute to the derivative of that coefficient.

* `TauCeti.DiscreteSeries.lowerMask ε' o`: the part of a matrix strictly below the
  diagonal for the order `o`, inside the blocks of `ε'`.
* `TauCeti.DiscreteSeries.lowerLiePart ε ε' o c`: the real linear map
  `X ↦ N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and `N` is
  `lowerMask ε' o X` plus `c` times the diagonal of `X`; its values lie in the unitary
  Lie algebra `Matrix.unitaryLieAlgebraOf J`
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_unitaryLieAlgebraOf`) and in
  `TauCeti.Fock.blockDiagonalSubalgebra ε'`
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_blockDiagonalSubalgebra`,
  `TauCeti.DiscreteSeries.exp_lowerLiePart_mem_blockDiagonalSubalgebra`), its entry formula is
  `TauCeti.DiscreteSeries.lowerLiePart_apply_apply` (with vanishing diagonal at `c = 0`,
  `TauCeti.DiscreteSeries.lowerLiePart_zero_apply_self`), and it does not change
  `lowerMask ε' o X` (`TauCeti.DiscreteSeries.lowerMask_lowerLiePart`).
* `TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`: local
  inverse-function-theorem factorization `y = E (L (ψ y)) * b` near `1`
  adapted to `TauCeti.blockTriangularGroup ℂ o` and `TauCeti.Fock.blockDiagonalSubalgebra ε`.
* `TauCeti.DiscreteSeries.diagonal_mul_one_add_lowerMask`: left translation of the lower
  unipotent matrix `1 + lowerMask ε' o Z` by `diag (s ^ o)` is right translation of a lower
  unipotent matrix whose entries are polynomial in `s`.
* `TauCeti.DiscreteSeries.principalMinorProd_one_add_lowerMask_mul`: for `w` `K`-dominant, the
  lower unipotent factor `1 + lowerMask ε' o Z` does not change the product of minors `m_w`.
* `TauCeti.DiscreteSeries.eventually_exists_lowerMask_mul_blockTriangularGroup`: near `1`, an
  `ε'`-block-diagonal matrix is `(1 + lowerMask ε' o Z) * b` with `Z` near `0` and
  `b = 1 + (Z - lowerMask ε' o Z)` block triangular for `o`.
* `TauCeti.DiscreteSeries.IsCircleFactorization`,
  `TauCeti.DiscreteSeries.eventually_exists_isCircleFactorization`: local circle factorizations
  `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` near `1` for `ε'`-block-diagonal matrices and
  `K`-dominant weights `w`, with `A` mapping the closed unit disc into any prescribed neighbourhood
  of `1`.

## Provenance

Adapted from `New.lowerMask`, `New.lowerLiePart`, `New.lowerLiePart_mem_unitaryLie`, and
`New.exists_borel_chart` (`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), with one formulation change: the source's Lie algebra
`New.unitaryLie (signMatrix ε)` is the landed
`Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`, whose membership is stated as
`Xᴴ * J = -(J * X)`. The statements on `1 + lowerMask ε' o Z` are adapted from
`New.diagonal_mul_one_add_lowerMask`, `New.isBorelMatrix_one_add_lowerMask`, and a step of
`New.eventually_exists_isCircleFactorization` in the same file; the source states the rotation
for `s` in the unit circle, here it holds for every nonzero `s`. The structure
`IsCircleFactorization` and theorem `eventually_exists_isCircleFactorization` are adapted from
`New.IsCircleFactorization` and `New.eventually_exists_isCircleFactorization` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of the same repository.
-/

public section

open Matrix ContinuousLinearMap Topology Filter
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {n : Type*}

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the
blocks of `ε'`: it keeps the entry `(i, j)` when `o j < o i` and `ε' i = ε' j`. -/
noncomputable def lowerMask (ε' : n → ℤˣ) (o : n → ℤ) : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε' i = ε' j

@[simp]
theorem lowerMask_apply (ε' : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) (i j : n) :
    lowerMask ε' o Z i j = if o j < o i ∧ ε' i = ε' j then Z i j else 0 := by
  simp [lowerMask]

/-! ### The lower Lie part -/

variable [Fintype n] [DecidableEq n]

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where
`J = TauCeti.Fock.signMatrix ε` and `N` is `lowerMask ε' o X` plus `c` times the
diagonal of `X`. -/
noncomputable def lowerLiePart (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (TauCeti.Fock.signMatrix ε)
      (TauCeti.Fock.signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • Matrix.entryMask (R := ℂ) Eq).restrictScalars ℝ

/-- The lower Lie part of `Z` is `N - J Nᴴ J`, where `J = TauCeti.Fock.signMatrix ε` and
`N = lowerMask ε' o Z + c • Matrix.entryMask Eq Z`. -/
theorem lowerLiePart_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z
      = (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)
        - TauCeti.Fock.signMatrix ε
          * (lowerMask ε' o Z + c • Matrix.entryMask (R := ℂ) Eq Z)ᴴ
          * TauCeti.Fock.signMatrix ε := by
  simp [lowerLiePart, starL'_apply, Matrix.star_eq_conjTranspose]

/-- The diagonal entries of `X - lowerLiePart ε ε' o 2⁻¹ X` are the real parts of those of `X`;
`ε'` does not enter, since `lowerMask ε' o` vanishes on the diagonal. -/
theorem sub_lowerLiePart_apply_self (ε ε' : n → ℤˣ) (o : n → ℤ) (X : Matrix n n ℂ) (i : n) :
    (X - lowerLiePart ε ε' o 2⁻¹ X) i i = (X i i).re := by
  have h_sign : ((ε i : ℤ) : ℂ) * ((ε i : ℤ) : ℂ) = 1 := TauCeti.Fock.sign_mul_sign i
  simp [lowerLiePart_apply, TauCeti.Fock.signMatrix_eq_diagonal,
    mul_right_comm _ _ ((ε i : ℤ) : ℂ), h_sign, Complex.re_eq_add_conj]
  ring

/-- `lowerLiePart ε ε' o c` does not change the part of a matrix strictly below the diagonal for
`o` inside the blocks of `ε'`. -/
theorem lowerMask_lowerLiePart (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ) (Z : Matrix n n ℂ) :
    lowerMask ε' o (lowerLiePart ε ε' o c Z) = lowerMask ε' o Z := by
  ext i j
  by_cases h : o j < o i ∧ ε' i = ε' j
  · -- The entry `(j, i)` of `lowerMask ε' o Z + c • entryMask Eq Z`, which enters the entry
    -- `(i, j)` of `J Nᴴ J`, vanishes.
    have h_ne : i ≠ j := fun h_eq ↦ h.1.ne (by rw [h_eq])
    simp [lowerLiePart_apply, h, h.1.not_gt, h_ne, h_ne.symm, TauCeti.Fock.signMatrix_eq_diagonal,
      mul_diagonal, diagonal_mul]
  · simp [h]

/-- The values of `lowerLiePart` lie in the unitary Lie algebra of `U(diag ε)`. -/
theorem lowerLiePart_mem_unitaryLieAlgebraOf (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) :=
  lowerLiePart_apply ε ε' o c Z ▸ sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf
    TauCeti.Fock.conjTranspose_signMatrix TauCeti.Fock.signMatrix_mul_signMatrix _

/-- Entry formula for `lowerLiePart ε ε' o c Z`: entry `(i, j)` is
`N i j - ((ε i : ℤ) : ℂ) * star (N j i) * ((ε j : ℤ) : ℂ)` where
`N = lowerMask ε' o Z + c • entryMask Eq Z`. -/
theorem lowerLiePart_apply_apply (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) (i j : n) :
    lowerLiePart ε ε' o c Z i j =
      (lowerMask ε' o Z i j + c * Matrix.entryMask (R := ℂ) Eq Z i j) -
        ((ε i : ℤ) : ℂ) * star (lowerMask ε' o Z j i + c * Matrix.entryMask (R := ℂ) Eq Z j i) *
          ((ε j : ℤ) : ℂ) := by
  by_cases h : j = i <;>
    simp [lowerLiePart_apply, TauCeti.Fock.signMatrix_eq_diagonal, Matrix.mul_diagonal,
      Matrix.diagonal_mul, h]

/-- The diagonal entries of `lowerLiePart ε ε' o 0 Z` vanish. -/
@[simp]
theorem lowerLiePart_zero_apply_self (ε ε' : n → ℤˣ) (o : n → ℤ) (Z : Matrix n n ℂ) (i : n) :
    lowerLiePart ε ε' o 0 Z i i = 0 := by
  simp [lowerLiePart_apply_apply]

/-- `lowerLiePart ε ε' o c Z` lies in `TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem lowerLiePart_mem_blockDiagonalSubalgebra (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
  rw [TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  intro i j hsign
  have hne : i ≠ j := fun h ↦ hsign (congrArg ε' h)
  simp [lowerLiePart_apply_apply, hsign, hsign.symm, hne, hne.symm]

/-- The exponential of `lowerLiePart ε ε' o c Z` lies in
`TauCeti.Fock.blockDiagonalSubalgebra ε'`. -/
theorem exp_lowerLiePart_mem_blockDiagonalSubalgebra (ε ε' : n → ℤˣ) (o : n → ℤ) (c : ℂ)
    (Z : Matrix n n ℂ) :
    NormedSpace.exp (lowerLiePart ε ε' o c Z) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
  TauCeti.Fock.mem_blockDiagonalSubalgebra.2
    (TauCeti.Fock.mem_blockDiagonalSubalgebra.1
      (lowerLiePart_mem_blockDiagonalSubalgebra ε ε' o c Z)).exp_left

/-! ### Local block-triangular factorization at the identity -/

/-- If `y = E (L x) * (1 + (1 - L) x)` is invertible and lies in `blockDiagonalSubalgebra ε`,
with `E (L x) ∈ blockDiagonalSubalgebra ε` and `lowerMask ε o (L x) = lowerMask ε o x`, then the
right factor `1 + (1 - L) x` is a unit in `blockTriangularGroup ℂ o` and in
`blockDiagonalSubalgebra ε`. -/
private theorem mem_blockTriangularGroup_of_mul_eq (ε : n → ℤˣ) (o : n → ℤ)
    (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)
    {E : Matrix n n ℂ → Matrix n n ℂ} {x y : Matrix n n ℂ}
    (hmul : E (L x) * (1 + (1 - L) x) = y) (h_unit : IsUnit y)
    (h_mem : y ∈ TauCeti.Fock.blockDiagonalSubalgebra ε)
    (hLx_mem : E (L x) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε)
    (hLx_lower : lowerMask ε o (L x) = lowerMask ε o x) :
    ∃ b : GL n ℂ,
      (b : Matrix n n ℂ) = 1 + (1 - L) x ∧
      b ∈ TauCeti.blockTriangularGroup ℂ o ∧
      E (L x) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε ∧
      (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε ∧
      y = E (L x) * (b : Matrix n n ℂ) := by
  have hunit_mul : IsUnit (E (L x)) ∧ IsUnit (1 + (1 - L) x) := by
    rw [← hmul] at h_unit
    exact ⟨isUnit_of_mul_isUnit_left h_unit, isUnit_of_mul_isUnit_right h_unit⟩
  obtain ⟨u, hu⟩ := hunit_mul.1
  obtain ⟨b, hb⟩ := hunit_mul.2
  have hu_inv : (↑u⁻¹ : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε :=
    by simpa only [Matrix.coe_units_inv] using Matrix.nonsing_inv_mem (hu.symm ▸ hLx_mem)
  have hb_mem : (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε := by
    have hbeq : (b : Matrix n n ℂ) = (↑u⁻¹ : Matrix n n ℂ) * y := by
      rw [← hmul, ← hu, ← hb, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hbeq]
    exact mul_mem hu_inv h_mem
  refine ⟨b, hb, TauCeti.mem_blockTriangularGroup_iff.2 fun i j hij ↦ ?_, hLx_mem, hb_mem,
    by rw [hb, hmul]⟩
  by_cases h_sign : ε i = ε j
  · have h_ne : i ≠ j := fun h_eq ↦ hij.ne (congrArg o h_eq.symm)
    have hEntry := congrFun₂ hLx_lower.symm i j
    simp only [lowerMask_apply, hij, h_sign, and_self, ↓reduceIte] at hEntry
    simp [hb, h_ne, hEntry]
  · exact TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hb_mem i j h_sign

/-- A local factorization at `1` adapted to `TauCeti.blockTriangularGroup ℂ o` and
`TauCeti.Fock.blockDiagonalSubalgebra ε`. Given `E` with `E 0 = 1` and strict derivative `id` at
`0`, and a real-linear map `L` such that `E (L Z) ∈ blockDiagonalSubalgebra ε` and `L Z` agrees
with `Z` strictly below the diagonal inside the blocks of `ε`, there is a local map `ψ` with
`ψ 1 = 0` and strict derivative `id` at `1` such that every `y ∈ blockDiagonalSubalgebra ε` near
`1` factors as `y = E (L (ψ y)) * b` with `b ∈ blockTriangularGroup ℂ o` and both factors in
`blockDiagonalSubalgebra ε`. -/
theorem exists_eventually_eq_mul_blockTriangularGroup (ε : n → ℤˣ) (o : n → ℤ)
    (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)
    {E : Matrix n n ℂ → Matrix n n ℂ}
    (E_deriv : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0)
    (E_zero : E 0 = 1)
    (hL_mem : ∀ Z : Matrix n n ℂ, E (L Z) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε)
    (hL_lower : ∀ Z : Matrix n n ℂ, lowerMask ε o (L Z) = lowerMask ε o Z) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      (HasStrictFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0) ∧
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ TauCeti.Fock.blockDiagonalSubalgebra ε →
        ∃ b : GL n ℂ,
          (b : Matrix n n ℂ) = 1 + (1 - L) (ψ y) ∧
          b ∈ TauCeti.blockTriangularGroup ℂ o ∧
          E (L (ψ y)) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε ∧
          (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε ∧
          y = E (L (ψ y)) * (b : Matrix n n ℂ) := by
  let f (x : Matrix n n ℂ) : Matrix n n ℂ := E (L x) * (1 + (1 - L) x)
  have f_zero : f 0 = 1 := by simp [f, E_zero]
  have f_deriv : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Matrix n n ℂ)).toContinuousLinearMap 0 := by
    have first : HasStrictFDerivAt (fun x ↦ E (L x)) (.comp (.id ℝ (Matrix n n ℂ)) L) 0 :=
      .comp 0 (by simpa using E_deriv) L.hasStrictFDerivAt
    exact (first.mul' (.const_add 1 (1 - L).hasStrictFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun Z ↦ by simp [E_zero])
  let ψ : Matrix n n ℂ → Matrix n n ℂ := f_deriv.localInverse f _ 0
  have ψ_one : ψ 1 = 0 := by simpa [f_zero] using f_deriv.localInverse_apply_image
  have ψ_deriv : HasStrictFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 := by
    simpa [f_zero] using f_deriv.to_localInverse
  have right_inverse : ∀ᶠ y : Matrix n n ℂ in 𝓝 1, f (ψ y) = y := by
    simpa [f_zero] using f_deriv.eventually_right_inverse
  refine ⟨ψ, ⟨ψ_deriv, ψ_one⟩, ?_⟩
  filter_upwards [right_inverse, Units.nhds 1] with y hy h_unit h_mem
  exact mem_blockTriangularGroup_of_mul_eq ε o L hy h_unit h_mem (hL_mem (ψ y)) (hL_lower (ψ y))

/-! ### The lower unipotent matrix `1 + lowerMask ε' o Z` -/

/-- Left translation by `diag (s ^ o)` of the lower unipotent matrix `1 + lowerMask ε' o Z` is
right translation of the lower unipotent matrix `1 + N s` with
`N s i j = s ^ (o i - o j) * lowerMask ε' o Z i j`, polynomial in `s`: the entries of
`lowerMask ε' o Z` vanish unless `o j < o i`, so the exponent is a natural number. -/
theorem diagonal_mul_one_add_lowerMask (ε' : n → ℤˣ) (o : n → ℤ) {s : ℂ} (hs : s ≠ 0)
    (Z : Matrix n n ℂ) :
    diagonal (fun i ↦ s ^ o i) * (1 + lowerMask ε' o Z) =
      (1 + of fun i j ↦ s ^ (o i - o j).toNat * lowerMask ε' o Z i j) *
        diagonal fun i ↦ s ^ o i := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, Matrix.add_apply, of_apply]
  by_cases h : o j < o i ∧ ε' i = ε' j
  · have h_pow : s ^ (o i - o j).toNat * s ^ o j = s ^ o i := by
      rw [← zpow_natCast, ← zpow_add₀ hs, Int.toNat_of_nonneg (by omega), sub_add_cancel]
    rw [Matrix.one_apply_ne (by rintro rfl; exact h.1.false), zero_add, zero_add, ← h_pow]
    ring
  · obtain rfl | h_ne := eq_or_ne i j <;> simp [*]

/-- For `w` `K`-dominant for `ε'` and `o`, the lower unipotent factor `1 + lowerMask ε' o Z` on
the left does not change the product of minors `m_w`. -/
theorem principalMinorProd_one_add_lowerMask_mul {ε' : n → ℤˣ} {o : n → ℤ} {w : n → ℤ}
    (hw : IsKDominant ε' o w) (Z x : Matrix n n ℂ) :
    ((1 + lowerMask ε' o Z) * x).principalMinorProd w = x.principalMinorProd w := by
  -- By `K`-dominance, `1 + lowerMask ε' o Z` is triangular for `w`.
  have h_w : (1 + lowerMask ε' o Z).BlockTriangular w := by
    intro i j hij
    by_cases h : o j < o i ∧ ε' i = ε' j
    · exact absurd (isKDominant_iff.1 hw j i h.2.symm h.1) hij.not_ge
    · simp [Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact hij.false), h]
  -- It is triangular, with diagonal `1`, for the reverse of the injective refinement `o'` of `o`.
  let o' : n → Lex (ℤ × Fin (Fintype.card n)) := fun i ↦ toLex (o i, Fintype.equivFin n i)
  have ho' : Function.Injective (OrderDual.toDual ∘ o') := fun i j h ↦
    (Fintype.equivFin n).injective (congrArg Prod.snd (toLex.injective
      (OrderDual.toDual.injective h)))
  have h_o' : (1 + lowerMask ε' o Z).BlockTriangular (OrderDual.toDual ∘ o') := by
    intro i j hij
    have h : o' i < o' j := OrderDual.toDual_lt_toDual.1 hij
    have h_le : o i ≤ o j := by
      rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, -⟩
      exacts [h.le, h.le]
    simp [Matrix.one_apply_ne (show i ≠ j by rintro rfl; exact h.false), h_le.not_gt]
  rw [h_w.principalMinorProd_mul_left, h_o'.principalMinorProd_eq_diagChar ho' (by simp),
    Matrix.diagChar_def]
  simp

/-! ### Local circle factorizations -/

/-- A **circle factorization** of a matrix `x` for signs `ε'`, order `o`, and weight `w`: an entire
matrix curve `A : ℂ → Matrix n n ℂ` with `A 0 = 1` and an `ε'`-block-diagonal `o`-triangular unit
`b` such that `x.principalMinorProd w = Matrix.diagChar w b` and
`diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for every `s : Circle`. -/
structure IsCircleFactorization (ε' : n → ℤˣ) (o : n → ℤ) (w : n → ℤ) (x : Matrix n n ℂ)
    (A : ℂ → Matrix n n ℂ) (b : GL n ℂ) : Prop where
  mem_blockDiagonalSubalgebra : (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε'
  mem_blockTriangularGroup : b ∈ TauCeti.blockTriangularGroup ℂ o
  analyticAt : ∀ (i j : n) (s : ℂ), AnalyticAt ℂ (fun z ↦ A z i j) s
  apply_zero : A 0 = 1
  principalMinorProd_eq : x.principalMinorProd w = Matrix.diagChar w (b : Matrix n n ℂ)
  diagonal_mul_eq : ∀ s : Circle,
    Matrix.diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x =
      A s * (Matrix.diagonal (fun i : n ↦ (s : ℂ) ^ o i) * (b : Matrix n n ℂ))

/-- Every `ε'`-block-diagonal matrix `x` near `1` admits a lower-unipotent times block-triangular
factorization `x = (1 + lowerMask ε' o Z) * b` with `Z` in any neighbourhood of `0` and
`b = 1 + (Z - lowerMask ε' o Z)`. -/
theorem eventually_exists_lowerMask_mul_blockTriangularGroup (ε' : n → ℤˣ) (o : n → ℤ)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 0) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
      ∃ Z ∈ P, ∃ b : GL n ℂ,
        (b : Matrix n n ℂ) = 1 + (Z - lowerMask ε' o Z) ∧
        b ∈ TauCeti.blockTriangularGroup ℂ o ∧
        (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
        x = (1 + lowerMask ε' o Z) * (b : Matrix n n ℂ) := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask ε' o).restrictScalars ℝ
  have hL_mem (Z : Matrix n n ℂ) :
      1 + L Z ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    refine add_mem (one_mem _) ?_
    rw [TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
    intro i j hij
    simp [L, hij]
  have hL_lower (Z : Matrix n n ℂ) : lowerMask ε' o (L Z) = lowerMask ε' o Z := by
    ext i j
    by_cases h : o j < o i ∧ ε' i = ε' j <;> simp [L, h]
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨ψ, ⟨hψ, hψ_one⟩, hchart⟩ :=
    exists_eventually_eq_mul_blockTriangularGroup ε' o L (E := fun Z ↦ 1 + Z)
      (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1) hL_mem hL_lower
  have hZ : ∀ᶠ x in 𝓝 (1 : Matrix n n ℂ), ψ x ∈ P := hψ.continuousAt (hψ_one ▸ hP)
  filter_upwards [hchart, hZ] with x hx hZx hx_mem
  obtain ⟨b, hb, hb_tri, -, hb_mem, hx_eq⟩ := hx hx_mem
  exact ⟨ψ x, hZx, b, hb, hb_tri, hb_mem, hx_eq⟩

/-- **Existence of local circle factorizations.** For an injective order `o`, a `K`-dominant weight
`w` for `ε'` and `o`, and a neighbourhood `P` of `1`, every `ε'`-block-diagonal matrix `x` near `1`
admits a circle factorization `(A, b)` whose curve `A` maps the closed unit disc into `P`. -/
theorem eventually_exists_isCircleFactorization {ε' : n → ℤˣ} {o : n → ℤ} {w : n → ℤ}
    (ho : Function.Injective o) (hw : TauCeti.IsKDominant ε' o w)
    {P : Set (Matrix n n ℂ)} (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
      ∃ (A : ℂ → Matrix n n ℂ) (b : GL n ℂ),
        IsCircleFactorization ε' o w x A b ∧ ∀ s ∈ Metric.closedBall (0 : ℂ) 1, A s ∈ P := by
  let A (Z : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
    1 + Matrix.of fun i j ↦ s ^ (o i - o j).toNat * lowerMask ε' o Z i j
  have hA_zero (s : ℂ) : A 0 s = 1 := by
    ext i j
    simp [A]
  have hA_cont : Continuous (Function.uncurry A) := by
    refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
    have hmask : Continuous fun p : Matrix n n ℂ × ℂ ↦ lowerMask ε' o p.1 i j := by
      simp only [lowerMask_apply]
      split_ifs
      · exact (continuous_apply_apply i j).comp continuous_fst
      · exact continuous_const
    exact (continuous_snd.pow _).mul hmask
  have hnear : ∀ᶠ Z in 𝓝 (0 : Matrix n n ℂ), ∀ s ∈ Metric.closedBall (0 : ℂ) 1, A Z s ∈ P :=
    (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun s _ ↦
      hA_cont.continuousAt (x := ((0 : Matrix n n ℂ), s)) (by simpa [hA_zero] using hP)
  filter_upwards [eventually_exists_lowerMask_mul_blockTriangularGroup ε' o hnear] with x hx hx_mem
  obtain ⟨Z, hZ_near, b, -, hb_tri, hb_mem, hx_eq⟩ := hx hx_mem
  refine ⟨A Z, b, ⟨hb_mem, hb_tri, ?_, ?_, ?_, ?_⟩, hZ_near⟩
  · intro i j s
    simp only [A, Matrix.add_apply, Matrix.of_apply]
    exact analyticAt_const.add ((analyticAt_id.pow _).mul analyticAt_const)
  · ext i j
    simp only [A, Matrix.add_apply, Matrix.of_apply, lowerMask_apply]
    split_ifs with h
    · rw [zero_pow (by omega), zero_mul, add_zero]
    · rw [mul_zero, add_zero]
  · rw [hx_eq, principalMinorProd_one_add_lowerMask_mul hw,
      (TauCeti.mem_blockTriangularGroup_iff.1 hb_tri).principalMinorProd_eq_diagChar ho
        (TauCeti.apply_self_ne_zero_of_mem_blockTriangularGroup (R := ℂ) hb_tri ho)]
  · intro s
    rw [hx_eq, ← Matrix.mul_assoc, diagonal_mul_one_add_lowerMask ε' o (Circle.coe_ne_zero s),
      Matrix.mul_assoc]

end TauCeti.DiscreteSeries

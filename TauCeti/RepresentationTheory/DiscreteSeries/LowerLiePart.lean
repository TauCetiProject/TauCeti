/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import TauCeti.Algebra.Lie.Unitary.Form
public import TauCeti.Topology.Algebra.Module.Matrix
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse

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
  (`TauCeti.DiscreteSeries.lowerLiePart_mem_unitaryLieAlgebraOf`), and it does not change
  `lowerMask ε' o X` (`TauCeti.DiscreteSeries.lowerMask_lowerLiePart`).
* `TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`: local
  inverse-function-theorem factorization `y = E (L (ψ y)) * b` near `1`
  adapted to `TauCeti.blockTriangularGroup ℂ o` and `TauCeti.Fock.blockDiagonalSubalgebra ε`.
* `TauCeti.DiscreteSeries.diagonal_mul_one_add_lowerMask`: left translation of the lower
  unipotent matrix `1 + lowerMask ε' o Z` by `diag (s ^ o)` is right translation of a lower
  unipotent matrix whose entries are polynomial in `s`.
* `TauCeti.DiscreteSeries.principalMinorProd_one_add_lowerMask_mul`: for `w` `K`-dominant, the
  lower unipotent factor `1 + lowerMask ε' o Z` does not change the product of minors `m_w`.

## Provenance

Adapted from `New.lowerMask`, `New.lowerLiePart`, `New.lowerLiePart_mem_unitaryLie`, and
`New.exists_borel_chart` (`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean`) of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), with one formulation change: the source's Lie algebra
`New.unitaryLie (signMatrix ε)` is the landed
`Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε)`, whose membership is stated as
`Xᴴ * J = -(J * X)`. The statements on `1 + lowerMask ε' o Z` are adapted from
`New.diagonal_mul_one_add_lowerMask`, `New.isBorelMatrix_one_add_lowerMask` and a step of
`New.eventually_exists_isCircleFactorization` in the same file; the source states the rotation
for `s` in the unit circle, here it holds for every nonzero `s`.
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

end TauCeti.DiscreteSeries

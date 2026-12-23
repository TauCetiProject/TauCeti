/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryRep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Blocks
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Character
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The irreducible representations of `K_ε` and their highest weight coefficients

Let `ε : ι → ℤˣ` be signs and `K = K_ε` the maximal compact subgroup of `U(ε)`, the unitary
matrices that are block diagonal for `ε`. Number the indices of each sign `τ` by a bijection
`e τ : Fin (N τ) ≃ {i // ε i = τ}`. Reading off the two diagonal blocks is then a homomorphism from
`K` onto `U(N 1) × U(N (-1))` (`TauCeti.Fock.signBlocksHom`), and a pair of dominant weights `κ τ`
of `GL (N τ)` gives an irreducible representation of `K`.

Let `ν : ι → ℤ` be the weight that `κ` describes in this numbering, `ν (e τ a) = κ τ a`. The
product `m_ν` of principal minors is the coefficient of the highest weight vector of this
representation. By Schur orthogonality its squared norm is the reciprocal of the dimension, and the
class function `TauCeti.Fock.kTypeChar ε ν` is the character.

## Main definitions and results

* `TauCeti.Fock.signBlocksHom`: the homomorphism from `K_ε` onto the product of the unitary groups
  of the sign blocks, in a given numbering of the blocks.
* `TauCeti.Fock.kTypeRep`: the irreducible unitary representation of `K_ε` with highest weight `κ`.
* `TauCeti.Fock.inner_extremeVector_kTypeRep`: `m_ν` is the coefficient of its unit highest weight
  vector.
* `TauCeti.Fock.kTypeNormSq_eq_inv_prod_weylDimension`: `‖m_ν‖²_K` is the reciprocal of the product
  of the Weyl dimensions of the blocks of `ν`.
* `TauCeti.Fock.kTypeChar_eq_prodSchurChar`: `kTypeChar ε ν` is the character of the irreducible
  representation of highest weight `ν`.

## Provenance

Adapted from `New.Orbital.kTypeChar_diagTorusK_eq_trace_schur` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` and
`New.Data.exists_unitary_schur_rep` in `src/New/Spanning/Bessel/FillingData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
character is computed on the diagonal torus only, and the dimension is not identified.
-/

public section

open Matrix Finset
open TauCeti.DualWeylModule
open scoped InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {N : ℤˣ → ℕ}
  (e : ∀ τ, Fin (N τ) ≃ {i // ε i = τ})

/-! ### The blocks of an element of `K_ε` -/

private theorem apply_eq_zero_of_ne (k : maxCompact ε) {i j : ι} (hij : ε i ≠ ε j) :
    ((k : GL ι ℂ) : Matrix ι ι ℂ) i j = 0 :=
  mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).2 i j hij

private theorem toSquareBlock_mul_maxCompact (k k' : maxCompact ε) (τ : ℤˣ) :
    (((k * k' : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ *
        ((k' : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ := by
  rw [Subgroup.coe_mul, Units.val_mul]
  exact BlockTriangular.toSquareBlock_mul (A := ((k : GL ι ℂ) : Matrix ι ι ℂ))
    (fun i j hij ↦ apply_eq_zero_of_ne k hij.ne') (fun i j hij ↦ apply_eq_zero_of_ne k' hij.ne') τ

private theorem toSquareBlock_mem_unitaryGroup (k : maxCompact ε) (τ : ℤˣ) :
    ((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ ∈ Matrix.unitaryGroup {i // ε i = τ} ℂ := by
  have hstar : star (((k : GL ι ℂ) : Matrix ι ι ℂ)) = ((k⁻¹ : maxCompact ε) : GL ι ℂ) := by
    rw [Subgroup.coe_inv, coe_units_inv]
    exact (inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1
      (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).1)).symm
  have hblock : star (((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ) =
      (star (((k : GL ι ℂ) : Matrix ι ι ℂ))).toSquareBlock ε τ := by
    ext i j
    simp [toSquareBlock_def]
  rw [Matrix.mem_unitaryGroup_iff', hblock, hstar, ← toSquareBlock_mul_maxCompact, inv_mul_cancel,
    Subgroup.coe_one, Units.val_one, toSquareBlock_one]

/-- The homomorphism from `K_ε` to the product over the signs `τ` of the unitary groups `U(N τ)`
that reads off the diagonal blocks of a matrix, for a numbering `e τ` of the indices of sign
`τ`. It is the inverse of `TauCeti.Fock.maxCompactBlocksEquiv` with the two blocks indexed by their
signs and renumbered. -/
noncomputable def signBlocksHom : maxCompact ε →* ∀ τ, Matrix.unitaryGroup (Fin (N τ)) ℂ where
  toFun k τ := ⟨(((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ).submatrix (e τ) (e τ),
    submatrix_equiv_mem_unitary.2 (toSquareBlock_mem_unitaryGroup k τ)⟩
  map_one' := funext fun τ ↦ Subtype.ext <| by simp
  map_mul' k k' := funext fun τ ↦ Subtype.ext <|
    (congrArg (·.submatrix (e τ) (e τ)) (toSquareBlock_mul_maxCompact k k' τ)).trans
      (submatrix_mul_equiv _ _ _ (e τ) _).symm

@[simp]
theorem coe_signBlocksHom (k : maxCompact ε) (τ : ℤˣ) :
    (signBlocksHom e k τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) =
      (((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ).submatrix (e τ) (e τ) :=
  (rfl)

@[fun_prop]
theorem continuous_signBlocksHom : Continuous (signBlocksHom e) := by
  refine continuous_pi fun τ ↦ continuous_induced_rng.2 ?_
  refine continuous_matrix fun a b ↦ ?_
  exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem (e τ a).val (e τ b).val

/-- Every family of unitary matrices is the family of diagonal blocks of an element of `K_ε`. -/
theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom e) := by
  intro u
  -- Transport the blocks along the numberings and put them together by `maxCompactBlocksEquiv`.
  let f : Fin (N (-1)) ≃ {i // ¬ε i = 1} :=
    (e (-1)).trans (Equiv.subtypeEquivRight fun _ ↦ Int.units_ne_iff_eq_neg.symm)
  let p : Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ :=
    (⟨_, (submatrix_equiv_mem_unitary (e₁ := (e 1).symm) (e₂ := (e 1).symm)).2 (u 1).property⟩,
      ⟨_, (submatrix_equiv_mem_unitary (e₁ := f.symm) (e₂ := f.symm)).2 (u (-1)).property⟩)
  have h1 := coe_fst_maxCompactBlocksEquiv_symm_apply ε (maxCompactBlocksEquiv ε p)
  have h2 := coe_snd_maxCompactBlocksEquiv_symm_apply ε (maxCompactBlocksEquiv ε p)
  rw [ContinuousMulEquiv.symm_apply_apply] at h1 h2
  refine ⟨maxCompactBlocksEquiv ε p, funext fun τ ↦ Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
  rw [coe_signBlocksHom]
  rcases Int.units_eq_one_or τ with rfl | rfl
  · exact (congrFun₂ h1 (e 1 a) (e 1 b)).symm.trans (by simp [p])
  · exact (congrFun₂ h2 (f a) (f b)).symm.trans (by simp [p])

/-- An element of `K_ε` is determined by its diagonal blocks. -/
theorem signBlocksHom_injective : Function.Injective (signBlocksHom e) := by
  intro k k' h
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  by_cases hij : ε i = ε j
  · have h' := congrFun (congrFun (congrArg Subtype.val (congrFun h (ε j)))
      ((e (ε j)).symm ⟨i, hij⟩)) ((e (ε j)).symm ⟨j, rfl⟩)
    simpa [toSquareBlock_def] using h'
  · rw [apply_eq_zero_of_ne k hij, apply_eq_zero_of_ne k' hij]

/-- The diagonal blocks of a diagonal matrix are the diagonal matrices of the parts of its
entries. -/
@[simp]
theorem signBlocksHom_diagTorusK (x : ι → Circle) (τ : ℤˣ) :
    signBlocksHom e (diagTorusK ε x) τ = unitaryTorusHom (Fin (N τ)) fun a ↦ x (e τ a) := by
  refine Subtype.ext ?_
  ext a b
  simp [toSquareBlock_def, diagonal_apply, Subtype.val_inj]

/-! ### The irreducible representation of highest weight `ν` -/

section Representation

open Classical in
/-- The irreducible unitary representation of `K_ε` on the tensor product over the signs `τ` of the
Weyl modules of highest weights `κ τ`, for a numbering `e τ` of the indices of sign `τ`. -/
noncomputable def kTypeRep (κ : ∀ τ, DominantWeight (N τ)) :
    ContRepresentation ℂ (maxCompact ε) (WeylCoord N fun τ ↦ (κ τ).detShiftShape) :=
  (WeylCoord.unitaryRep N (fun τ ↦ (κ τ).detShiftShape) fun τ ↦ (κ τ).detShift).restrict
    (signBlocksHom e)

variable (κ : ∀ τ, DominantWeight (N τ))

open Classical in
/-- `kTypeRep e κ k` multiplies the coordinates by the matrix of the family of blocks of `k`. -/
@[simp]
theorem coords_kTypeRep (k : maxCompact ε) (x : WeylCoord N fun τ ↦ (κ τ).detShiftShape) :
    (kTypeRep e κ k x).coords =
      (prodSchurRep (fun τ ↦ (κ τ).detShiftShape) (fun τ ↦ (κ τ).detShift) fun τ ↦
        Unitary.toUnits (signBlocksHom e k τ)).val *ᵥ x.coords :=
  WeylCoord.coords_unitaryRep _ _ _

/-- The representation `kTypeRep e κ` preserves the inner product. -/
theorem isUnitary_kTypeRep : (kTypeRep e κ).IsUnitary := by
  classical
  exact (ContRepresentation.isUnitary_iff_norm_map _).2 fun k x ↦
    (ContRepresentation.isUnitary_iff_norm_map _).1 (WeylCoord.isUnitary_unitaryRep _)
      (signBlocksHom e k) x

/-- The orbit maps of `kTypeRep e κ` are continuous. -/
@[fun_prop]
theorem continuous_kTypeRep (x : WeylCoord N fun τ ↦ (κ τ).detShiftShape) :
    Continuous fun k ↦ kTypeRep e κ k x := by
  classical
  exact (WeylCoord.continuous_unitaryRep _ x).comp (continuous_signBlocksHom e)

/-- The representation `kTypeRep e κ` is irreducible. -/
theorem isIrreducible_kTypeRep : (kTypeRep e κ).toRepresentation.IsIrreducible := by
  classical
  have := WeylCoord.isIrreducible_unitaryRep (N := N)
    (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun τ ↦ (κ τ).detShift
  exact ((signBlocksHom e).isIrreducible_comp_surjective_iff (signBlocksHom_surjective e) _).2 this

variable {κ} {ν : ι → ℤ} (hν : ∀ τ a, ν (e τ a) = (κ τ).val a)
include hν

/-- On `K_ε` the product of principal minors of weight `ν` is the product over the signs of the
products of principal minors of the blocks. -/
private theorem principalMinorProd_eq_prod_signBlocksHom (k : maxCompact ε) :
    ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν =
      ∏ τ, (signBlocksHom e k τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ).principalMinorProd
        fun a ↦ (κ τ).val a := by
  rw [BlockTriangular.principalMinorProd_eq_prod_toSquareBlock (b := ε)
    (fun i j hij ↦ apply_eq_zero_of_ne k hij.ne') (GeneralLinearGroup.det_ne_zero _)]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [coe_signBlocksHom, ← principalMinorProd_submatrix_equiv _ (e τ)]
  congr 1
  exact funext (hν τ)

/-- **`m_ν` is the coefficient of the highest weight vector.** If `ν` is given on the block of each
sign `τ` by the dominant weight `κ τ`, then the coefficient of `kTypeRep e κ` at its unit highest
weight vector is the product of principal minors `m_ν`. -/
theorem inner_extremeVector_kTypeRep (k : maxCompact ε) :
    ⟪WeylCoord.extremeVector (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) (fun _ ↦ 1),
        kTypeRep e κ k
          (WeylCoord.extremeVector (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun _ ↦ 1)⟫_ℂ =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν := by
  classical
  rw [principalMinorProd_eq_prod_signBlocksHom e hν]
  refine (WeylCoord.inner_extremeVector_unitaryRep _ _ _ (signBlocksHom e k)).trans
    (prod_congr rfl fun τ _ ↦ ?_)
  congr 1
  ext a
  rw [Equiv.Perm.one_apply, add_comm, DominantWeight.natCast_rowLen_detShiftShape_add_detShift]

/-- **The norm of a `K`-type is the reciprocal of its dimension.** If `ν` is given on the block of
each sign `τ` by the dominant weight `κ τ`, then `‖m_ν‖²_K = 1 / ∏ τ, dim (κ τ)`, where `dim` is
Weyl's dimension. -/
theorem kTypeNormSq_eq_inv_prod_weylDimension :
    kTypeNormSq ε ν = (∏ τ, (weylDimension (κ τ) : ℝ))⁻¹ := by
  rw [kTypeNormSq_eq_inv_finrank (kTypeRep e κ) (continuous_kTypeRep e κ)
    (isIrreducible_kTypeRep e κ) (φ := innerₛₗ ℂ (WeylCoord.extremeVector _ _))
    (inner_extremeVector_kTypeRep e hν), WeylCoord.finrank_detShiftShape, Nat.cast_prod]

open Classical in
/-- **`kTypeChar` is the character of highest weight `ν`.** If `ν` is given on the block of each
sign `τ` by the dominant weight `κ τ`, then `kTypeChar ε ν k` is the product over `τ` of the traces
of the block of `k` on the irreducible representations of highest weight `κ τ`. -/
theorem kTypeChar_eq_prodSchurChar (k : maxCompact ε) :
    kTypeChar ε ν k = prodSchurChar N (fun τ ↦ (κ τ).detShiftShape) (fun τ ↦ (κ τ).detShift)
      fun τ ↦ Unitary.toUnits (signBlocksHom e k τ) := by
  rw [kTypeChar_eq_trace (kTypeRep e κ) (continuous_kTypeRep e κ) (isIrreducible_kTypeRep e κ)
    (φ := innerₛₗ ℂ (WeylCoord.extremeVector _ _)) (inner_extremeVector_kTypeRep e hν),
    ← trace_prodSchurRep_eq_prodSchurChar, ← trace_mulVecLin_eq,
    ← LinearMap.trace_conj' _ (WeylCoord.toCoords N fun τ ↦ (κ τ).detShiftShape)]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearEquiv.conj_apply_apply, WeylCoord.toCoords_apply, mulVecLin_apply]
  exact (coords_kTypeRep e κ k _).trans (by simp)

end Representation

end TauCeti.Fock

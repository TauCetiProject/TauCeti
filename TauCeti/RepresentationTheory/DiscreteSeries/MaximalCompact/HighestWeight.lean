/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary.Rep
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Blocks
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Character.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The irreducible representations of `K_ε` and their highest weight coefficients

Let `ε : ι → ℤˣ` be signs and `K = K_ε` the maximal compact subgroup of `U(ε)`, the unitary
matrices that are block diagonal for `ε`. Number the indices of each sign `τ` by a bijection
`e τ : Fin (N τ) ≃ {i // ε i = τ}`. Reading off the two diagonal blocks is then a homomorphism from
`K` onto `U(N 1) × U(N (-1))` (`TauCeti.Fock.signBlocksHom`), and a pair of dominant weights `κ τ`
of `GL (N τ)` gives an irreducible representation of `K`.

Let `ν : ι → ℤ` be the weight that `κ` describes in this numbering, `ν (e τ a) = κ τ a`. The
product `m_ν` of principal minors is the coefficient of this representation at the unit vector
`TauCeti.DualWeylModule.WeylCoord.extremalWeightVector` whose coordinates are those of the family
of highest weight tableaux. By Schur orthogonality its squared norm is the reciprocal of the
dimension, and the class function `TauCeti.Fock.kTypeChar ε ν` is the character.

## Main definitions and results

* `TauCeti.Fock.kTypeRep`: the irreducible unitary representation of `K_ε` with highest weight `κ`.
* `TauCeti.Fock.inner_extremalWeightVector_kTypeRep`: `m_ν` is its coefficient at the unit vector
  `extremalWeightVector`.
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
/-- `kTypeRep e κ k` acts as `WeylCoord.unitaryRep` at the family of blocks of `k`. -/
private theorem kTypeRep_apply (k : maxCompact ε) (x : WeylCoord N fun τ ↦ (κ τ).detShiftShape) :
    kTypeRep e κ k x = WeylCoord.unitaryRep N (fun τ ↦ (κ τ).detShiftShape)
      (fun τ ↦ (κ τ).detShift) (signBlocksHom e k) x := by
  rw [kTypeRep, ContRepresentation.restrict_apply_apply]

open Classical in
/-- As a representation, `kTypeRep e κ` is `WeylCoord.unitaryRep` composed with
`signBlocksHom e`. -/
private theorem toRepresentation_kTypeRep :
    (kTypeRep e κ).toRepresentation =
      (WeylCoord.unitaryRep N (fun τ ↦ (κ τ).detShiftShape)
        fun τ ↦ (κ τ).detShift).toRepresentation.comp (signBlocksHom e) := by
  -- both sides send `k` to the operator `x ↦ unitaryRep (signBlocksHom e k) x`
  exact MonoidHom.ext fun k ↦ LinearMap.ext fun x ↦ kTypeRep_apply e κ k x

open Classical in
/-- `kTypeRep e κ k` multiplies the coordinates by the matrix of the family of blocks of `k`. -/
@[simp]
theorem coords_kTypeRep (k : maxCompact ε) (x : WeylCoord N fun τ ↦ (κ τ).detShiftShape) :
    (kTypeRep e κ k x).coords =
      (prodSchurRep (fun τ ↦ (κ τ).detShiftShape) (fun τ ↦ (κ τ).detShift) fun τ ↦
        Unitary.toUnits (signBlocksHom e k τ)).val *ᵥ x.coords := by
  rw [kTypeRep_apply, WeylCoord.coords_unitaryRep]

/-- The representation `kTypeRep e κ` preserves the inner product. -/
theorem isUnitary_kTypeRep : (kTypeRep e κ).IsUnitary := by
  classical
  exact (WeylCoord.isUnitary_unitaryRep _).restrict (signBlocksHom e)

/-- The orbit maps of `kTypeRep e κ` are continuous. -/
@[fun_prop]
theorem continuous_kTypeRep (x : WeylCoord N fun τ ↦ (κ τ).detShiftShape) :
    Continuous fun k ↦ kTypeRep e κ k x := by
  classical
  simp only [kTypeRep_apply]
  exact (WeylCoord.continuous_unitaryRep _ x).comp (continuous_signBlocksHom e)

/-- The representation `kTypeRep e κ` is irreducible. -/
theorem isIrreducible_kTypeRep : (kTypeRep e κ).toRepresentation.IsIrreducible := by
  classical
  have := WeylCoord.isIrreducible_unitaryRep (N := N)
    (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun τ ↦ (κ τ).detShift
  rw [toRepresentation_kTypeRep]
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
    (fun i j hij ↦ maxCompact_apply_eq_zero_of_ne k hij.ne') (GeneralLinearGroup.det_ne_zero _)]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [coe_signBlocksHom, ← principalMinorProd_submatrix_equiv _ (e τ)]
  congr 1
  exact funext (hν τ)

/-- **`m_ν` is a coefficient of `kTypeRep e κ`.** If `ν` is given on the block of each sign `τ` by
the dominant weight `κ τ`, then the coefficient of `kTypeRep e κ` at the unit extremal weight
vector `extremalWeightVector _ 1`, whose coordinates are those of the family of highest weight
tableaux, is the product of principal minors `m_ν`. -/
theorem inner_extremalWeightVector_kTypeRep (k : maxCompact ε) :
    ⟪WeylCoord.extremalWeightVector (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) (fun _ ↦ 1),
        kTypeRep e κ k (WeylCoord.extremalWeightVector
          (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun _ ↦ 1)⟫_ℂ =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd ν := by
  classical
  rw [principalMinorProd_eq_prod_signBlocksHom e hν, kTypeRep_apply]
  refine (WeylCoord.inner_extremalWeightVector_unitaryRep _ _ _ (signBlocksHom e k)).trans
    (prod_congr rfl fun τ _ ↦ ?_)
  congr 1
  ext a
  rw [Equiv.Perm.one_apply, add_comm, DominantWeight.natCast_rowLen_detShiftShape_add_detShift]

/-- **`extremalWeightVector _ 1` has weight `ν`.** If `ν` is given on the block of each sign `τ` by
the dominant weight `κ τ`, then the diagonal torus acts on the unit vector
`extremalWeightVector _ 1` of `kTypeRep e κ` by the character `x ↦ ∏ a, x a ^ ν a`: it is a
highest weight vector. -/
theorem kTypeRep_diagTorusK_extremalWeightVector (x : ι → Circle) :
    kTypeRep e κ (diagTorusK ε x)
        (WeylCoord.extremalWeightVector (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun _ ↦ 1) =
      (∏ a, (x a : ℂ) ^ ν a) •
        WeylCoord.extremalWeightVector (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le) fun _ ↦ 1 := by
  classical
  -- the blocks of `diag(x)` are the diagonal matrices of the entries of `x` of each sign
  have hblock (τ : ℤˣ) : (signBlocksHom e (diagTorusK ε x) τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) =
      diagonal fun a ↦ (x (e τ a) : ℂ) := by
    ext a b
    simp [diagonal_apply]
  rw [kTypeRep_apply]
  refine (WeylCoord.unitaryRep_extremalWeightVector_of_diagonal _ _ _ _ hblock).trans ?_
  congr 1
  rw [← Fintype.prod_fiberwise (fun i ↦ ε i) fun i ↦ (x i : ℂ) ^ ν i]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [← (e τ).prod_comp]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [Equiv.Perm.one_apply, add_comm, DominantWeight.natCast_rowLen_detShiftShape_add_detShift,
    ← hν]

/-- **The squared L² norm of `m_ν` is the reciprocal of the dimension of its `K`-type.** If `ν` is
given on the block of each sign `τ` by the dominant weight `κ τ`, then
`‖m_ν‖²_K = 1 / ∏ τ, dim (κ τ)`, where `dim` is Weyl's dimension. -/
theorem kTypeNormSq_eq_inv_prod_weylDimension :
    kTypeNormSq ε ν = (∏ τ, (weylDimension (κ τ) : ℝ))⁻¹ := by
  rw [kTypeNormSq_eq_inv_finrank (kTypeRep e κ) (continuous_kTypeRep e κ)
    (isIrreducible_kTypeRep e κ) (φ := innerₛₗ ℂ (WeylCoord.extremalWeightVector _ _))
    (inner_extremalWeightVector_kTypeRep e hν), WeylCoord.finrank_detShiftShape, Nat.cast_prod]

open Classical in
/-- **`kTypeChar` is the character of highest weight `ν`.** If `ν` is given on the block of each
sign `τ` by the dominant weight `κ τ`, then `kTypeChar ε ν k` is the product over `τ` of the traces
of the block of `k` on the irreducible representations of highest weight `κ τ`. -/
theorem kTypeChar_eq_prodSchurChar (k : maxCompact ε) :
    kTypeChar ε ν k = prodSchurChar N (fun τ ↦ (κ τ).detShiftShape) (fun τ ↦ (κ τ).detShift)
      fun τ ↦ Unitary.toUnits (signBlocksHom e k τ) := by
  rw [kTypeChar_eq_trace (kTypeRep e κ) (continuous_kTypeRep e κ) (isIrreducible_kTypeRep e κ)
    (φ := innerₛₗ ℂ (WeylCoord.extremalWeightVector _ _))
    (inner_extremalWeightVector_kTypeRep e hν), ← trace_prodSchurRep_eq_prodSchurChar,
    ← trace_mulVecLin_eq,
    ← LinearMap.trace_conj' _ (WeylCoord.toCoords N fun τ ↦ (κ τ).detShiftShape)]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearEquiv.conj_apply_apply, WeylCoord.toCoords_apply, mulVecLin_apply]
  exact (coords_kTypeRep e κ k _).trans (by simp)

end Representation

end TauCeti.Fock

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SignedAlternant.Dominant
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
public import TauCeti.Analysis.Fourier.Torus.LaurentPolynomial
import TauCeti.Algebra.MonoidAlgebra.SignedAlternant.Denominator
import TauCeti.Data.Fintype.Fiber.Numbering
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.HighestWeight

/-!
# Weyl's character and dimension formulas for the maximal compact subgroup of `U(p, q)`

Let `ε : ι → ℤˣ` be signs and `K = K_ε ≅ U(p) × U(q)` the maximal compact subgroup of `U(ε)`. Order
the indices by a function `l` that is injective on the indices of each sign, and call the pair
`(a, b)` a positive compact root if `ε b = ε a` and `l b < l a`. Let `δ a` be the number of `b` such
that `(a, b)` is a positive compact root (`TauCeti.lowerCount ε l`).

For a weight `ν` that is dominant, that is increasing in `l` on each sign, let
`χ_ν = TauCeti.Fock.kTypeChar ε ν` be the character of highest weight `ν`. This file proves, for the
diagonal matrix with entries `x` on the unit circle,

`(∏ (x_a - x_b)) * χ_ν (diag x) = ∑ sgn(w) x ^ ((ν + δ) ∘ w)`,

the product over the positive compact roots and the sum over the permutations `w` that preserve
`ε`. It follows that `χ_ν` is a Laurent polynomial on the torus, whose product with the Weyl
denominator is the signed alternant of `ν + δ`. The dimension formula is
`‖m_ν‖⁻²_K * ∏ (δ_a - δ_b) = ∏ ((ν + δ)_a - (ν + δ)_b)`, as `‖m_ν‖⁻²_K` is the dimension.

Since every element of `K` is conjugate to a diagonal matrix
(`TauCeti.Fock.exists_isConj_diagTorusK`), these formulas determine `χ_ν`.

## Main results

* `TauCeti.Fock.prod_sub_mul_kTypeChar_diagTorusK`: Weyl's character formula for `K_ε`.
* `TauCeti.Fock.exists_torusEval_eq_kTypeChar_diagTorusK`: the character is a Laurent polynomial on
  the torus.
* `TauCeti.Fock.inv_kTypeNormSq_mul_prod_lowerCount_sub`: Weyl's dimension formula for `K_ε`.
* `TauCeti.Fock.inv_kTypeNormSq_const`: Weyl's dimension formula for `U(n)`.

## References

* H. Weyl, *The Classical Groups* (1939), Chapter VII.
* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 24.

## Provenance

Adapted from `New.Orbital.weyl_character_kTypeChar` and `New.weyl_dimension_formula` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
dimension formula is stated for `U(n)` and follows from the character formula by a limit at the
identity; here both come from the irreducible representation of highest weight `ν`.
-/

public section

open Matrix Finset Function
open TauCeti.DualWeylModule

namespace TauCeti.Fock

variable {ι : Type*} {ε : ι → ℤˣ}

/-! ### The signed alternant on the torus -/

section SignedAlternant

variable {N : ℤˣ → ℕ} {e : ∀ τ, Fin (N τ) ≃ {i // ε i = τ}} [Fintype ι]

/-- The value of a signed alternant on the torus is a product over the signs of determinants. -/
private theorem torusEval_signedAlternant_eq_prod_det [DecidableEq ι] (κ : ι → ℤ) (x : ι → Circle) :
    torusEval x (signedAlternant ℂ ε κ) =
      ∏ τ, det (of fun a b : Fin (N τ) ↦ (x (e τ a) : ℂ) ^ κ (e τ b)) := by
  let Z : Matrix ι ι ℂ := of fun a b ↦ if ε a = ε b then (x a : ℂ) ^ κ b else 0
  have hZ : Z.BlockTriangular ε := fun a b hab ↦ ite_eq_right hab.ne'
  have hdet : torusEval x (signedAlternant ℂ ε κ) = Z.det := by
    rw [signedAlternant_eq_det, AlgHom.map_det]
    congr 1
    ext a b
    simp [Z, apply_ite (torusEval x), Pi.single_apply, prod_ite_eq']
  rw [hdet, hZ.det_fintype]
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [← det_submatrix_equiv_self (e τ)]
  congr 1
  ext a b
  simp [Z, toSquareBlock_def, (e τ a).property, (e τ b).property]

end SignedAlternant

/-! ### Weyl's character formula -/

section Character

variable [Fintype ι] [DecidableEq ι] {α : Type*} [LinearOrder α] {l : ι → α}
  (hl : Injective fun a ↦ (ε a, l a)) {ν : ι → ℤ}
  (hν : IsKDominant ε (OrderDual.toDual ∘ l) ν)
include hl hν

/-- **Weyl's character formula for `K_ε`.** Let `l` be injective on the indices of each sign, and
let `ν` be dominant: increasing in `l` on each sign. The product of `x_a - x_b` over the positive
compact roots, `ε b = ε a` and `l b < l a`, times the character of highest weight `ν` at the
diagonal matrix with entries `x`, is the value at `x` of the signed alternant
`∑ sgn(w) x ^ ((ν + δ) ∘ w)`, for `δ = lowerCount ε l`. -/
theorem prod_sub_mul_kTypeChar_diagTorusK (x : ι → Circle) :
    (∏ a, ∏ b with ε b = ε a ∧ l b < l a, ((x a : ℂ) - x b)) * kTypeChar ε ν (diagTorusK ε x) =
      torusEval x (signedAlternant ℂ ε (ν + lowerCount ε l)) := by
  classical
  obtain ⟨e, he⟩ := exists_fiberNumbering_strictAnti hl
  let κ (τ : ℤˣ) : DominantWeight (Fintype.card {i // ε i = τ}) :=
    ⟨fun a ↦ ν (e τ a), hν.antitone_comp_fiberNumbering he τ⟩
  -- The denominator is the signed alternant of `δ`, a product of determinants over the signs.
  have hdenom : ∏ a, ∏ b with ε b = ε a ∧ l b < l a, ((x a : ℂ) - x b) =
      torusEval x (signedAlternant ℂ ε (lowerCount ε l)) := by
    have h := signedAlternant_card_lt_eq_prod (R := ℂ) (A := ℤ) hl
    rw [show lowerCount ε l = fun a ↦ ((#{b | ε b = ε a ∧ l b < l a} : ℕ) : ℤ) from
      funext (lowerCount_apply ε l), h]
    simp only [map_prod, map_sub, torusEval_single_single]
  have h := prodSchurChar_mul_prod_det_of_isRoot_charpoly (R := ℂ)
    (fun τ ↦ Fintype.card {i // ε i = τ}) (fun τ ↦ (κ τ).detShiftShape) (fun τ ↦ (κ τ).detShift)
    (fun τ ↦ (κ τ).colLen_zero_detShiftShape_le)
    (fun τ ↦ Unitary.toUnits (signBlocksHom e (diagTorusK ε x) τ))
    (fun τ a ↦ Circle.toUnits (x (e τ a))) fun τ a ↦ by
      rw [Unitary.val_toUnits_apply, signBlocksHom_diagTorusK, coe_unitaryTorusHom,
        charpoly_diagonal, Polynomial.isRoot_prod]
      exact ⟨a, mem_univ a, by simp⟩
  rw [← kTypeChar_eq_prodSchurChar e (fun _ _ ↦ rfl)] at h
  rw [hdenom, mul_comm, torusEval_signedAlternant_eq_prod_det (e := e),
    torusEval_signedAlternant_eq_prod_det (e := e)]
  convert h using 4 with τ _ τ
  · ext a b
    rw [of_apply, of_apply, lowerCount_fiberNumbering he, ← zpow_natCast]
    congr 1
    omega
  · ext a b
    have hrow := (κ τ).natCast_rowLen_detShiftShape_add_detShift b
    have hexp : (ν + lowerCount ε l) (e τ b) = (κ τ).detShift +
        (((κ τ).detShiftShape.rowLen b + (Fintype.card {i // ε i = τ} - 1 - b) : ℕ) : ℤ) := by
      have := b.isLt
      rw [Pi.add_apply, lowerCount_fiberNumbering he]
      simp only [κ] at hrow ⊢
      omega
    simp only [hexp, Units.val_zpow_eq_zpow_val, Circle.toUnits_apply, Units.val_mk0]

/-- **The character of a `K`-type is a Laurent polynomial on the torus.** There is a Laurent
polynomial `P` whose value at `x` is the character of highest weight `ν` at the diagonal matrix with
entries `x`. Its product with the Weyl denominator is the signed alternant of `ν + δ`, for
`δ = lowerCount ε l`. -/
theorem exists_torusEval_eq_kTypeChar_diagTorusK :
    ∃ P : AddMonoidAlgebra ℂ (ι → ℤ),
      (∀ x, torusEval x P = kTypeChar ε ν (diagTorusK ε x)) ∧
        (∏ a, ∏ b with ε b = ε a ∧ l b < l a,
            (.single (Pi.single a 1) 1 - .single (Pi.single b 1) 1)) * P =
          signedAlternant ℂ ε (ν + lowerCount ε l) := by
  classical
  obtain ⟨e, he⟩ := exists_fiberNumbering_strictAnti hl
  let κ (τ : ℤˣ) : DominantWeight (Fintype.card {i // ε i = τ}) :=
    ⟨fun a ↦ ν (e τ a), hν.antitone_comp_fiberNumbering he τ⟩
  -- The representation has a basis of weight vectors, indexed by pairs `T` of tableaux.
  let γ (T : ∀ τ, BoundedSSYT (Fintype.card {i // ε i = τ}) (κ τ).detShiftShape) : ι → ℤ :=
    (Equiv.piFiberNumbering e ℤ).symm fun τ a ↦ (κ τ).detShift + BoundedSSYT.weight (T τ) a
  have hγ (T) (τ : ℤˣ) (a : Fin (Fintype.card {i // ε i = τ})) :
      γ T (e τ a) = (κ τ).detShift + BoundedSSYT.weight (T τ) a :=
    Equiv.piFiberNumbering_symm_apply_apply e _ τ a
  have hP (x : ι → Circle) : torusEval x (∑ T, .single (γ T) 1) =
      kTypeChar ε ν (diagTorusK ε x) := by
    have hdiag (τ : ℤˣ) : (Unitary.toUnits (signBlocksHom e (diagTorusK ε x) τ) :
        Matrix _ _ ℂ) = diagonal fun a ↦ (x (e τ a) : ℂ) := by
      rw [Unitary.val_toUnits_apply, signBlocksHom_diagTorusK, coe_unitaryTorusHom]
    rw [kTypeChar_eq_prodSchurChar e (κ := κ) (fun _ _ ↦ rfl), prodSchurChar_def]
    simp only [coe_schurRep_apply, hdiag, schurMatrix_diagonal, trace_smul, trace_diagonal,
      Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, det_diagonal, smul_eq_mul,
      map_sum, torusEval_single, one_mul, mul_sum]
    rw [prod_univ_sum, Fintype.piFinset_univ]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [← Fintype.prod_fiberwise ε]
    refine prod_congr rfl fun τ _ ↦ ?_
    rw [← (e τ).prod_comp, ← prod_zpow, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ ↦ ?_
    rw [hγ, zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast]
  refine ⟨_, hP, eq_of_torusEval_eq fun x ↦ ?_⟩
  rw [map_mul, hP, ← prod_sub_mul_kTypeChar_diagTorusK hl hν]
  simp only [map_prod, map_sub, torusEval_single_single]

/-! ### Weyl's dimension formula -/

/-- **Weyl's dimension formula for `K_ε`.** Let `l` be injective on the indices of each sign and `ν`
dominant. The reciprocal of `‖m_ν‖²_K`, which is the dimension of the irreducible representation of
highest weight `ν`, is the quotient of the products of `(ν + δ)_a - (ν + δ)_b` and of `δ_a - δ_b`
over the positive compact roots, `ε b = ε a` and `l b < l a`, for `δ = lowerCount ε l`. -/
theorem inv_kTypeNormSq_mul_prod_lowerCount_sub :
    (kTypeNormSq ε ν)⁻¹ *
        ∏ a, ∏ b with ε b = ε a ∧ l b < l a, ((lowerCount ε l a : ℝ) - lowerCount ε l b) =
      ∏ a, ∏ b with ε b = ε a ∧ l b < l a,
        (((ν + lowerCount ε l) a : ℝ) - (ν + lowerCount ε l) b) := by
  obtain ⟨e, he⟩ := exists_fiberNumbering_strictAnti hl
  let κ (τ : ℤˣ) : DominantWeight (Fintype.card {i // ε i = τ}) :=
    ⟨fun a ↦ ν (e τ a), hν.antitone_comp_fiberNumbering he τ⟩
  rw [kTypeNormSq_eq_inv_prod_weylDimension e (κ := κ) (fun _ _ ↦ rfl), inv_inv,
    prod_prod_filter_fiber_lt_eq he, prod_prod_filter_fiber_lt_eq he, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  have h := weylDimension_mul_superFactorial (κ τ)
  rw [weylDimensionNumerator_eq_prod_prod, ← prod_Ioi_sub_eq_superFactorial ℤ] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  convert h' using 4 with i _ j _ i _ j
  · rw [lowerCount_fiberNumbering he, lowerCount_fiberNumbering he]
    push_cast
    simp
  · rw [Pi.add_apply, Pi.add_apply, lowerCount_fiberNumbering he, lowerCount_fiberNumbering he]
    push_cast
    simp only [κ]
    ring

omit hl hν in
/-- **Weyl's dimension formula for `U(n)`.** For equal signs `K_ε` is the unitary group `U(n)`. Let
`l` be injective and `ν` increasing in `l`. The reciprocal of `‖m_ν‖²_K`, which is the dimension of
the irreducible representation of highest weight `ν`, is
`∏ ((ν + δ)_a - (ν + δ)_b) / ∏_{i < n} i!`, the first product over the pairs with `l b < l a`, for
`δ_a` the number of the `b` with `l b < l a`. -/
theorem inv_kTypeNormSq_const (s : ℤˣ) (hl : Injective l)
    (hν : IsKDominant (fun _ : ι ↦ s) (OrderDual.toDual ∘ l) ν) :
    (kTypeNormSq (fun _ : ι ↦ s) ν)⁻¹ =
      (∏ a, ∏ b with l b < l a, (((ν + lowerCount (fun _ ↦ s) l) a : ℝ) -
        (ν + lowerCount (fun _ ↦ s) l) b)) / (Fintype.card ι - 1).superFactorial := by
  have hl' : Injective fun a ↦ ((fun _ : ι ↦ s) a, l a) := fun a b h ↦ hl (Prod.ext_iff.1 h).2
  have h := inv_kTypeNormSq_mul_prod_lowerCount_sub hl' hν
  obtain ⟨e, he⟩ := exists_fiberNumbering_strictAnti hl'
  have hδ : ∏ a, ∏ b with s = s ∧ l b < l a,
      ((lowerCount (fun _ ↦ s) l a : ℝ) - lowerCount (fun _ ↦ s) l b) =
        (Fintype.card ι - 1).superFactorial := by
    rw [prod_prod_filter_fiber_lt_eq he, Fintype.prod_eq_single s fun τ hτ ↦ ?_]
    · have hcard : Fintype.card {_i : ι // s = s} = Fintype.card ι := by simp
      rw [← hcard, ← prod_Ioi_sub_eq_superFactorial ℝ]
      refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
      rw [lowerCount_fiberNumbering he, lowerCount_fiberNumbering he]
      push_cast
      ring
    · have : IsEmpty (Fin (Fintype.card {_i : ι // s = τ})) := by
        simp [Ne.symm hτ, Fin.isEmpty_iff]
      exact prod_of_isEmpty _
  rw [hδ] at h
  rw [eq_div_iff (by exact_mod_cast (Nat.superFactorial_pos _).ne'), h]
  simp

end Character

end TauCeti.Fock

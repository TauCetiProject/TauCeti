/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.FieldTheory.Frobenius.PIndependent
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.PiLex
import TauCeti.RingTheory.Derivation.Basic

/-!
# Operators separating the `p`-monomials in coordinates

Let `R` be a commutative algebra of prime characteristic `p` over a commutative ring `k`, with
elements `x₁, …, x_d` and `k`-derivations `∂₁, …, ∂_d` dual to them, `∂ᵢ xⱼ = δᵢⱼ`. The
derivations need not commute. This file constructs `k`-linear operators `φ_γ` of `R`, one for each
exponent `γ ∈ {0, …, p - 1}^d`, that are linear over the subring `R^p` of `p`-th powers and pick
out the coefficients of the `p`-monomials `x^β = ∏ⱼ xⱼ ^ βⱼ`: `φ_γ (x^β) = δ_{γβ}`. Consequently
the map `(r_α)_α ↦ ∑_α r_α ^ p x^α` is injective when `R` is reduced.

Such coordinates and derivations arise from a surjection of the Kähler differentials of a local
algebra onto a free module (`KaehlerDifferential.exists_coordinates_of_kaehler_surjection`). The
operators give the independence of the `p`-monomials in the coordinates over `R^p`. For a normal
local ring `R` of a variety over a perfect field whose differentials surject onto a free module of
rank `dim R`, further arguments use them to show that these `p`-monomials form a basis of `R` over
`R^p`, so that the Frobenius of `R` is flat and `R` is regular by Kunz's theorem; this is the
argument of Duarte and Núñez-Betancourt. Only the independence is proved in this file.

The construction follows their proof. For `α ∈ {0, …, p - 1}^d`, the composite
`∂^α = ∂₁ ^ α₁ ∘ ⋯ ∘ ∂_d ^ α_d`, taken in a fixed order of the indices, sends `x^β` to
`(∏ᵢ βᵢ (βᵢ - 1) ⋯ (βᵢ - αᵢ + 1)) x^(β - α)`. The matrix `(∂^α (x^β))_{α, β}` is therefore
triangular for the lexicographic order, with the units `α! = ∏ᵢ αᵢ!` on its diagonal (each
`αᵢ < p`), so it is invertible over `R`. With `c` its inverse, `φ_γ = ∑_α c_{γα} ∂^α`. Neither
locality of `R` nor any condition on the `xⱼ` beyond `∂ᵢ xⱼ = δᵢⱼ` is needed.

## Main results

* `TauCeti.exists_pMonomialOperators`: there are `k`-linear operators `φ_γ` of `R`, linear over
  `p`-th powers, with `φ_γ (x^β) = δ_{γβ}`.
* `TauCeti.sum_pow_mul_pMonomial_injective`: if `R` is reduced, `(r_α)_α ↦ ∑_α r_α ^ p x^α` is
  injective.

## References

* D. Duarte, L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam.
  38 (2022), proof of Theorem 3.10.
* A. Nobile, *Notes on Nash modification*, Section 5.
-/

public section

open Matrix

namespace TauCeti

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*} [Fintype ι]
  {x : ι → R} {D : ι → Derivation k R R}

/-- The composite `∏ᵢ ∂ᵢ ^ αᵢ` of powers of the derivations, in the order of
`Finset.univ.toList`. -/
private noncomputable def compPow (D : ι → Derivation k R R) (α : ι → ℕ) : Module.End k R :=
  (Finset.univ.toList.map fun i ↦ (D i : Module.End k R) ^ α i).prod

/-- The composite of the powers `∂ᵢ ^ αᵢ`, for `i` running through a list `l` without repetition,
lowers the exponents of a monomial at the indices in `l`. -/
private theorem list_prod_apply_prod_pow [DecidableEq ι]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (α : ι → ℕ) {l : List ι} (hl : l.Nodup)
    (β : ι → ℕ) :
    (l.map fun i ↦ (D i : Module.End k R) ^ α i).prod (∏ j, x j ^ β j) =
      (l.map fun i ↦ (β i).descFactorial (α i)).prod •
        ∏ j, x j ^ (if j ∈ l then β j - α j else β j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have ht : ∀ j, D i (x j) = if j = i then 1 else 0 := fun j ↦ by
      simp [hD, eq_comm]
    have hexp : ((fun j ↦ if j ∈ l then β j - α j else β j) - Pi.single i (α i) : ι → ℕ) =
        fun j ↦ if j ∈ i :: l then β j - α j else β j := by
      ext j
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl, map_nsmul,
      pow_apply_eq_iterate, Derivation.coeFn_coe,
      Derivation.iterate_apply_prod_pow_of_apply_eq (D i) ht, hexp, smul_smul]
    simp [hi, mul_comm]

/-- `∂^α (x^β) = (∏ᵢ βᵢ (βᵢ - 1) ⋯ (βᵢ - αᵢ + 1)) x^(β - α)`. -/
private theorem compPow_apply_prod_pow [DecidableEq ι]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (α β : ι → ℕ) :
    compPow D α (∏ j, x j ^ β j) =
      (∏ i, (β i).descFactorial (α i)) • ∏ j, x j ^ (β j - α j) := by
  rw [compPow]
  simpa [Finset.prod_map_toList] using
    list_prod_apply_prod_pow hD α (Finset.nodup_toList Finset.univ) β

/-- The composite `∂^α` is linear over `p`-th powers. -/
private theorem compPow_pow_mul (p : ℕ) [CharP R p] (D : ι → Derivation k R R) (α : ι → ℕ)
    (r f : R) :
    compPow D α (r ^ p * f) = r ^ p * compPow D α f := by
  have h : Commute (LinearMap.mulLeft k (r ^ p)) (compPow D α) :=
    Commute.list_prod_right _ _ fun T hT ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hT
      exact LinearMap.ext fun g ↦ by
        simpa [pow_apply_eq_iterate] using ((D i).iterate_apply_mul_of_apply_eq_zero
          ((D i).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero R p) r) (α i) g).symm
  exact (LinearMap.congr_fun h.eq f).symm

variable {p : ℕ} [Fact p.Prime] [CharP R p] [DecidableEq ι]

/-- The matrix `(∂^α (x^β))_{α, β}` over the exponents `α, β ∈ {0, …, p - 1}^d`. -/
private noncomputable def compPowMatrix (p : ℕ) (x : ι → R) (D : ι → Derivation k R R) :
    Matrix (ι → Fin p) (ι → Fin p) R :=
  Matrix.of fun α β ↦ compPow D (fun i ↦ α i) (∏ j, x j ^ (β j : ℕ))

/-- The matrix `(∂^α (x^β))_{α, β}` is invertible: it is triangular for the lexicographic order
on the exponents, with the units `∏ᵢ αᵢ!` on its diagonal. -/
private theorem isUnit_det_compPowMatrix (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    IsUnit (compPowMatrix p x D).det := by
  -- Order the indices, so that the exponents carry the lexicographic linear order.
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have hentry (α β : ι → Fin p) : compPowMatrix p x D α β =
      ((∏ i, (β i : ℕ).descFactorial (α i) : ℕ) : R) * ∏ j, x j ^ ((β j : ℕ) - α j) := by
    rw [compPowMatrix, Matrix.of_apply, compPow_apply_prod_pow hD, nsmul_eq_mul]
  have htri : (compPowMatrix p x D).reindex toLex toLex |>.IsUpperTriangular := by
    intro a b hba
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hentry]
    -- An entry is zero unless `ofLex a ≤ ofLex b` pointwise, which would give `a ≤ b`.
    obtain ⟨i, hi⟩ : ∃ i, ((ofLex b) i : ℕ) < (ofLex a) i := by
      by_contra! h
      have hle : ofLex a ≤ ofLex b := fun i ↦ Fin.le_def.mpr (h i)
      exact (Pi.toLex_monotone hle).not_gt hba
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hi),
      Nat.cast_zero, zero_mul]
  rw [← Matrix.det_reindex_self toLex, Matrix.det_of_isUpperTriangular htri,
    IsUnit.prod_univ_iff]
  intro a
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hentry]
  simp only [Nat.descFactorial_self, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one,
    Nat.cast_prod, IsUnit.prod_univ_iff]
  exact fun i ↦ (IsUnit.natCast_factorial_iff_of_charP p).mpr (ofLex a i).isLt

omit [Fintype ι] in
/-- **Operators separating the `p`-monomials.** Let `R` be a commutative `k`-algebra of prime
characteristic `p`, and let `x : ι → R` and `k`-derivations `D : ι → Derivation k R R`, indexed by a
finite type, satisfy `D i (x j) = δᵢⱼ`. Then there are `k`-linear operators `φ γ` of `R`, one for
each exponent `γ : ι →₀ Fin p`, that are linear over `p`-th powers and satisfy
`φ γ (x^β) = δ_{γβ}` on the `p`-monomials `x^β = pMonomial p x β`. -/
theorem exists_pMonomialOperators [Finite ι] (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    ∃ φ : (ι →₀ Fin p) → Module.End k R,
      (∀ γ β, φ γ (pMonomial p x β) = if γ = β then 1 else 0) ∧
        ∀ γ (r f : R), φ γ (r ^ p * f) = r ^ p * φ γ f := by
  have := Fintype.ofFinite ι
  set N := compPowMatrix p x D
  have hN : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_det_compPowMatrix hD)
  refine ⟨fun γ ↦ ∑ α, N⁻¹ (Finsupp.equivFunOnFinite γ) α • compPow D (fun i ↦ α i), ?_, ?_⟩
  · intro γ β
    have h := congr_fun₂ hN (Finsupp.equivFunOnFinite γ) (Finsupp.equivFunOnFinite β)
    simp only [Matrix.mul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
    -- The entry `N α β` is `∂^α (x^β)`, and `x^β` is the product `∏ⱼ xⱼ ^ βⱼ`.
    simpa [pMonomial_eq_fintype_prod, N, compPowMatrix] using h
  · intro γ r f
    simp [compPow_pow_mul p, Finset.mul_sum, mul_left_comm]

/-- **The `p`-monomials are independent over `p`-th powers.** Under the hypotheses of
`TauCeti.exists_pMonomialOperators`, if `R` is reduced, then the map
`(r_α)_α ↦ ∑_α r_α ^ p x^α` from families indexed by the exponents `α : ι →₀ Fin p` is
injective. -/
theorem sum_pow_mul_pMonomial_injective [IsReduced R]
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    Function.Injective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators hD
  -- `φ γ` recovers the coefficient `r γ ^ p` from `∑_α r α ^ p x^α`.
  have hcoeff (r : (ι →₀ Fin p) → R) (γ : ι →₀ Fin p) :
      φ γ (∑ α, r α ^ p * pMonomial p x α) = r γ ^ p := by
    simp [map_sum, hpow, hφ]
  intro r s h
  funext γ
  apply frobenius_inj R p
  simpa [frobenius_def, hcoeff] using congr_arg (φ γ) h

end TauCeti

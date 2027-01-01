/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv
import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer

/-!
# The alternant form of the Laplace–Beltrami operator

Let `a_β` be the alternant of the exponents `β` in the variables `x₀, …, x_{N-1}`, and let
`a_δ = ∏_{i < j} (xⱼ - xᵢ)` be the Vandermonde alternant, for `δ = (0, 1, …, N - 1)`. For a
symmetric polynomial `f = ∑ᵢ cᵢ x^{dᵢ}` over a commutative ring, Stanley's operator `D(α)`
(`TauCeti.Jack.laplaceBeltrami`) satisfies

`a_δ · D(α) f = ∑ᵢ cᵢ (α ∑ⱼ (dᵢⱼ choose 2) + ∑ⱼ j dᵢⱼ) a_{δ + dᵢ}`.

This is the counterpart for `D(α)` of the alternant form of Macdonald's difference operators
(`TauCeti.Macdonald.algebraMap_alternant_mul_difference_sum_monomial`), and lets the two operators
be compared coefficient by coefficient.

The derivation `∑ᵢ (xᵢ² ∂ᵢ f) ∂ᵢ` multiplies `xⱼ - xᵢ` by the divided difference `Δᵢⱼ (xᵢ² ∂ᵢ f)`,
so it multiplies `a_δ` by the first-order part `∑_{i < j} Δᵢⱼ (xᵢ² ∂ᵢ f)` of `D(α) f`. No
denominators occur, and the coefficient ring may have zero divisors.

## Main results

* `TauCeti.Jack.alternant_mul_sum_sum_demazure`: for symmetric `f`, the product of `a_δ` and the
  first-order part of `D(α) f` is `∑ᵢ (xᵢ ∂ᵢ a_δ) (xᵢ ∂ᵢ f)`.
* `TauCeti.Jack.alternant_mul_laplaceBeltrami_sum_monomial`: the alternant form of `D(α)`.
* `TauCeti.Jack.alternant_mul_laplaceBeltrami_one_apply`: at `α = 1` the alternant form is diagonal,
  `a_δ · D(1) f = H (a_δ f) - (∑ⱼ (j choose 2)) a_δ f` with `H = ∑ⱼ xⱼ² ∂ⱼ^(2)`, which multiplies
  each alternant `a_β` by `∑ⱼ (βⱼ choose 2)`.
* `TauCeti.Jack.alternant_rev_mul_laplaceBeltrami_one_apply`: the same identity for the alternant
  of the descending staircase `(N - 1, …, 1, 0)`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320: the Jack differential operators written as
  antisymmetrizations divided by `a_δ`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, for the operator `D(α)`.
-/

public section

open MvPolynomial Finset

namespace TauCeti.Jack

variable {R : Type*} [CommRing R] {N : ℕ}

/-- **The first-order part of `D(α)` in alternant form**: for a symmetric polynomial `f`, the
product of the Vandermonde alternant `a_δ` and `∑_{i < j} Δᵢⱼ (xᵢ² ∂ᵢ f)`, the part of `D(α) f` that
does not involve `α`, is `∑ᵢ (xᵢ ∂ᵢ a_δ) (xᵢ ∂ᵢ f)`. -/
theorem alternant_mul_sum_sum_demazure {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    TauCeti.alternant (Fin N) R (fun j ↦ j) *
        ∑ i, ∑ j ∈ Ioi i, (if h : i = j then 0 else demazure R h (X i ^ 2 * pderiv i f)) =
      ∑ i, X i * pderiv i (TauCeti.alternant (Fin N) R fun j ↦ j) * (X i * pderiv i f) := by
  -- The derivation `D = ∑ᵢ (xᵢ² ∂ᵢ f) ∂ᵢ` multiplies `xⱼ - xᵢ` by `Δᵢⱼ (xᵢ² ∂ᵢ f)`.
  let D : Derivation R (MvPolynomial (Fin N) R) (MvPolynomial (Fin N) R) :=
    mkDerivation R fun i ↦ X i ^ 2 * pderiv i f
  have hD (i j : Fin N) (h : i ≠ j) :
      D (X j - X i) = (X j - X i) * demazure R h (X i ^ 2 * pderiv i f) := by
    have := X_sub_X_mul_demazure h (X i ^ 2 * pderiv i f)
    rw [hf.rename_X_pow_mul_pderiv, Equiv.swap_apply_left] at this
    simp only [D, map_sub, mkDerivation_X]
    linear_combination this
  have hsum : ∑ i, X i * pderiv i (TauCeti.alternant (Fin N) R fun j ↦ j) * (X i * pderiv i f) =
      D (TauCeti.alternant (Fin N) R fun j ↦ j) := by
    rw [derivation_apply_eq_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [D, mkDerivation_X, smul_eq_mul]
    ring
  rw [hsum, alternant_fin_val_eq_vandermonde, prod_sigma', sum_sigma', Derivation.leibniz_prod,
    mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have h : p.1 ≠ p.2 := (mem_Ioi.1 (mem_sigma.1 hp).2).ne
  rw [dite_eq_right h, hD _ _ h, smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ hp]

/-- **The alternant form of the Laplace–Beltrami operator**: for a symmetric polynomial
`f = ∑_{i ∈ s} cᵢ x^{dᵢ}`,
`a_δ · D(α) f = ∑_{i ∈ s} cᵢ (α ∑ⱼ (dᵢⱼ choose 2) + ∑ⱼ j dᵢⱼ) a_{δ + dᵢ}`, where `a_δ` is the
Vandermonde alternant of the exponents `δ = (0, 1, …, N - 1)`. The monomials need not be
distinct. -/
theorem alternant_mul_laplaceBeltrami_sum_monomial (α : R) {ι : Type*} (s : Finset ι)
    (d : ι → Fin N →₀ ℕ) (c : ι → R) (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) :
    TauCeti.alternant (Fin N) R (fun j ↦ j) *
        laplaceBeltrami α (∑ i ∈ s, monomial (d i) (c i)) =
      ∑ i ∈ s, (c i * (α * ∑ j, ((d i j).choose 2 : R) + ∑ j : Fin N, (j * d i j : R))) •
        TauCeti.alternant (Fin N) R fun j ↦ j + d i j := by
  -- The second-order part of `D(α)` multiplies each monomial `x^d` by `∑ⱼ (dⱼ choose 2)`.
  have h₂ : ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2) (∑ i ∈ s, monomial (d i) (c i)) =
      ∑ i ∈ s, monomial (d i) (c i * ∑ j, ((d i j).choose 2 : R)) := by
    simp only [map_sum, mul_sum, X_pow_mul_hasseDeriv_single_monomial]
    rw [sum_comm]
    simp only [smul_monomial, nsmul_eq_mul, mul_comm (c _)]
  have hsymm := hf.sum_X_pow_mul_hasseDeriv_single 2
  rw [h₂] at hsymm
  -- The first-order part, before antisymmetrization, pairs `x^δ` with the monomials `x^d`.
  set δ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ j with hδ
  have hδj (j : Fin N) : δ j = j := by rw [hδ, Finsupp.equivFunOnFinite_symm_apply_apply]
  have hδd (i : ι) : ⇑(δ + d i) = fun j : Fin N ↦ (j : ℕ) + d i j := by
    ext j
    rw [add_apply, hδj]
  have h₁ : ∑ j, X j * pderiv j (monomial δ (1 : R)) *
        (X j * pderiv j (∑ i ∈ s, monomial (d i) (c i))) =
      ∑ i ∈ s, monomial (δ + d i) (c i * ∑ j : Fin N, (j * d i j : R)) := by
    simp only [map_sum, mul_sum, X_mul_pderiv_monomial]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [smul_monomial, monomial_mul_monomial, nsmul_eq_mul, mul_one]
    rw [hδj]
    congr 1
    ring
  have halt : TauCeti.alternant (Fin N) R (fun j ↦ j) =
      antisymmetrization (Fin N) R (monomial δ 1) := by
    simp [antisymmetrization_monomial, hδ]
  -- Both parts of `a_δ · D(α) f`, expanded in alternants.
  have hsecond : TauCeti.alternant (Fin N) R (fun j ↦ j) *
        (α • ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2) (∑ i ∈ s, monomial (d i) (c i))) =
      ∑ i ∈ s, (c i * (α * ∑ j, ((d i j).choose 2 : R))) •
        TauCeti.alternant (Fin N) R fun j ↦ j + d i j := by
    rw [h₂, mul_smul_comm, mul_comm, sum_monomial_mul_alternant s d _ hsymm, smul_sum]
    simp only [smul_smul, mul_left_comm α]
  have hfirst : ∑ j, X j * pderiv j (TauCeti.alternant (Fin N) R fun j ↦ j) *
        (X j * pderiv j (∑ i ∈ s, monomial (d i) (c i))) =
      ∑ i ∈ s, (c i * ∑ j : Fin N, (j * d i j : R)) •
        TauCeti.alternant (Fin N) R fun j ↦ j + d i j := by
    rw [halt, ← antisymmetrization_sum_X_mul_pderiv_mul_of_isSymmetric hf, h₁, map_sum]
    simp only [antisymmetrization_monomial, hδd, smul_eq_C_mul]
  rw [laplaceBeltrami_apply, mul_add, alternant_mul_sum_sum_demazure hf, hsecond, hfirst]
  simp only [← sum_add_distrib, ← add_smul, ← mul_add]

/-- **The alternant form of the Laplace–Beltrami operator at `α = 1`**: for a symmetric polynomial
`f`, `a_δ · D(1) f = H (a_δ f) - (∑ⱼ (j choose 2)) a_δ f`, where `H = ∑ⱼ xⱼ² ∂ⱼ^(2)` multiplies each
alternant `a_β` by `∑ⱼ (βⱼ choose 2)` (`TauCeti.sum_X_pow_mul_hasseDeriv_single_alternant`)
and `a_δ` is the Vandermonde alternant of the exponents `δ = (0, 1, …, N - 1)`. So multiplication by
`a_δ` intertwines `D(1)` on symmetric polynomials with `H - ∑ⱼ (j choose 2)`, which acts diagonally
on the alternants. -/
theorem alternant_mul_laplaceBeltrami_one_apply {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    TauCeti.alternant (Fin N) R (fun j ↦ j) * laplaceBeltrami 1 f =
      ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2)
          (TauCeti.alternant (Fin N) R (fun j ↦ j) * f) -
        (∑ j : Fin N, (j : ℕ).choose 2) • (TauCeti.alternant (Fin N) R (fun j ↦ j) * f) := by
  have hs := f.as_sum
  have hf' : (∑ d ∈ f.support, monomial d (f.coeff d)).IsSymmetric := hs ▸ hf
  have hmul : TauCeti.alternant (Fin N) R (fun j ↦ j) * f =
      ∑ d ∈ f.support, f.coeff d • TauCeti.alternant (Fin N) R fun j ↦ j + d j := by
    rw [mul_comm, ← sum_monomial_mul_alternant _ _ _ hf', ← hs]
  -- `H` multiplies each alternant `a_{δ + d}` by `∑ⱼ (j + dⱼ choose 2)`.
  have hH : ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2)
        (∑ d ∈ f.support, f.coeff d • TauCeti.alternant (Fin N) R fun j ↦ j + d j) =
      ∑ d ∈ f.support, (f.coeff d * ∑ j : Fin N, (((j : ℕ) + d j).choose 2 : R)) •
        TauCeti.alternant (Fin N) R fun j ↦ j + d j := by
    simp only [map_sum, LinearMap.map_smul, mul_sum, mul_smul_comm]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [← smul_sum, sum_X_pow_mul_hasseDeriv_single_alternant, ← mul_sum, ← Nat.cast_sum, mul_smul,
      Nat.cast_smul_eq_nsmul]
  rw [hmul, hH, smul_sum, ← sum_sub_distrib]
  conv_lhs => rw [hs]
  rw [alternant_mul_laplaceBeltrami_sum_monomial 1 f.support (fun d ↦ d) (fun d ↦ f.coeff d) hf']
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, ← sub_smul]
  congr 1
  push_cast [Nat.add_choose_two, sum_add_distrib]
  ring

/-- **The alternant form of the Laplace–Beltrami operator at `α = 1`, for the descending staircase**
`δ' = (N - 1, …, 1, 0)`: for a symmetric polynomial `f`,
`a_δ' · D(1) f = H (a_δ' f) - (∑ⱼ (δ'ⱼ choose 2)) a_δ' f`, where `H = ∑ⱼ xⱼ² ∂ⱼ^(2)`. This is
`TauCeti.Jack.alternant_mul_laplaceBeltrami_one_apply` up to the sign relating `a_δ'` to `a_δ`. -/
theorem alternant_rev_mul_laplaceBeltrami_one_apply {f : MvPolynomial (Fin N) R}
    (hf : f.IsSymmetric) :
    TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * laplaceBeltrami 1 f =
      ∑ j, X j ^ 2 * hasseDeriv (Finsupp.single j 2)
          (TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * f) -
        (∑ j : Fin N, (Fin.rev j : ℕ).choose 2) •
          (TauCeti.alternant (Fin N) R (fun j ↦ (Fin.rev j : ℕ)) * f) := by
  have hδ : ∑ j : Fin N, (Fin.rev j : ℕ).choose 2 = ∑ j : Fin N, (j : ℕ).choose 2 :=
    Equiv.sum_comp Fin.revPerm fun j ↦ (j : ℕ).choose 2
  rw [hδ, TauCeti.alternant_rev_fin_val_eq_sign_smul, smul_mul_assoc, smul_mul_assoc,
    alternant_mul_laplaceBeltrami_one_apply hf]
  simp only [Units.smul_def, map_zsmul, mul_smul_comm, smul_sum, smul_sub,
    smul_comm _ (∑ j : Fin N, (j : ℕ).choose 2)]

end TauCeti.Jack

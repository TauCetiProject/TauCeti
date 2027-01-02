/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin.SplitAt
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Alternants

For a finite alphabet `σ` and an exponent vector `α : σ → ℕ`, the **alternant**

`a_α = det (X_i ^ α_j)_{i, j ∈ σ}`

is the determinant of the matrix whose row `i` records the powers of the variable `X_i` and whose
column `j` records a single exponent `α_j`.  It is the antisymmetric counterpart of a monomial
symmetric polynomial: expanding the determinant, `a_α` is the signed sum of the monomials
`∏ᵢ X_{τ i} ^ α_i` over the permutations `τ` of `σ`.

Alternants are the numerators of Jacobi's bialternant formula `s_λ = a_{λ+δ} / a_δ` for the Schur
polynomials, and the carriers of Frobenius's formula for the characters of the symmetric group,
`p_ν · a_δ = ∑_λ χ^λ(ν) · a_{λ+δ}`.  The identity that makes the latter compute is the
multiplication rule for power sums proved here,

`p_r · a_α = ∑_j a_{α + r e_j}`,

`TauCeti.psum_mul_alternant`: multiplying by a power sum raises one exponent at a time.  Rewriting
each `a_{α + r e_j}` in terms of a strictly decreasing exponent vector — it vanishes when an
exponent repeats (`TauCeti.alternant_eq_zero_of_not_injective`) and otherwise changes by the sign
of the sorting permutation (`TauCeti.alternant_comp_perm`) — is the move of one bead on the abacus
of beta-numbers, which is how the Murnaghan-Nakayama rule arises from it.

The companion rule for elementary symmetric polynomials,

`e_r · a_α = ∑_{|T| = r} a_{α + 1_T}`,

`TauCeti.esymm_mul_alternant`, raises `r` *distinct* exponents by one each instead.  On beta-numbers
that adds a vertical strip, and since the shifted exponents stay in their original order, no sorting
sign appears: that is the dual Pieri rule.

## Main definitions

* `TauCeti.alternant σ R α`: the alternant `det (X_i ^ α_j)` in `MvPolynomial σ R`.

## Main statements

* `TauCeti.eval_alternant`: the value of `a_α` at `x` is `det (x_i ^ α_j)`.
* `TauCeti.alternant_eq_sum`: the Leibniz expansion of the alternant as a signed sum of monomials,
  and `TauCeti.coeff_alternant` with `TauCeti.coeff_alternant_of_injective` its coefficients.
* `TauCeti.sum_X_pow_mul_hasseDeriv_single_alternant`: the operator `∑ⱼ xⱼᵏ ∂ⱼ^(k)` of Hasse
  derivatives multiplies `a_β` by `∑ⱼ (βⱼ choose k)`.
* `TauCeti.alternant_ne_zero_of_injective`: an alternant of pairwise distinct exponents is
  nonzero.
* `TauCeti.det_X_pow_ne_zero`: the determinant of powers of variables is nonzero when the
  exponents are distinct by row and the variables are distinct by column.
* `TauCeti.isHomogeneous_alternant`: `a_α` is homogeneous of degree `∑ i, α i`.
* `TauCeti.rename_alternant`: `a_α` is antisymmetric, permuting the variables by `e` multiplying
  it by `sign e`.
* `TauCeti.alternant_comp_perm` and `TauCeti.alternant_eq_zero_of_not_injective`: permuting the
  exponents multiplies `a_α` by the sign, and a repeated exponent kills it.
* `TauCeti.alternant_add_const`: shifting every exponent by `c` multiplies `a_α` by
  `(∏ i, X i) ^ c`.
* `TauCeti.alternant_fin_val_eq_vandermonde`: for the exponents `0, 1, …, n - 1` the alternant
  is the Vandermonde product `∏_{i < j} (X_j - X_i)`.
* `TauCeti.aeval_snoc_zero_alternant_fin_val`: setting the last of `n + 1` variables to `0` turns
  the alternant of `0, 1, …, n` into `(-1) ^ n ∏ i, X i` times the alternant of `0, 1, …, n - 1`.
* `TauCeti.aeval_snoc_zero_alternant_add_rev`: restricting a staircase-shifted alternant
  removes the last exponent and contributes a product of variables if that exponent is zero,
  and gives zero otherwise.
* `TauCeti.rescale_last_alternant_rev_fin_val`: rescaling the last of `n + 1` variables by `t` turns
  the alternant of `n, …, 1, 0` into the one of `n - 1, …, 1, 0` in the first `n` variables times
  `∏_{i < n} (X_i - t X_n)`.
* `TauCeti.rename_equiv_alternant` and `TauCeti.alternant_card_lt_eq_prod`: renaming along a
  bijection of alphabets, and the Vandermonde product for an arbitrary injective order `l`: the
  alternant of the exponents `#{b | l b < l a}` is `∏ (X a - X b)` over the pairs `l b < l a`.
* `TauCeti.sum_sign_smul_prod_X_pow_eq_prod_rename_alternant` and
  `TauCeti.sum_sign_smul_prod_X_pow_card_lt_eq_prod`: the signed sum over the permutations
  preserving the fibers of a map `f` is the product of the alternants of the fibers, and so, for
  the exponents `#{b | f b = f a ∧ l b < l a}`, the Vandermonde product within the fibers.
* `TauCeti.aeval_pow_alternant`: at the geometric progression `1, q, …, q ^ (n - 1)` the
  alternant `a_α` is the Vandermonde product `∏_{i < j < n} (q ^ α_j - q ^ α_i)`.
* `TauCeti.sum_sign_smul_prod_pow_eq_prod_det` and `TauCeti.sum_sign_smul_prod_pow_card_lt_eq_prod`:
  the same identities evaluated at a point `x : σ → R`.
* `MvPolynomial.rename_vandermonde` and `MvPolynomial.vandermonde_ne_zero`: the Vandermonde
  product is antisymmetric, and nonzero over a nontrivial ring.
* `MvPolynomial.isHomogeneous_vandermonde`: the Vandermonde product is homogeneous of degree
  `n (n - 1) / 2`.
* `MvPolynomial.X_sub_X_dvd_vandermonde`: the difference of two distinct variables divides the
  Vandermonde product.
* `TauCeti.prodVandermonde`: the product of the Vandermonde polynomials of the label fibres.
* `TauCeti.psum_mul_alternant`: the power-sum multiplication rule `p_r · a_α = ∑_j a_{α + r e_j}`.
* `TauCeti.psum_mul_alternant_eq_sum_filter`: for `r > 0`, only the exponent moves onto a free
  position contribute to `p_r · a_α`.
* `TauCeti.hsymm_mul_alternant`: the complete-homogeneous multiplication rule
  `h_r · a_α = ∑_{|γ| = r} a_{α + γ}`.
* `TauCeti.sum_monomial_mul_alternant`: the multiplication rule for a symmetric polynomial
  `f = ∑_i c_i x^{d_i}`, `f · a_α = ∑_i c_i · a_{α + d_i}`.
* `TauCeti.esymm_mul_alternant`: the elementary-symmetric multiplication rule
  `e_r · a_α = ∑_{|T| = r} a_{α + 1_T}`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 3 (alternants and the bialternant formula) and Section 7 (the characters of the
  symmetric groups).
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Sections 7.15 (the classical definition of
  Schur functions and the Pieri rules) and 7.17 (the Murnaghan-Nakayama rule).
-/

public section

namespace TauCeti

open MvPolynomial Equiv Finset

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

/-- The **alternant** `a_α = det (X_i ^ α_j)` of an exponent vector `α : σ → ℕ`: the determinant of
the matrix whose entry in row `i` and column `j` is the variable `X_i` raised to the exponent
`α_j`. -/
noncomputable def alternant (α : σ → ℕ) : MvPolynomial σ R :=
  (Matrix.of fun i j => (X i : MvPolynomial σ R) ^ α j).det

variable {σ R}

/-- The alternant `a_α` is the determinant of the matrix whose `(i, j)` entry is `X i ^ α j`. -/
theorem alternant_def (α : σ → ℕ) :
    alternant σ R α = (Matrix.of fun i j => (X i : MvPolynomial σ R) ^ α j).det :=
  (rfl)

/-- Evaluating the alternant `a_α` at `x` gives the determinant `det (x i ^ α j)`. -/
theorem eval_alternant (x : σ → R) (α : σ → ℕ) :
    eval x (alternant σ R α) = (Matrix.of fun i j => x i ^ α j).det := by
  rw [alternant_def, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Changing coefficients commutes with forming an alternant. -/
@[simp]
theorem map_alternant (α : σ → ℕ) {S : Type*} [CommRing S] (f : R →+* S) :
    map f (alternant σ R α) = alternant σ S α := by
  rw [alternant_def, RingHom.map_det, alternant_def]
  congr 1
  ext i j
  simp

/-- **The Leibniz expansion of an alternant**: `a_α` is the signed sum, over the permutations `τ`
of the alphabet, of the monomials `∏ᵢ X_{τ i} ^ α_i`. -/
theorem alternant_eq_sum (α : σ → ℕ) :
    alternant σ R α = ∑ τ : Perm σ, Perm.sign τ • ∏ i, (X (τ i) : MvPolynomial σ R) ^ α i := by
  simp only [alternant_def, Matrix.det_apply, Matrix.of_apply]

/-- The operator `∑ⱼ xⱼᵏ ∂ⱼ^(k)`, where `∂ⱼ^(k)` is the `k`-th Hasse derivative in `xⱼ`, multiplies
the alternant `a_β` by `∑ⱼ (βⱼ choose k)`. It multiplies each monomial `xᵃ` by `∑ⱼ (aⱼ choose k)`,
which does not change when the exponents are permuted. -/
theorem sum_X_pow_mul_hasseDeriv_single_alternant (k : ℕ) (β : σ → ℕ) :
    ∑ j, X j ^ k * hasseDeriv (Finsupp.single j k) (alternant σ R β) =
      (∑ j, (β j).choose k) • alternant σ R β := by
  have hm (τ : Perm σ) : ∏ i, (X (τ i) : MvPolynomial σ R) ^ β i =
      monomial (Finsupp.equivFunOnFinite.symm (β ∘ τ.symm)) 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
      ← Equiv.prod_comp τ (fun j ↦ X j ^ _)]
    simp
  have hc (τ : Perm σ) : ∑ j, (β (τ.symm j)).choose k = ∑ j, (β j).choose k :=
    Equiv.sum_comp τ.symm fun j ↦ (β j).choose k
  simp only [alternant_eq_sum, hm, map_sum, mul_sum, smul_sum, Units.smul_def,
    LinearMap.map_smul_of_tower, mul_smul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [X_pow_mul_hasseDeriv_single_monomial, Finsupp.equivFunOnFinite_symm_apply_apply,
    Function.comp_apply]
  rw [← hc τ, sum_smul]
  exact sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- The coefficient of the monomial `x^d` in the alternant `a_α` is the signed count of the
permutations `τ` that carry `d` to `α`, in the sense that `d (τ i) = α i` for every `i`. -/
theorem coeff_alternant (α : σ → ℕ) (d : σ →₀ ℕ) :
    (alternant σ R α).coeff d =
      ∑ τ ∈ univ.filter (fun τ : Perm σ => ⇑d ∘ ⇑τ = α), ((Perm.sign τ : ℤ) : R) := by
  rw [alternant_eq_sum, coeff_sum, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  have hprod : ∏ i, (X (τ i) : MvPolynomial σ R) ^ α i = ∏ k, (X k) ^ α (τ.symm k) := by
    rw [← Equiv.prod_comp τ fun k => (X k : MvPolynomial σ R) ^ α (τ.symm k)]
    simp
  have hiff : d = Finsupp.indicator (univ : Finset σ) (fun k _ => α (τ.symm k)) ↔
      ⇑d ∘ ⇑τ = α := by
    constructor
    · rintro rfl
      funext i
      simp
    · intro h
      ext k
      simp [← h]
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial σ R), coeff_C_mul,
    hprod, coeff_prod_X_pow]
  by_cases h : ⇑d ∘ ⇑τ = α <;> simp [hiff, h]

/-- For an alternant of pairwise distinct exponents, the coefficient of the monomial
`∏ᵢ X_i ^ α (τ i)` is the sign of `τ`. -/
theorem coeff_alternant_of_injective {α : σ → ℕ} (hα : Function.Injective α) (τ : Perm σ) :
    (alternant σ R α).coeff (Finsupp.equivFunOnFinite.symm (α ∘ τ)) =
      ((Perm.sign τ : ℤ) : R) := by
  rw [coeff_alternant, sum_eq_single τ⁻¹]
  · simp
  · intro ρ hρ hne
    have hρ' : (α ∘ τ) ∘ ρ = α := by simpa using (mem_filter.1 hρ).2
    refine absurd ?_ hne
    ext i
    have hi : τ (ρ i) = i := hα (congrFun hρ' i)
    exact Perm.eq_inv_iff_eq.2 hi
  · intro h
    refine absurd (mem_filter.2 ⟨mem_univ _, ?_⟩) h
    funext i
    simp

/-- **An alternant of pairwise distinct exponents is nonzero**: the monomial `∏ᵢ X_i ^ α i`
occurs in it with coefficient `1`. -/
theorem alternant_ne_zero_of_injective [Nontrivial R] {α : σ → ℕ} (hα : Function.Injective α) :
    alternant σ R α ≠ 0 := by
  intro h
  have := coeff_alternant_of_injective (R := R) hα 1
  simp [h] at this

/-- The determinant of a matrix of powers of variables, with distinct exponents in distinct
rows and distinct variables in distinct columns, is nonzero: it specializes to an
alternant. -/
theorem det_X_pow_ne_zero {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    [Nontrivial A] (v : ι → ι → σ) (hv : ∀ u u' b b', v u b = v u' b' → b = b')
    (e : ι → ℕ) (he : Function.Injective e) :
    (Matrix.of fun u b ↦ (X (v u b) : MvPolynomial σ A) ^ e u).det ≠ 0 := by
  classical
  let φ : MvPolynomial σ A →ₐ[A] MvPolynomial ι A :=
    aeval fun s ↦ if h : ∃ b u, v u b = s then X h.choose else 0
  have hφ (u b : ι) : φ (X (v u b)) = X b := by
    have h : ∃ b' u', v u' b' = v u b := ⟨b, u, rfl⟩
    simpa [φ, h] using congrArg (X (R := A)) (hv _ _ _ _ h.choose_spec.choose_spec)
  refine fun h_zero ↦ alternant_ne_zero_of_injective (R := A) he ?_
  rw [alternant_def, ← Matrix.det_transpose, ← map_zero φ, ← h_zero, AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun b u ↦ by simp [hφ])

/-- An alternant is homogeneous of degree the total of its exponents. -/
theorem isHomogeneous_alternant (α : σ → ℕ) :
    (alternant σ R α).IsHomogeneous (∑ i, α i) := by
  rw [alternant_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : R →+* MvPolynomial σ R)]
  exact (IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow (τ i) (α i)).C_mul _

/-- **Alternants are antisymmetric**: renaming the variables along a permutation `e` multiplies
an alternant by the sign of `e`. -/
@[simp]
theorem rename_alternant (e : Perm σ) (α : σ → ℕ) :
    rename e (alternant σ R α) = Perm.sign e • alternant σ R α := by
  rw [alternant_def, AlgHom.map_det, Units.smul_def, zsmul_eq_mul,
    ← Matrix.det_permute]
  congr 1
  ext i j
  simp

/-- Permuting the exponents of an alternant multiplies it by the sign of the permutation. -/
@[simp]
theorem alternant_comp_perm (e : Perm σ) (α : σ → ℕ) :
    alternant σ R (α ∘ e) = Perm.sign e • alternant σ R α := by
  rw [alternant_def, alternant_def, Units.smul_def, zsmul_eq_mul, ← Matrix.det_permute']
  congr 1

/-- An alternant with a repeated exponent vanishes. -/
theorem alternant_eq_zero_of_not_injective {α : σ → ℕ} (hα : ¬ Function.Injective α) :
    alternant σ R α = 0 := by
  simp only [Function.Injective, not_forall] at hα
  obtain ⟨i, j, hij, hne⟩ := hα
  exact Matrix.det_zero_of_column_eq hne fun k => by simp [hij]

/-- Raising every exponent of an alternant by `c` multiplies it by `(∏ i, X i) ^ c`. -/
theorem alternant_add_const (α : σ → ℕ) (c : ℕ) :
    alternant σ R (fun j => α j + c) = (∏ i, (X i : MvPolynomial σ R)) ^ c * alternant σ R α := by
  have hmat : (Matrix.of fun i j => (X i : MvPolynomial σ R) ^ (α j + c)) =
      Matrix.diagonal (fun i => (X i : MvPolynomial σ R) ^ c) *
        Matrix.of fun i j => (X i : MvPolynomial σ R) ^ α j := by
    ext i j
    simp [Matrix.diagonal_mul, pow_add, mul_comm]
  rw [alternant_def, alternant_def, hmat, Matrix.det_mul, Matrix.det_diagonal, prod_pow]

/-- **The Vandermonde alternant**: for the exponents `0, 1, …, n - 1` the alternant is the
Vandermonde product `∏_{i < j} (X_j - X_i)`. -/
theorem alternant_fin_val_eq_vandermonde (n : ℕ) :
    alternant (Fin n) R (fun j => (j : ℕ)) = ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) :=
  Matrix.det_vandermonde (X : Fin n → MvPolynomial (Fin n) R)

/-- **Restriction of the Vandermonde alternant**: setting the last of `n + 1` variables to `0`
turns the alternant of the exponents `0, 1, …, n` into `(-1) ^ n ∏ i, X i` times the alternant of
the exponents `0, 1, …, n - 1`. -/
@[simp]
theorem aeval_snoc_zero_alternant_fin_val (n : ℕ) :
    aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) 0)
        (alternant (Fin (n + 1)) R fun j => (j : ℕ)) =
      (-1) ^ n * (∏ i, X i) * alternant (Fin n) R fun j => (j : ℕ) := by
  simp only [alternant_fin_val_eq_vandermonde, map_prod, map_sub, aeval_X]
  rw [prod_prod_Ioi_snoc fun a b => b - a]
  simp [prod_neg, mul_comm]

/-- Restricting the alternant with exponents `a + δ` to the first `N` variables.
The surviving staircase exceeds the smaller staircase by one in each position. -/
theorem aeval_snoc_zero_alternant_add_rev {R : Type*} [CommRing R] {N : ℕ}
    (a : Fin (N + 1) → ℕ) :
    aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0)
        (alternant (Fin (N + 1)) R fun i ↦ a i + i.rev.val) =
      (0 : MvPolynomial (Fin N) R) ^ a (Fin.last N) * ((∏ i, X i) *
        alternant (Fin N) R fun i ↦ a i.castSucc + i.rev.val) := by
  rw [← aeval_map_algebraMap (MvPolynomial (Fin N) R), map_alternant, aeval_eq_eval,
    eval_alternant, Matrix.det_eq_mul_det_submatrix_castSucc_of_row]
  · simp only [Matrix.of_apply, Fin.snoc_last, Fin.rev_last, Fin.val_zero, add_zero]
    congr 1
    rw [← pow_one (∏ i : Fin N, (X i : MvPolynomial (Fin N) R)), ← alternant_add_const,
      alternant_def]
    exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.snoc_castSucc, Fin.rev_castSucc,
        Fin.val_succ, add_assoc])
  · intro j hj
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    simp only [Matrix.of_apply, Fin.snoc_last, Fin.rev_castSucc, Fin.val_succ, ← add_assoc,
      pow_succ, mul_zero]

/-- Renaming the variables along a bijection `e` of alphabets turns the alternant of `α` into
the alternant of `α ∘ e.symm`. -/
@[simp]
theorem rename_equiv_alternant {τ : Type*} [Fintype τ] [DecidableEq τ] (e : τ ≃ σ)
    (α : τ → ℕ) : rename e (alternant τ R α) = alternant σ R (α ∘ e.symm) := by
  rw [alternant_def, alternant_def, AlgHom.map_det, ← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp

/-- **The Vandermonde alternant for an arbitrary order.** Let `l` be an injective map of the
alphabet into a linear order, and `δ a` the number of letters `b` with `l b < l a`. Then the
alternant `a_δ` is the product of `X a - X b` over the pairs with `l b < l a`. -/
theorem alternant_card_lt_eq_prod {β : Type*} [LinearOrder β] {l : σ → β}
    (hl : Function.Injective l) :
    alternant σ R (fun a => #{b | l b < l a}) =
      ∏ a, ∏ b ∈ ({b | l b < l a} : Finset σ), (X a - X b) := by
  let _ : LinearOrder σ := LinearOrder.lift' l hl
  -- In the order pulled back along `l`, `x < y` means `l x < l y` by definition of
  -- `LinearOrder.lift'`.
  have hlt (x y : σ) : x < y ↔ l x < l y := Iff.rfl
  let g : Fin (Fintype.card σ) ≃o σ := Fintype.orderIsoFinOfCardEq σ rfl
  -- The letters below `a` are the images under `g` of the numbers below `g.symm a`.
  have hfilter (a : σ) :
      ({b | l b < l a} : Finset σ) = (Finset.Iio (g.symm a)).map g.toEquiv.toEmbedding := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio]
    constructor
    · intro hb
      exact ⟨g.symm b, g.symm.lt_iff_lt.2 ((hlt b a).2 hb), by simp⟩
    · rintro ⟨i, hi, rfl⟩
      have := g.lt_iff_lt.2 hi
      rw [OrderIso.apply_symm_apply] at this
      exact (hlt _ _).1 this
  have hδ : (fun a => #{b | l b < l a}) = (fun i : Fin (Fintype.card σ) => (i : ℕ)) ∘
      g.toEquiv.symm := by
    funext a
    -- The count is `#(Iio (g.symm a)) = g.symm a` in `Fin (card σ)`.
    simp [hfilter]
  rw [hδ, ← rename_equiv_alternant, alternant_fin_val_eq_vandermonde]
  simp only [map_prod, map_sub, rename_X]
  rw [Finset.prod_comm' (t' := univ) (s' := fun j => Finset.Iio j) (by simp [and_comm]),
    ← g.toEquiv.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hfilter, Finset.prod_map]
  simp

/-- **Signed sums over the permutations preserving the fibers of a map.** For `f` on the alphabet
and exponents `e`, the signed sum of the monomials `∏ a, X (w a) ^ e a` over the permutations `w`
preserving the fibers of `f` (`TauCeti.fiberSubgroup f`) is the product, over the values `k` of
`f`, of the alternants of the fibers `{a // f a = k}` with the exponents `e`, renamed into `σ`. -/
theorem sum_sign_smul_prod_X_pow_eq_prod_rename_alternant {ι : Type*} [DecidableEq ι]
    (f : σ → ι) (e : σ → ℕ) :
    ∑ w ∈ ({w | ∀ a, f (w a) = f a} : Finset (Perm σ)),
        Perm.sign w • ∏ a, (X (w a) : MvPolynomial σ R) ^ e a =
      ∏ k ∈ univ.image f, rename Subtype.val (alternant {a // f a = k} R (e ∘ Subtype.val)) := by
  let M : Matrix σ σ (MvPolynomial σ R) := Matrix.of fun i j ↦ if f i = f j then X i ^ e j else 0
  -- In the Leibniz expansion of `det M`, only the permutations preserving the fibers contribute.
  have h_det : M.det = ∑ w ∈ ({w | ∀ a, f (w a) = f a} : Finset (Perm σ)),
      Perm.sign w • ∏ a, (X (w a) : MvPolynomial σ R) ^ e a := by
    rw [Matrix.det_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hw
    · simp [M, hw]
    · obtain ⟨a, ha⟩ := not_forall.1 hw
      rw [Finset.prod_eq_zero (mem_univ a) (by simp [M, ha]), smul_zero]
  -- For any linear order on `ι`, `M` is block triangular for `f`, with the fiber alternants as
  -- its blocks.
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hM : M.BlockTriangular f := fun i j h ↦ by simp [M, h.ne']
  rw [← h_det, hM.det]
  refine Finset.prod_congr (by congr) fun k _ ↦ ?_
  rw [alternant_def, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp [M, Matrix.toSquareBlock, i.property, j.property]

/-- **The Vandermonde alternant within the fibers of a map.** Let `f` be a map on the alphabet,
`l` be a map into a linear order that is injective on each fiber of `f`, and `δ a` the number of
letters `b` in the fiber of `a` with `l b < l a`. Then the signed sum of the monomials
`∏ a, X (w a) ^ δ a` over the permutations `w` preserving the fibers of `f`
(`TauCeti.fiberSubgroup f`) is the product of `X a - X b` over the pairs in a common fiber with
`l b < l a`. -/
theorem sum_sign_smul_prod_X_pow_card_lt_eq_prod {ι β : Type*} [DecidableEq ι] [LinearOrder β]
    (f : σ → ι) {l : σ → β} (hl : ∀ a b, f a = f b → l a = l b → a = b) :
    ∑ w ∈ ({w | ∀ a, f (w a) = f a} : Finset (Perm σ)),
        Perm.sign w • ∏ a, (X (w a) : MvPolynomial σ R) ^ #{b | f b = f a ∧ l b < l a} =
      ∏ a, ∏ b ∈ ({b | f b = f a ∧ l b < l a} : Finset σ), (X a - X b) := by
  rw [sum_sign_smul_prod_X_pow_eq_prod_rename_alternant, ← Finset.prod_fiberwise_of_maps_to
    (t := univ.image f) (g := f) (fun a _ ↦ mem_image_of_mem f (mem_univ a))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  -- The letters of the fiber of `a` below `a` correspond to those of the subtype of the fiber.
  have h_map (a : {a // f a = k}) :
      ({b | l b < l a} : Finset {a // f a = k}).map (Function.Embedding.subtype _) =
        ({b | f b = f a ∧ l b < l a} : Finset σ) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
      a.property, exists_prop]
  have hδ : (fun a ↦ #{b | f b = f a ∧ l b < l a}) ∘ Subtype.val =
      fun a : {a // f a = k} ↦ #({b | l b < l a} : Finset {a // f a = k}) := by
    funext a
    rw [Function.comp_apply, ← h_map, Finset.card_map]
  -- On each fiber, the alternant is the Vandermonde product of `alternant_card_lt_eq_prod`.
  have h_fiber := alternant_card_lt_eq_prod (σ := {a // f a = k}) (R := R) (l := fun a ↦ l a.val)
    fun a b h ↦ Subtype.ext (hl a b (a.property.trans b.property.symm) h)
  rw [hδ, h_fiber]
  simp only [map_prod, map_sub, rename_X]
  rw [Finset.prod_subtype (p := fun a ↦ f a = k) ({a | f a = k} : Finset σ) (fun a ↦ by simp)
    fun i ↦ ∏ b ∈ ({b | f b = f i ∧ l b < l i} : Finset σ), (X i - X b)]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [← h_map, Finset.prod_map, Function.Embedding.coe_subtype]

/-- **The fiber factorization at a point.** For any `x : σ → R`, the signed sum over the
permutations preserving the fibers of `f` of `∏ a, x (w a) ^ e a` is the product over the fibers
of `f` of the determinants `det (x i ^ e j)` of the fibers. -/
theorem sum_sign_smul_prod_pow_eq_prod_det {ι : Type*} [DecidableEq ι] (f : σ → ι) (e : σ → ℕ)
    (x : σ → R) :
    ∑ w ∈ ({w | ∀ a, f (w a) = f a} : Finset (Perm σ)), Perm.sign w • ∏ a, x (w a) ^ e a =
      ∏ k ∈ univ.image f, (Matrix.of fun i j : {a // f a = k} ↦ x i ^ e j).det := by
  simpa only [map_sum, Units.smul_def, map_zsmul, map_prod, map_pow, eval_X, eval_rename,
    eval_alternant, Function.comp_apply] using
    congrArg (eval x) (sum_sign_smul_prod_X_pow_eq_prod_rename_alternant (R := R) f e)

/-- **The denominator formula within the fibers at a point.** For `l` injective on each fiber of
`f` and `x : σ → R`, the signed sum over the permutations preserving the fibers of
`∏ a, x (w a) ^ #{b | f b = f a ∧ l b < l a}` is `∏ (x a - x b)` over the pairs in a common fiber
with `l b < l a`. -/
theorem sum_sign_smul_prod_pow_card_lt_eq_prod {ι β : Type*} [DecidableEq ι] [LinearOrder β]
    (f : σ → ι) {l : σ → β} (hl : ∀ a b, f a = f b → l a = l b → a = b) (x : σ → R) :
    ∑ w ∈ ({w | ∀ a, f (w a) = f a} : Finset (Perm σ)),
        Perm.sign w • ∏ a, x (w a) ^ #{b | f b = f a ∧ l b < l a} =
      ∏ a, ∏ b ∈ ({b | f b = f a ∧ l b < l a} : Finset σ), (x a - x b) := by
  simpa only [map_sum, Units.smul_def, map_zsmul, map_prod, map_pow, map_sub, eval_X] using
    congrArg (eval x) (sum_sign_smul_prod_X_pow_card_lt_eq_prod (R := R) f hl)

/-- **Reversing the variables** carries the alternant with exponents `j + d j`, on the increasing
staircase, to the one with exponents `d (N - 1 - i) + (N - 1 - i)`, on the decreasing staircase, up
to the sign of the reversal. -/
theorem alternant_val_add_eq_sign_smul {N : ℕ} (d : Fin N → ℕ) :
    alternant (Fin N) R (fun j ↦ j + d j) = Perm.sign (Fin.revPerm (n := N)) •
      alternant (Fin N) R (fun i ↦ d (Fin.rev i) + (N - 1 - i)) := by
  rw [← alternant_comp_perm]
  congr 1
  funext j
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  omega

/-- Reversing the staircase exponents multiplies the ascending alternant by the reversal's sign.
This is the case `d = 0` of `TauCeti.alternant_val_add_eq_sign_smul`. -/
theorem alternant_rev_fin_val_eq_sign_smul (n : ℕ) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) =
      Perm.sign (Fin.revPerm : Perm (Fin n)) • alternant (Fin n) R (fun i => i.val) := by
  have h := alternant_val_add_eq_sign_smul (R := R) (0 : Fin n → ℕ)
  simp only [Pi.zero_apply, add_zero, zero_add] at h
  rw [h, smul_smul, Int.units_mul_self, one_smul]
  congr 1
  funext i
  simp only [Fin.val_rev]
  omega

/-- The descending-staircase alternant is the Vandermonde product with differences
`X i - X j` for `i < j`. -/
theorem alternant_rev_fin_val_eq_vandermonde (n : ℕ) :
    alternant (Fin n) R (fun i => (Fin.rev i).val) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - X j) := by
  have he : alternant (Fin n) R (fun i => (Fin.rev i).val) =
      rename Fin.revPerm (alternant (Fin n) R (fun i => i.val)) := by
    rw [alternant_rev_fin_val_eq_sign_smul, rename_alternant]
  rw [he, alternant_fin_val_eq_vandermonde]
  simp only [map_prod, map_sub, rename_X, Fin.revPerm_apply]
  rw [← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp),
    ← prod_finset_product' {q : Fin n × Fin n | q.1 < q.2} univ Ioi (by simp)]
  refine prod_bij (fun x _ => (x.2.rev, x.1.rev)) ?_ ?_ ?_ ?_
  · intro x hx
    simpa using (mem_filter.mp hx).2
  · intro x _ y _ hxy
    simpa [Prod.ext_iff, and_comm] using hxy
  · intro x hx
    exact ⟨(x.2.rev, x.1.rev), by simpa using hx, by simp⟩
  · intro x _
    rfl

/-- **Rescaling the last variable of the Vandermonde alternant**: rescaling the last of `n + 1`
variables by `t` turns the alternant of the descending staircase `n, …, 1, 0` into the alternant of
`n - 1, …, 1, 0` in the first `n` variables times `∏_{i < n} (X_i - t X_n)`. -/
theorem rescale_last_alternant_rev_fin_val (t : R) (n : ℕ) :
    rescale (fun k ↦ if k = Fin.last n then t else 1)
        (alternant (Fin (n + 1)) R fun i ↦ (Fin.rev i).val) =
      rename Fin.castSucc (alternant (Fin n) R fun i ↦ (Fin.rev i).val) *
        ∏ i : Fin n, (X i.castSucc - C t * X (Fin.last n)) := by
  simp only [alternant_rev_fin_val_eq_vandermonde, Fin.prod_univ_castSucc, Fin.prod_Ioi_castSucc,
    ← Fin.top_eq_last, Ioi_top, prod_empty]
  simp [Fin.top_eq_last, prod_mul_distrib, mul_comm]

/-- **An alternant at a geometric progression.** Evaluating `a_α` at `1, q, …, q ^ (n - 1)`, in any
`R`-algebra, gives the determinant `det ((q ^ α_j) ^ i)`, the transposed Vandermonde determinant of
the powers `q ^ α_j`: `a_α(1, q, …, q ^ (n - 1)) = ∏_{i < j < n} (q ^ α_j - q ^ α_i)`. -/
theorem aeval_pow_alternant {n : ℕ} {A : Type*} [CommRing A] [Algebra R A] (q : A)
    (α : ℕ → ℕ) :
    aeval (fun i : Fin n => q ^ (i : ℕ)) (alternant (Fin n) R fun j => α j) =
      ∏ i ∈ range n, ∏ j ∈ Ico (i + 1) n, (q ^ α j - q ^ α i) := by
  rw [← aeval_map_algebraMap A, map_alternant, aeval_eq_eval, eval_alternant,
    ← Matrix.det_transpose]
  have hmat : Matrix.transpose (Matrix.of fun i j : Fin n => (q ^ (i : ℕ)) ^ α j) =
      Matrix.vandermonde fun j : Fin n => q ^ α j := by
    ext i j
    simp [Matrix.vandermonde_apply, ← pow_mul, mul_comm]
  rw [hmat, Matrix.det_vandermonde,
    Fin.prod_prod_Ioi_eq_prod_range_prod_Ico n fun i j => q ^ α j - q ^ α i]

/-- **The power-sum multiplication rule for alternants**: multiplying `a_α` by the power sum
`p_r = ∑ᵢ X_i ^ r` gives the sum of the alternants obtained from `α` by raising a single exponent
by `r`, `p_r · a_α = ∑_j a_{α + r e_j}`. -/
theorem psum_mul_alternant (r : ℕ) (α : σ → ℕ) :
    psum σ R r * alternant σ R α =
      ∑ j, alternant σ R (Function.update α j (α j + r)) := by
  set A := Matrix.of fun i j => (X i : MvPolynomial σ R) ^ α j with hA
  have hcol : ∀ j, alternant σ R (Function.update α j (α j + r)) =
      (A.transpose.updateRow j fun i => (X i : MvPolynomial σ R) ^ r * A.transpose j i).det := by
    intro j
    rw [alternant_def, ← Matrix.det_transpose]
    congr 1
    ext k i
    rcases eq_or_ne k j with rfl | hk
    · simp [hA, pow_add, mul_comm]
    · simp [hA, Matrix.updateRow_ne hk, Function.update_of_ne hk]
  rw [sum_congr rfl fun j _ => hcol j, Matrix.sum_det_updateRow_mul_row, Matrix.det_transpose,
    psum, alternant_def]

/-- Multiplying an alternant by `p_r`, `r > 0`, only needs the exponent moves onto a free position:
a move onto an occupied position repeats an exponent, and its alternant vanishes. -/
theorem psum_mul_alternant_eq_sum_filter {r : ℕ} (hr : 0 < r) (α : σ → ℕ)
    [DecidablePred fun j => ∀ i, α i ≠ α j + r] :
    psum σ R r * alternant σ R α =
      ∑ j ∈ univ.filter fun j => ∀ i, α i ≠ α j + r,
        alternant σ R (Function.update α j (α j + r)) := by
  rw [psum_mul_alternant]
  refine (sum_filter_of_ne fun j _ hj => ?_).symm
  by_contra hcol
  simp only [not_forall, not_not] at hcol
  obtain ⟨i, hi⟩ := hcol
  have hij : i ≠ j := by
    rintro rfl
    omega
  refine hj (alternant_eq_zero_of_not_injective fun hinj => hij (hinj ?_))
  rw [Function.update_of_ne hij, Function.update_self, hi]

/-- **The complete-homogeneous multiplication rule for alternants**: multiplying `a_α` by the
complete homogeneous symmetric polynomial `h_r` gives the sum of the alternants obtained from `α` by
adding an exponent vector of total degree `r`, `h_r · a_α = ∑_{|γ| = r} a_{α + γ}`.

Unlike the power-sum rule, the shifts here are not supported at a single index, so the terms with a
repeated exponent do not account for all the cancellation: the surviving terms still have to be
sorted back into decreasing order.  That extra step is what separates the Pieri rule from the
Murnaghan-Nakayama rule. -/
theorem hsymm_mul_alternant (r : ℕ) (α : σ → ℕ) :
    hsymm σ R r * alternant σ R α =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) r,
        alternant σ R fun i => α i + γ i := by
  have hsum : ∀ (τ : Perm σ) (γ : σ → ℕ), ∑ i, γ (τ i) = ∑ i, γ i := fun τ γ =>
    Equiv.sum_comp τ γ
  -- Twisting the alphabet by a permutation permutes the exponent vectors of total degree `r`, so
  -- the monomials of `h_r` are the same whichever variable each exponent is attached to.
  have key : ∀ τ : Perm σ,
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) r,
          ∏ i, (X (τ i) : MvPolynomial σ R) ^ γ i = hsymm σ R r := by
    intro τ
    rw [hsymm_eq_sum_piAntidiag]
    refine Finset.sum_nbij' (fun γ => γ ∘ τ.symm) (fun γ => γ ∘ τ) (fun γ hγ => ?_)
      (fun γ hγ => ?_) (fun γ _ => funext fun i => by simp) (fun γ _ => funext fun i => by simp)
      fun γ _ => ?_
    · simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Function.comp_apply] at hγ ⊢
      rw [hsum τ.symm γ, hγ]
    · simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
        Function.comp_apply] at hγ ⊢
      rw [hsum τ γ, hγ]
    · simp only [Function.comp_apply]
      rw [← Equiv.prod_comp τ fun k => (X k : MvPolynomial σ R) ^ γ (τ.symm k)]
      exact Finset.prod_congr rfl fun i _ => by rw [Equiv.symm_apply_apply]
  simp only [alternant_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, ← Finset.smul_sum]
  congr 1
  rw [← key τ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_comm]

/-- **The multiplication rule for alternants and symmetric polynomials**: if
`f = ∑_i c_i x^{d_i}` is symmetric, multiplying `a_α` by `f` gives the sum of the alternants
obtained from `α` by adding each exponent vector `d_i`, weighted by its coefficient,
`f · a_α = ∑_i c_i · a_{α + d_i}`.

The monomials need not be distinct, so the identity applies directly to a symmetric polynomial
given as a generating function, such as a Schur polynomial as a sum over tableaux. -/
theorem sum_monomial_mul_alternant {ι : Type*} (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → R)
    (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) (α : σ → ℕ) :
    (∑ i ∈ s, monomial (d i) (c i)) * alternant σ R α =
      ∑ i ∈ s, c i • alternant σ R fun j => α j + d i j := by
  -- Renaming the symmetric factor along `τ` attaches its exponents to the variables `X (τ j)`.
  have key : ∀ τ : Perm σ,
      (∑ i ∈ s, monomial (d i) (c i)) * ∏ j, (X (τ j) : MvPolynomial σ R) ^ α j =
        ∑ i ∈ s, c i • ∏ j, (X (τ j) : MvPolynomial σ R) ^ (α j + d i j) := by
    intro τ
    rw [← hf τ, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, rename_C, map_prod,
      smul_eq_C_mul, mul_assoc, ← prod_mul_distrib]
    simp only [map_pow, rename_X, pow_add, mul_comm]
  simp only [alternant_eq_sum, mul_sum, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_smul_comm, key, smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

/-- **The elementary-symmetric multiplication rule for alternants**: multiplying `a_α` by the
elementary symmetric polynomial `e_r = ∑_{|T| = r} ∏_{i ∈ T} X_i` gives the sum of the alternants
obtained from `α` by raising by one each of the `r` exponents indexed by an `r`-element set,
`e_r · a_α = ∑_{|T| = r} a_{α + 1_T}`.

Unlike the power-sum rule, this raises no exponent twice, so the shifted exponent vectors are the
translates of `α` by the indicator of a set. -/
theorem esymm_mul_alternant (r : ℕ) (α : σ → ℕ) :
    esymm σ R r * alternant σ R α =
      ∑ T ∈ powersetCard r (univ : Finset σ),
        alternant σ R fun j => α j + if j ∈ T then 1 else 0 := by
  have h := sum_monomial_mul_alternant (powersetCard r univ)
    (fun T => ∑ i ∈ T, Finsupp.single i 1) (fun _ => (1 : R))
    (esymm_eq_sum_monomial σ R r ▸ esymm_isSymmetric σ R r) α
  rw [← esymm_eq_sum_monomial] at h
  rw [h]
  refine sum_congr rfl fun T _ => ?_
  simp [sum_apply, Finsupp.single_apply]

end TauCeti

namespace MvPolynomial

open Equiv Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The Vandermonde product is antisymmetric**: renaming the variables along a permutation `e`
multiplies `∏_{i < j} (X j - X i)` by the sign of `e`. -/
theorem rename_vandermonde (e : Perm (Fin n)) :
    rename e (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)) =
      Perm.sign e • ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) := by
  rw [← TauCeti.alternant_fin_val_eq_vandermonde, TauCeti.rename_alternant]

/-- **The Vandermonde product is nonzero** over a nontrivial ring: it is the alternant of the
pairwise distinct exponents `0, 1, …, n - 1`. -/
theorem vandermonde_ne_zero [Nontrivial R] :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R) ≠ 0 := by
  rw [← TauCeti.alternant_fin_val_eq_vandermonde]
  exact TauCeti.alternant_ne_zero_of_injective Fin.val_injective

/-- The Vandermonde product is homogeneous of degree `n (n - 1) / 2`. -/
theorem isHomogeneous_vandermonde :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) R)).IsHomogeneous
      (n * (n - 1) / 2) := by
  have h := TauCeti.isHomogeneous_alternant (σ := Fin n) (R := R) (fun i : Fin n => (i : ℕ))
  rw [TauCeti.alternant_fin_val_eq_vandermonde] at h
  convert h using 1
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- The difference of any two distinct variables divides the Vandermonde product. -/
theorem X_sub_X_dvd_vandermonde {i j : Fin n} (h : i ≠ j) :
    X i - X j ∣ ∏ a : Fin n, ∏ b ∈ Ioi a, (X b - X a : MvPolynomial (Fin n) R) := by
  have ordered (a b : Fin n) (hab : a < b) :
      X b - X a ∣ ∏ u : Fin n, ∏ v ∈ Ioi u, (X v - X u : MvPolynomial (Fin n) R) :=
    (dvd_prod_of_mem (fun v ↦ X v - X a) (mem_Ioi.2 hab)).trans
      (dvd_prod_of_mem (fun u ↦ ∏ v ∈ Ioi u, (X v - X u)) (mem_univ a))
  rcases h.lt_or_gt with h | h
  · rw [← neg_sub, neg_dvd]
    exact ordered i j h
  · exact ordered j i h

end MvPolynomial

namespace TauCeti

open Equiv Finset MvPolynomial

/-- The product over the labels of the Vandermonde products in each label's variables. -/
noncomputable def prodVandermonde (Φ : Type*) (N : ℕ) (R : Type*) [Fintype Φ] [CommRing R] :
    MvPolynomial (Φ × Fin N) R :=
  ∏ τ : Φ, rename (Prod.mk τ) (alternant (Fin N) R Fin.val)

variable {R Φ : Type*} [CommRing R] [Fintype Φ] {N : ℕ}

/-- The labelwise Vandermonde product is the product of the ordered within-label differences. -/
theorem prodVandermonde_eq_prod :
    prodVandermonde Φ N R = ∏ τ : Φ, ∏ i : Fin N, ∏ j ∈ Ioi i, (X (τ, j) - X (τ, i)) := by
  simp only [prodVandermonde, alternant_fin_val_eq_vandermonde, map_prod, map_sub, rename_X]

/-- The difference of two distinct variables with the same label divides the labelwise
Vandermonde product. -/
theorem X_sub_X_dvd_prodVandermonde (τ : Φ) {i j : Fin N} (hij : i ≠ j) :
    X (τ, j) - X (τ, i) ∣ prodVandermonde Φ N R := by
  have h := map_dvd (rename (Prod.mk τ)) (X_sub_X_dvd_vandermonde (R := R) hij.symm)
  simp only [map_sub, rename_X, map_prod] at h
  rw [prodVandermonde_eq_prod]
  exact h.trans (dvd_prod_of_mem _ (mem_univ τ))

open scoped Classical in
/-- Renaming the variables along a label-preserving permutation multiplies the labelwise
Vandermonde product by the sign of the permutation. -/
theorem rename_prodVandermonde {w : Perm (Φ × Fin N)} (hw : ∀ v, (w v).1 = v.1) :
    rename w (prodVandermonde Φ N R) = Perm.sign w • prodVandermonde Φ N R := by
  obtain ⟨σ, rfl⟩ := w.exists_prodCongrRight_eq hw
  have h (τ : Φ) : rename (prodCongrRight σ) (rename (Prod.mk τ) (alternant (Fin N) R Fin.val)) =
      Perm.sign (σ τ) • rename (Prod.mk τ) (alternant (Fin N) R Fin.val) := by
    calc
      _ = rename (Prod.mk τ) (rename (σ τ) (alternant (Fin N) R Fin.val)) := by
        have hcomp : (prodCongrRight σ : Φ × Fin N → Φ × Fin N) ∘ Prod.mk τ =
            Prod.mk τ ∘ σ τ :=
          funext fun i ↦ prodCongrRight_apply σ τ i
        rw [rename_rename, rename_rename, hcomp]
      _ = _ := by rw [rename_alternant]; simp [Units.smul_def]
  rw [prodVandermonde, map_prod, prod_congr rfl fun τ _ ↦ h τ, Perm.sign_prodCongrRight]
  simp only [Units.smul_def, zsmul_eq_mul, prod_mul_distrib, Units.coe_prod, Int.cast_prod]

/-- The product of Vandermonde products is homogeneous of degree `|Φ| · N (N - 1) / 2`. -/
theorem isHomogeneous_prodVandermonde :
    (prodVandermonde Φ N R).IsHomogeneous (Fintype.card Φ * (N * (N - 1) / 2)) := by
  have hδ : (alternant (Fin N) R Fin.val).IsHomogeneous (N * (N - 1) / 2) := by
    rw [alternant_fin_val_eq_vandermonde]
    exact MvPolynomial.isHomogeneous_vandermonde
  simpa [prodVandermonde] using IsHomogeneous.prod (univ : Finset Φ)
    (fun τ ↦ rename (Prod.mk τ) (alternant (Fin N) R Fin.val))
    (fun _ ↦ N * (N - 1) / 2) fun _ _ ↦ hδ.rename_isHomogeneous

end TauCeti

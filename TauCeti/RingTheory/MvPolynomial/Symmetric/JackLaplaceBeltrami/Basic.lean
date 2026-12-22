/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Demazure.Grading
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.PDeriv

/-!
# The Laplace–Beltrami operator of the Jack polynomials

For a parameter `α` and finitely many variables `xᵢ`, Stanley's operator

`D(α) = (α / 2) ∑ᵢ xᵢ² ∂ᵢ² + ∑_{i ≠ j} xᵢ² / (xᵢ - xⱼ) ∂ᵢ`

has the Jack polynomials `J_λ^(α)` as its eigenfunctions on symmetric polynomials. Its second
term has apparent poles on the diagonals; on symmetric polynomials they are guaranteed to cancel.
This file realises `D(α)` as an `R`-linear endomorphism of `MvPolynomial σ R` over any commutative
ring, with no division by `2` or by `xᵢ - xⱼ`:

* `(1 / 2) ∂ᵢ²` is the second Hasse derivative `∂ᵢ^(2)`, which sends `xᵢ^m` to
  `(m choose 2) xᵢ^(m - 2)`; `MvPolynomial.factorial_smul_hasseDeriv_single` gives
  `2 • ∂ᵢ^(2) = ∂ᵢ²`.
* the terms for `i` and `j` pair up: for symmetric `f`, `xⱼ² ∂ⱼ f` is the transposition of
  `xᵢ² ∂ᵢ f`, so
  `xᵢ² ∂ᵢ f / (xᵢ - xⱼ) + xⱼ² ∂ⱼ f / (xⱼ - xᵢ)` is the exact polynomial divided difference
  `TauCeti.demazure` of `xᵢ² ∂ᵢ f`. The operator sums these over the pairs `i < j` of a linear
  order on the variables.

On a polynomial that is not symmetric the value may depend on the chosen order and need not be
the rational expression above, which may then have poles; the restriction to symmetric
polynomials is intrinsic.

## Main definitions

* `TauCeti.Jack.laplaceBeltrami α`: the operator `D(α)`, as a linear endomorphism.

## Main results

* `TauCeti.Jack.laplaceBeltrami_monomial`, `TauCeti.Jack.coeff_laplaceBeltrami_monomial`: the
  value of `D(α)` on a monomial `r xᵃ`, and its coefficients.
* `TauCeti.Jack.laplaceBeltrami_map`: `D(α)` commutes with coefficient ring maps.
* `TauCeti.Jack.laplaceBeltrami_isSymmetric`: `D(α)` sends symmetric polynomials to symmetric
  polynomials.
* `TauCeti.Jack.laplaceBeltrami_isHomogeneous`: `D(α)` preserves homogeneity and the degree.
* `TauCeti.Jack.algebraMap_laplaceBeltrami`: on a symmetric polynomial, in a division ring in
  which the variables have pairwise distinct images, `D(α) f` is Stanley's rational expression
  `α ∑ᵢ xᵢ² ∂ᵢ^(2) f + ∑_{i ≠ j} xᵢ² ∂ᵢ f / (xᵢ - xⱼ)`. Its statement and its proof, which
  clears each denominator with `TauCeti.X_sub_X_mul_demazure`, follow
  `TauCeti.algebraMap_dunkl` for the Dunkl operators.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, for the operator `D(α)` and its Jack eigenfunctions.
-/

public section

namespace TauCeti.Jack

open MvPolynomial Finset

variable {R σ : Type*} [CommRing R] [Fintype σ] [LinearOrder σ] [LocallyFiniteOrderTop σ]

/-- Stanley's Laplace–Beltrami operator `D(α) = α ∑ᵢ xᵢ² ∂ᵢ^(2) + ∑_{i < j} Δᵢⱼ (xᵢ² ∂ᵢ)`,
where `∂ᵢ^(2)` is the second Hasse derivative in `xᵢ` (so `(1/2) ∂ᵢ²` when `2` is invertible)
and `Δᵢⱼ` is the polynomial divided difference `f ↦ (f - sᵢⱼ f) / (xᵢ - xⱼ)`. On symmetric
polynomials it is `(α / 2) ∑ᵢ xᵢ² ∂ᵢ² + ∑_{i ≠ j} xᵢ² / (xᵢ - xⱼ) ∂ᵢ`
(`TauCeti.Jack.algebraMap_laplaceBeltrami`). -/
noncomputable def laplaceBeltrami (α : R) : Module.End R (MvPolynomial σ R) :=
  α • ∑ i, LinearMap.mulLeft R (X i ^ 2) ∘ₗ hasseDeriv (Finsupp.single i 2) +
    ∑ i, ∑ j ∈ Ioi i, (if h : i = j then 0 else demazure R h) ∘ₗ
      LinearMap.mulLeft R (X i ^ 2) ∘ₗ (pderiv i).toLinearMap

/-- The value of the Laplace–Beltrami operator: the Hasse part plus the divided differences
`Δᵢⱼ (xᵢ² ∂ᵢ f)` over the pairs `i < j`. -/
theorem laplaceBeltrami_apply (α : R) (f : MvPolynomial σ R) :
    laplaceBeltrami α f = α • ∑ i, X i ^ 2 * hasseDeriv (Finsupp.single i 2) f +
      ∑ i, ∑ j ∈ Ioi i, if h : i = j then 0 else demazure R h (X i ^ 2 * pderiv i f) := by
  simp only [laplaceBeltrami, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, DFunLike.dite_apply,
    LinearMap.zero_apply]

/-- The Laplace–Beltrami operator kills constants. -/
@[simp]
theorem laplaceBeltrami_C (α r : R) : laplaceBeltrami α (C r : MvPolynomial σ R) = 0 := by
  simp [laplaceBeltrami_apply, hasseDeriv_C (Finsupp.single_ne_zero.2 two_ne_zero)]

/-- The Laplace–Beltrami operator kills `1`. -/
@[simp]
theorem laplaceBeltrami_one (α : R) : laplaceBeltrami α (1 : MvPolynomial σ R) = 0 := by
  simpa using laplaceBeltrami_C (σ := σ) α 1

/-- **The Laplace–Beltrami operator on a monomial**: its Hasse part multiplies `r xᵃ` by
`α ∑ᵢ (aᵢ choose 2)`, and the pair `i < j` contributes the divided difference `Δᵢⱼ` of
`xᵢ² ∂ᵢ (r xᵃ) = aᵢ r x^(a + eᵢ)`. -/
theorem laplaceBeltrami_monomial (α r : R) (a : σ →₀ ℕ) :
    laplaceBeltrami α (monomial a r) =
      monomial a (α * (∑ i, ((a i).choose 2 : R)) * r) +
        ∑ i, ∑ j ∈ Ioi i,
          if h : i = j then 0 else demazure R h (monomial (a + Finsupp.single i 1) (r * a i)) := by
  rw [laplaceBeltrami_apply]
  congr 1
  · rw [sum_congr rfl fun i _ ↦ X_pow_mul_hasseDeriv_single_monomial i 2 a r, ← sum_smul,
      smul_monomial, smul_monomial, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, mul_assoc α _ r]
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rfl
    · rw [← one_add_one_eq_two (R := ℕ), X_pow_succ_mul_pderiv_monomial i 1 a r, smul_monomial,
        nsmul_eq_mul, add_comm (Finsupp.single i 1) a, mul_comm (a i : R) r]

/-- The coefficient of `D(α) (r xᵃ)` at `xᵉ`: the diagonal term `α ∑ᵢ (aᵢ choose 2) r` when
`e = a`, plus, for each pair `i < j` such that `e` agrees with `a` away from `i` and `j` and
`eᵢ + eⱼ = aᵢ + aⱼ`, the term `aᵢ r` if `aⱼ ≤ eᵢ ≤ aᵢ` and `-aᵢ r` if `aᵢ < eᵢ < aⱼ`. -/
theorem coeff_laplaceBeltrami_monomial (α r : R) (a e : σ →₀ ℕ) :
    (laplaceBeltrami α (monomial a r)).coeff e =
      (if e = a then α * (∑ i, ((a i).choose 2 : R)) * r else 0) +
        ∑ i, ∑ j ∈ Ioi i,
          if (∀ l, l ≠ i → l ≠ j → e l = a l) ∧ e i + e j = a i + a j then
            if a j ≤ e i ∧ e i ≤ a i then r * a i
            else if a i < e i ∧ e i < a j then -(r * a i) else 0
          else 0 := by
  rw [laplaceBeltrami_monomial, AddMonoidAlgebra.coeff_add, add_apply, coeff_monomial, coeff_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hij := (mem_Ioi.1 hj).ne
  rw [dite_eq_right hij, coeff_demazure_monomial]
  simp only [add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm, add_zero]
  by_cases hl : ∀ l, l ≠ i → l ≠ j → e l = a l
  · have hl' : ∀ l, l ≠ i → l ≠ j → e l = a l + Finsupp.single i 1 l :=
      fun l hi hj ↦ by rw [hl l hi hj, Finsupp.single_eq_of_ne hi, add_zero]
    simp only [eq_true hl, eq_true hl', true_and]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hl' : ¬ ∀ l, l ≠ i → l ≠ j → e l = a l + Finsupp.single i 1 l :=
      fun h' ↦ hl fun l hi hj ↦ by rw [h' l hi hj, Finsupp.single_eq_of_ne hi, add_zero]
    simp [hl, hl']

/-- **The Laplace–Beltrami operator commutes with coefficient ring maps**: a ring homomorphism `φ`
applied to the coefficients carries `D(α) f` to `D(φ α)` of the image of `f`. -/
@[simp]
theorem laplaceBeltrami_map {S : Type*} [CommRing S] (φ : R →+* S) (α : R)
    (f : MvPolynomial σ R) :
    laplaceBeltrami (φ α) (map φ f) = map φ (laplaceBeltrami α f) := by
  have hd (i : σ) : X i ^ 2 * pderiv i (map φ f) = map φ (X i ^ 2 * pderiv i f) := by
    simp [pderiv_map]
  rw [laplaceBeltrami_apply, laplaceBeltrami_apply, map_add]
  congr 1
  · simp [smul_eq_C_mul]
  · simp only [hd, demazure_map, map_sum, apply_dite (map φ), map_zero]

/-- **Symmetry is preserved**: the Laplace–Beltrami operator sends symmetric polynomials to
symmetric polynomials. -/
theorem laplaceBeltrami_isSymmetric (α : R) {f : MvPolynomial σ R} (hf : f.IsSymmetric) :
    (laplaceBeltrami α f).IsSymmetric := by
  intro τ
  let T : σ → σ → MvPolynomial σ R := fun i j ↦
    if h : i = j then 0 else demazure R h (X i ^ 2 * pderiv i f)
  -- the pair terms are symmetric in `i` and `j`, because `f` is
  have hsymm : ∀ i j, T i j = T j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    have hswap : X j ^ 2 * pderiv j f = rename (Equiv.swap i j) (X i ^ 2 * pderiv i f) := by
      rw [hf.rename_X_pow_mul_pderiv, Equiv.swap_apply_left]
    simp only [T]
    rw [dite_eq_right h, dite_eq_right (Ne.symm h), demazure_reverse h, LinearMap.neg_apply,
      hswap, demazure_rename_swap, neg_neg]
  -- renaming by `τ` permutes the pair terms
  have hren : ∀ i j, rename τ (T i j) = T (τ i) (τ j) := by
    intro i j
    by_cases h : i = j
    · simp [T, h]
    simp only [T]
    rw [dite_eq_right h, dite_eq_right (τ.injective.ne h), rename_demazure h τ.injective,
      hf.rename_X_pow_mul_pderiv]
  have hpair : ∑ i, ∑ j ∈ Ioi i, rename τ (T i j) = ∑ i, ∑ j ∈ Ioi i, T i j := by
    simp only [hren]
    exact sum_sum_Ioi_comp_perm T τ hsymm
  rw [laplaceBeltrami_apply, map_add, map_smul, hf.sum_X_pow_mul_hasseDeriv_single 2 τ, map_sum]
  simp only [map_sum]
  rw [hpair]

/-- **Degree is preserved**: the Laplace–Beltrami operator sends a homogeneous polynomial of
degree `n` to a homogeneous polynomial of degree `n`. -/
theorem laplaceBeltrami_isHomogeneous (α : R) {f : MvPolynomial σ R} {n : ℕ}
    (hf : f.IsHomogeneous n) : (laplaceBeltrami α f).IsHomogeneous n := by
  obtain _ | m := n
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
    rw [hf, laplaceBeltrami_C]
    exact isHomogeneous_zero _ _ _
  rw [← mem_homogeneousSubmodule, laplaceBeltrami_apply]
  refine add_mem (Submodule.smul_mem _ α (sum_mem fun i _ ↦ ?_))
    (sum_mem fun i _ ↦ sum_mem fun j _ ↦ ?_) <;> rw [mem_homogeneousSubmodule]
  · by_cases hz : hasseDeriv (Finsupp.single i 2) f = 0
    · rw [hz, mul_zero]
      exact isHomogeneous_zero _ _ _
    have h2 : 2 ≤ m + 1 := by
      simpa [Finsupp.weight_single] using
        IsWeightedHomogeneous.weight_le_of_hasseDeriv_ne_zero hf hz
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    have hd : (hasseDeriv (Finsupp.single i 2) f).IsHomogeneous k :=
      IsWeightedHomogeneous.hasseDeriv hf _ (by simp [Finsupp.weight_single]; omega)
    rw [hk]
    exact (isHomogeneous_X_pow i 2).mul hd
  · split_ifs with h
    · exact isHomogeneous_zero _ _ _
    · have hd := (isHomogeneous_X_pow i 2).mul (hf.pderiv (i := i))
      rw [Nat.add_sub_cancel, show 2 + m = m + 1 + 1 by omega] at hd
      exact demazure_isHomogeneous h hd

/-- **Stanley's rational form**: in a division ring `K` receiving the polynomials, in which the
variables have pairwise distinct images, the image of `D(α) f` for a symmetric polynomial `f` is
`α ∑ᵢ xᵢ² ∂ᵢ^(2) f + ∑_{i ≠ j} xᵢ² ∂ᵢ f / (xᵢ - xⱼ)`, with division in `K`. -/
theorem algebraMap_laplaceBeltrami {K : Type*} [DivisionRing K] [Algebra (MvPolynomial σ R) K]
    (hX : Function.Injective fun i : σ ↦ algebraMap (MvPolynomial σ R) K (X i)) (α : R)
    {f : MvPolynomial σ R} (hf : f.IsSymmetric) :
    algebraMap _ K (laplaceBeltrami α f) =
      algebraMap _ K (α • ∑ i, X i ^ 2 * hasseDeriv (Finsupp.single i 2) f) +
        ∑ i, ∑ j ∈ univ.erase i, algebraMap _ K (X i ^ 2 * pderiv i f) /
          (algebraMap (MvPolynomial σ R) K (X i) - algebraMap (MvPolynomial σ R) K (X j)) := by
  -- fold the ordered pairs `i ≠ j` onto the increasing pairs `i < j`
  have hsum := sum_mul_sum_erase_eq_sum_sum_Ioi
    (fun i ↦ algebraMap _ K (X i ^ 2 * pderiv i f))
    (fun i j ↦ (algebraMap (MvPolynomial σ R) K (X i) - algebraMap (MvPolynomial σ R) K (X j))⁻¹)
    (fun i j _ ↦ by simp only [← neg_sub (algebraMap (MvPolynomial σ R) K (X i)), inv_neg])
  simp only [mul_sum, ← div_eq_mul_inv] at hsum
  rw [laplaceBeltrami_apply, map_add, hsum, map_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have h : i ≠ j := (mem_Ioi.1 hj).ne
  rw [dite_eq_right h, eq_div_iff (sub_ne_zero.2 (hX.ne h)), ← map_sub, ← map_sub, ← map_mul,
    mul_comm, X_sub_X_mul_demazure, hf.rename_X_pow_mul_pderiv, Equiv.swap_apply_left]

end TauCeti.Jack

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.RowOrthogonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Verlinde coefficients of a raw `S`-matrix

Let `S` be a square matrix over `𝕜` (`ℝ` or `ℂ`) indexed by a finite type `ι` with a
distinguished unit label `o`. Write `d l = S o l` for the dimensions and
`δ = ∑ l, d l * star (d l)` for the squared global dimension. The *Verlinde coefficients* are

`N i j k = δ⁻¹ * ∑ l, S l i * S l j * star (S l k) / d l`,

in the raw (unnormalized) convention of Ng–Rowell–Wen. They do not change when `S` is multiplied
by a nonzero scalar (`Matrix.verlinde_smul`), so they do not depend on the normalization of `S`.

This file develops the spectral identities satisfied by these numbers when the rows of `S` are
orthogonal of common squared length, that is `S * Sᴴ = c • 1` for some scalar `c`
(necessarily `c = δ`).

* `Matrix.sum_verlinde_mul`: the Verlinde contraction
  `∑ k, N i j k * S m k = S m i * S m j / d m`. Equivalently (`Matrix.of_verlinde_mulVec`), every
  row `S m` is an eigenvector of the fusion matrix `(N i j k)_{j,k}` with eigenvalue `S m i / d m`.
* `Matrix.verlinde_assoc`: associativity
  `∑ x, N i j x * N x k l = ∑ x, N j k x * N i x l`; both sides equal
  `δ⁻¹ * ∑ p, S p i * S p j * S p k * star (S p l) / d p ^ 2`
  (`Matrix.sum_verlinde_mul_verlinde`).
* `Matrix.verlinde_unit_left`, `Matrix.verlinde_unit_right`: if moreover the unit column equals the
  unit row and every dimension is nonzero, the unit label is a two-sided unit, `N o i j = δ_ij`.
* `Matrix.norm_verlinde_le`: the triangle bound `‖N i j k‖ ≤ √(∑ l, ‖d l‖ ^ 2) * ∑ l, ‖d l‖⁻¹`,
  and `Matrix.exists_norm_verlinde_le_of_finite`: the Verlinde coefficients of all such matrices
  whose tuple of absolute dimensions lies in a fixed finite set are bounded by a single natural
  number.

In particular natural-number witnesses for the Verlinde coefficients form an associative unital
fusion rule, and the uniform bound reduces the finiteness of fusion rules to the finiteness of the
possible dimension tuples. None of these statements uses twists, a symmetry of `S` beyond the unit
row and column, or a normalization `S o o = 1`.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  arXiv:2308.09670v2, Proposition II.1.
* P. Bruillard, S.-H. Ng, E. C. Rowell, Z. Wang, *Rank-finiteness for modular categories*,
  J. Amer. Math. Soc. 29 (2016), §3.2.
-/

public section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι]

section Star

variable [Field 𝕜] [Star 𝕜]

/-- The raw Verlinde coefficient `N i j k` of `S` with respect to the unit label `o`:
`(∑ l, S o l * star (S o l))⁻¹ * ∑ l, S l i * S l j * star (S l k) / S o l`. -/
def verlinde (S : Matrix ι ι 𝕜) (o i j k : ι) : 𝕜 :=
  (S o ⬝ᵥ star (S o))⁻¹ * ∑ l, S l i * S l j * star (S l k) / S o l

/-- Unfolding lemma for `Matrix.verlinde`. -/
theorem verlinde_def (S : Matrix ι ι 𝕜) (o i j k : ι) :
    S.verlinde o i j k = (S o ⬝ᵥ star (S o))⁻¹ * ∑ l, S l i * S l j * star (S l k) / S o l :=
  (rfl)

/-- Verlinde coefficients are symmetric in their first two indices. -/
theorem verlinde_comm (S : Matrix ι ι 𝕜) (o i j k : ι) :
    S.verlinde o i j k = S.verlinde o j i k := by
  simp only [verlinde_def, mul_comm (S _ i) (S _ j)]

end Star

section StarMul

variable [Field 𝕜] [StarMul 𝕜]

/-- Verlinde coefficients do not change when `S` is multiplied by a nonzero scalar, so the
unnormalized and normalized `S`-matrices have the same Verlinde coefficients. -/
@[simp]
theorem verlinde_smul {c : 𝕜} (hc : c ≠ 0) (S : Matrix ι ι 𝕜) (o i j k : ι) :
    (c • S).verlinde o i j k = S.verlinde o i j k := by
  have hcc : c * star c ≠ 0 := mul_ne_zero hc hc.isUnit.star.ne_zero
  have hrow : (c • S) o = c • S o := by
    ext l
    rw [Matrix.smul_apply, Pi.smul_apply]
  have hdot : (c • S) o ⬝ᵥ star ((c • S) o) = c * star c * (S o ⬝ᵥ star (S o)) := by
    rw [hrow, dotProduct_comm, dotProduct_comm (S o), star_smul_dotProduct_smul]
  have hsum : ∑ l, c * S l i * (c * S l j) * (star c * star (S l k)) / (c * S o l) =
      c * star c * ∑ l, S l i * S l j * star (S l k) / S o l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show c * S l i * (c * S l j) * (star c * star (S l k)) =
        c * (c * star c * (S l i * S l j * star (S l k))) by ring, mul_div_mul_left _ _ hc,
      mul_div_assoc]
  rw [verlinde_def, verlinde_def, hdot]
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul']
  rw [hsum, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hcc, one_mul]

end StarMul

section RCLike

open scoped ComplexOrder

variable [RCLike 𝕜] [DecidableEq ι] {S : Matrix ι ι 𝕜} {c : 𝕜}

/-- **Verlinde contraction.** Under row orthogonality `S * Sᴴ = c • 1`, contracting a Verlinde
coefficient against a row of `S` gives `∑ k, N i j k * S m k = S m i * S m j / S o m`. -/
theorem sum_verlinde_mul (hS : S * Sᴴ = c • 1) (o i j m : ι) :
    ∑ k, S.verlinde o i j k * S m k = S m i * S m j / S o m := by
  have hc := dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one hS o
  calc ∑ k, S.verlinde o i j k * S m k
      = c⁻¹ * ∑ l, S l i * S l j / S o l * ∑ k, S m k * star (S l k) := by
        simp only [verlinde_def, hc, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    _ = c⁻¹ * c * (S m i * S m j / S o m) := by
        simp only [sum_mul_star_eq_of_mul_conjTranspose_eq_smul_one hS, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
    _ = S m i * S m j / S o m := by
        rcases eq_or_ne c 0 with h | h
        · -- If `c = 0` then the unit row vanishes, so both sides are zero.
          have h0 : S o = 0 := dotProduct_self_star_eq_zero.1 (hc.trans h)
          simp [h, congrFun h0 m]
        · rw [inv_mul_cancel₀ h, one_mul]

/-- **Eigenvectors of fusion matrices.** Under row orthogonality, every row `S m` is an eigenvector
of the Verlinde fusion matrix `(N i j k)_{j,k}` with eigenvalue `S m i / S o m`. -/
theorem of_verlinde_mulVec (hS : S * Sᴴ = c • 1) (o i m : ι) :
    of (S.verlinde o i) *ᵥ S m = (S m i / S o m) • S m := by
  ext j
  simp only [mulVec, dotProduct, of_apply, sum_verlinde_mul hS, Pi.smul_apply, smul_eq_mul]
  ring

/-- Under row orthogonality, the twofold product of Verlinde coefficients is the symmetric sum
`δ⁻¹ * ∑ p, S p i * S p j * S p k * star (S p l) / S o p ^ 2`. -/
theorem sum_verlinde_mul_verlinde (hS : S * Sᴴ = c • 1) (o i j k l : ι) :
    ∑ x, S.verlinde o i j x * S.verlinde o x k l =
      (S o ⬝ᵥ star (S o))⁻¹ * ∑ p, S p i * S p j * S p k * star (S p l) / S o p ^ 2 := by
  simp only [verlinde_def S o _ k l, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc ∑ x, S.verlinde o i j x * ((S o ⬝ᵥ star (S o))⁻¹ * (S p x * S p k * star (S p l) / S o p))
      = (S o ⬝ᵥ star (S o))⁻¹ * (S p k * star (S p l) / S o p) *
          ∑ x, S.verlinde o i j x * S p x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
        rw [sum_verlinde_mul hS]
        ring

/-- **Verlinde associativity.** Under row orthogonality `S * Sᴴ = c • 1`, the Verlinde
coefficients are associative: `∑ x, N i j x * N x k l = ∑ x, N j k x * N i x l`. -/
theorem verlinde_assoc (hS : S * Sᴴ = c • 1) (o i j k l : ι) :
    ∑ x, S.verlinde o i j x * S.verlinde o x k l =
      ∑ x, S.verlinde o j k x * S.verlinde o i x l := by
  simp only [verlinde_comm S o i _ l]
  rw [sum_verlinde_mul_verlinde hS, sum_verlinde_mul_verlinde hS]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Unit rule.** If `S * Sᴴ = c • 1`, the unit column of `S` equals its unit row and every
dimension `S o l` is nonzero, then the unit label is a left unit:
`N o i j = if i = j then 1 else 0`. -/
theorem verlinde_unit_left (hS : S * Sᴴ = c • 1) {o : ι} (hunit : ∀ l, S l o = S o l)
    (hd : ∀ l, S o l ≠ 0) (i j : ι) :
    S.verlinde o o i j = if i = j then 1 else 0 := by
  have hc := dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one hS o
  have hc0 : c ≠ 0 := fun h => hd o (congrFun (dotProduct_self_star_eq_zero.1 (hc.trans h)) o)
  have hji := sum_star_mul_eq_of_conjTranspose_mul_eq_smul_one
    (conjTranspose_mul_eq_smul_one_of_mul_conjTranspose_eq_smul_one hS hc0.isUnit) j i
  calc S.verlinde o o i j = c⁻¹ * ∑ l, S l i * star (S l j) := by
        simp only [verlinde_def, hc, hunit]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by field_simp [hd l]
    _ = if i = j then 1 else 0 := by
        rw [show ∑ l, S l i * star (S l j) = ∑ l, star (S l j) * S l i from
          Finset.sum_congr rfl fun _ _ => mul_comm _ _, hji]
        by_cases h : i = j <;> simp [h, eq_comm, hc0]

/-- **Unit rule.** Under the hypotheses of `Matrix.verlinde_unit_left`, the unit label is also a
right unit: `N i o j = if i = j then 1 else 0`. -/
theorem verlinde_unit_right (hS : S * Sᴴ = c • 1) {o : ι} (hunit : ∀ l, S l o = S o l)
    (hd : ∀ l, S o l ≠ 0) (i j : ι) :
    S.verlinde o i o j = if i = j then 1 else 0 := by
  rw [verlinde_comm, verlinde_unit_left hS hunit hd]

/-- **Verlinde triangle bound.** Under row orthogonality `S * Sᴴ = c • 1`, every Verlinde
coefficient satisfies `‖N i j k‖ ≤ √(∑ l, ‖S o l‖ ^ 2) * ∑ l, ‖S o l‖⁻¹`. -/
theorem norm_verlinde_le (hS : S * Sᴴ = c • 1) (o i j k : ι) :
    ‖S.verlinde o i j k‖ ≤ √(∑ l, ‖S o l‖ ^ 2) * ∑ l, ‖S o l‖⁻¹ := by
  have hδ0 : 0 ≤ ∑ l, ‖S o l‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  set δ : ℝ := ∑ l, ‖S o l‖ ^ 2
  have hc : (δ : 𝕜) = c := ofReal_sum_norm_sq_eq_of_mul_conjTranspose_eq_smul_one hS o
  calc ‖S.verlinde o i j k‖
      ≤ δ⁻¹ * ∑ l, ‖S l i‖ * ‖S l j‖ * ‖S l k‖ * ‖S o l‖⁻¹ := by
        rw [verlinde_def, dotProduct_self_star_eq_of_mul_conjTranspose_eq_smul_one hS, ← hc,
          norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hδ0]
        gcongr
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
        rw [norm_div, norm_mul, norm_mul, norm_star, div_eq_mul_inv]
    _ ≤ δ⁻¹ * ∑ l, √δ * √δ * √δ * ‖S o l‖⁻¹ := by
        gcongr with l <;> exact norm_apply_le_sqrt_of_mul_conjTranspose_eq_smul_one hS o _ _
    _ = √δ * ∑ l, ‖S o l‖⁻¹ := by
        rw [Real.mul_self_sqrt hδ0, ← Finset.mul_sum]
        rcases eq_or_ne δ 0 with h | h
        · simp [h]
        · field_simp

/-- **Uniform Verlinde bound.** For a fixed finite set `B` of possible tuples of absolute
dimensions, there is one natural number `H` bounding the norm of every Verlinde coefficient of
every matrix `S` with `S * Sᴴ = c • 1` whose tuple `(‖S o l‖)_l` lies in `B`. In particular `H`
bounds every natural-number witness of these Verlinde coefficients. -/
theorem exists_norm_verlinde_le_of_finite (o : ι) {B : Set (ι → ℝ)} (hB : B.Finite) :
    ∃ H : ℕ, ∀ (S : Matrix ι ι 𝕜) (c : 𝕜), S * Sᴴ = c • 1 → (fun l => ‖S o l‖) ∈ B →
      ∀ i j k, ‖S.verlinde o i j k‖ ≤ H := by
  obtain ⟨M, hM⟩ := (hB.image fun b : ι → ℝ => √(∑ l, b l ^ 2) * ∑ l, (b l)⁻¹).bddAbove
  exact ⟨⌈M⌉₊, fun S c hS hb i j k =>
    (norm_verlinde_le hS o i j k).trans ((hM ⟨_, hb, rfl⟩).trans (Nat.le_ceil M))⟩

end RCLike

end Matrix

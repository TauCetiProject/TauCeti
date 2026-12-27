/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.Polynomial.DivX
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# The Bézout matrix of two polynomials

For polynomials `f, g` of degree at most `d`, the polynomial `f(X) g(Y) - f(Y) g(X)` vanishes on
the diagonal, so it is divisible by `X - Y`. The *Bézout matrix* `bezout f g d` is the `d × d`
matrix `(b_{ij})` of coefficients of the quotient,
`∑_{i,j} b_{ij} X^i Y^j = (f(X) g(Y) - f(Y) g(X)) / (X - Y)`. It is defined here by the closed
formula `b_{ij} = ∑_{k ≤ min(i, j)} (f_{i+j+1-k} g_k - f_k g_{i+j+1-k})`, which makes sense
for any pair of polynomials and any size `d`.

The Bézout matrix is the matrix of the Bézoutian quadratic form of `f` and `g`. Its determinant
is the resultant up to sign, which is proved here. Classically, its rank measures the common
roots of `f` and `g`, and it is congruent to Hermite's matrix of traces on `K[X]/(f)`, through
which its signature counts real roots.

## Main definitions

* `Polynomial.bezout f g d`: the Bézout matrix of `f` and `g` at size `d`.

## Main results

* `Polynomial.bezout_apply_eq_coeff`: the column `j` of `bezout f g d` holds the coefficients of
  `divX^[j + 1] f * g - divX^[j + 1] g * f`, and `Polynomial.sum_monomial_bezout` is the same
  statement as an identity of polynomials when `deg f, deg g ≤ d`.
* `Polynomial.X_sub_Y_mul_sum_bezout`: the defining identity
  `(X - Y) ∑ b_{ij} X^i Y^j = f(X) g(Y) - f(Y) g(X)` in `R[X][Y]`, and
  `Polynomial.eq_bezout_iff`: the identity characterizes the Bézout matrix.
* `Polynomial.bezout_apply_eq_coeff_mul_mod`: over a field, for `deg g ≤ deg f`, the column `j`
  of `bezout f g (deg f)` holds the coefficients of `divX^[j + 1] f * g % f`.
* `Polynomial.bezout_transpose`, `Polynomial.bezout_comm`: the Bézout matrix is symmetric and is
  antisymmetric in `f, g`; it is bilinear in `f, g` (`Polynomial.bezout_add_left`, …) and
  commutes with ring homomorphisms (`Polynomial.bezout_map`).
* `Polynomial.det_bezout`: for `deg f, deg g ≤ d`,
  `det (bezout f g d) = (-1) ^ (d (d - 1) / 2) * resultant f g d d`; hence
  `Polynomial.det_bezout_ne_zero` for coprime polynomials of degrees `d` and at most `d` over a
  domain.

## Implementation notes

The determinant formula is proved by multiplying the Sylvester matrix on the right by the
block matrix `[[U f, 0], [-U g, 1]]`, where `U p` is the upper triangular matrix of coefficients
`p_{d+m-j}`. The product is block upper triangular, with the Bézout matrix (columns reversed) and
`U f` on the diagonal, so both sides of the formula agree after multiplication by
`det (U f) = f_d ^ d`. This factor is cancelled after replacing `f` by `f + T X^d` over `R[T]`,
where the leading coefficient is regular, and specializing `T = 0`.
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- The Bézout matrix of `f` and `g` at size `d`: the matrix `(b_{ij})_{i,j<d}` with
`b_{ij} = ∑_{k ≤ min(i, j)} (f_{i+j+1-k} g_k - f_k g_{i+j+1-k})`. When `deg f, deg g ≤ d`
these are the coefficients of `(f(X) g(Y) - f(Y) g(X)) / (X - Y)`, see
`Polynomial.X_sub_Y_mul_sum_bezout`. -/
def bezout (f g : R[X]) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ ∑ k ∈ Finset.range (min (i : ℕ) j + 1),
    (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k))

theorem bezout_apply (f g : R[X]) (d : ℕ) (i j : Fin d) :
    bezout f g d i j = ∑ k ∈ Finset.range (min (i : ℕ) j + 1),
      (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k)) := by
  rw [bezout, Matrix.of_apply]

/-- The Bézout matrix is symmetric. -/
@[simp]
theorem bezout_transpose (f g : R[X]) (d : ℕ) : (bezout f g d).transpose = bezout f g d := by
  ext i j
  simp only [Matrix.transpose_apply, bezout_apply, min_comm (j : ℕ), add_comm (j : ℕ)]

theorem isSymm_bezout (f g : R[X]) (d : ℕ) : (bezout f g d).IsSymm :=
  bezout_transpose f g d

@[simp]
theorem bezout_zero_left (g : R[X]) (d : ℕ) : bezout 0 g d = 0 := by
  ext i j
  simp [bezout_apply]

@[simp]
theorem bezout_zero_right (f : R[X]) (d : ℕ) : bezout f 0 d = 0 := by
  ext i j
  simp [bezout_apply]

theorem bezout_add_left (f₁ f₂ g : R[X]) (d : ℕ) :
    bezout (f₁ + f₂) g d = bezout f₁ g d + bezout f₂ g d := by
  ext i j
  simp only [bezout_apply, Matrix.add_apply, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [add_mul]; abel

theorem bezout_add_right (f g₁ g₂ : R[X]) (d : ℕ) :
    bezout f (g₁ + g₂) d = bezout f g₁ d + bezout f g₂ d := by
  ext i j
  simp only [bezout_apply, Matrix.add_apply, coeff_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_add]; abel

@[simp]
theorem bezout_neg_left (f g : R[X]) (d : ℕ) : bezout (-f) g d = -bezout f g d := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bezout_add_left, neg_add_cancel, bezout_zero_left]

@[simp]
theorem bezout_neg_right (f g : R[X]) (d : ℕ) : bezout f (-g) d = -bezout f g d := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bezout_add_right, neg_add_cancel, bezout_zero_right]

theorem bezout_sub_left (f₁ f₂ g : R[X]) (d : ℕ) :
    bezout (f₁ - f₂) g d = bezout f₁ g d - bezout f₂ g d := by
  simp only [sub_eq_add_neg, bezout_add_left, bezout_neg_left]

theorem bezout_sub_right (f g₁ g₂ : R[X]) (d : ℕ) :
    bezout f (g₁ - g₂) d = bezout f g₁ d - bezout f g₂ d := by
  simp only [sub_eq_add_neg, bezout_add_right, bezout_neg_right]

/-- The Bézout matrix commutes with ring homomorphisms applied to the coefficients. -/
@[simp]
theorem bezout_map (φ : R →+* S) (f g : R[X]) (d : ℕ) :
    bezout (f.map φ) (g.map φ) d = φ.mapMatrix (bezout f g d) := by
  ext i j
  simp [bezout_apply]

/-- The summand of a Bézout coefficient changes sign under `k ↦ i + j + 1 - k`, so its sums over
`range (min i j + 1)` and over `range (i + 1)` agree. -/
private theorem sum_range_min_add_one_eq (f g : R[X]) (i j : ℕ) :
    ∑ k ∈ Finset.range (min i j + 1),
        (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k)) =
      ∑ k ∈ Finset.range (i + 1),
        (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k)) := by
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij]
  rw [min_eq_right hij, ← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ i + 1),
    left_eq_add]
  refine Finset.sum_involution (fun k _ ↦ i + j + 1 - k) (fun k hk ↦ ?_)
    (fun k _ hne heq ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Ico] at hk
    rw [show i + j + 1 - (i + j + 1 - k) = k by omega]
    abel
  · exact hne (by rw [heq, sub_self])
  · rw [Finset.mem_Ico] at hk ⊢
    omega
  · rw [Finset.mem_Ico] at hk
    omega

/-- A Bézout coefficient sums over the `i + 1` indices `k ≤ i`. -/
theorem bezout_apply_eq_sum_range (f g : R[X]) (d : ℕ) (i j : Fin d) :
    bezout f g d i j = ∑ k ∈ Finset.range (i + 1),
      (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k)) :=
  sum_range_min_add_one_eq f g i j

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Exchanging the two polynomials changes the sign of the Bézout matrix. -/
theorem bezout_comm (f g : R[X]) (d : ℕ) : bezout g f d = -bezout f g d := by
  ext i j
  simp only [bezout_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem bezout_self (f : R[X]) (d : ℕ) : bezout f f d = 0 := by
  ext i j
  simp only [bezout_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

theorem bezout_smul_left (c : R) (f g : R[X]) (d : ℕ) :
    bezout (c • f) g d = c • bezout f g d := by
  ext i j
  simp only [bezout_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

theorem bezout_smul_right (c : R) (f g : R[X]) (d : ℕ) :
    bezout f (c • g) d = c • bezout f g d := by
  ext i j
  simp only [bezout_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring

/-- The coefficients of `divX^[j + 1] f * g - divX^[j + 1] g * f` are the Bézout coefficients
`b_{ij}`, for all natural numbers `i, j`. -/
theorem coeff_iterate_divX_succ_mul_sub (f g : R[X]) (i j : ℕ) :
    (divX^[j + 1] f * g - divX^[j + 1] g * f).coeff i =
      ∑ k ∈ Finset.range (min i j + 1),
        (f.coeff (i + j + 1 - k) * g.coeff k - f.coeff k * g.coeff (i + j + 1 - k)) := by
  rw [sum_range_min_add_one_eq, coeff_sub, mul_comm (divX^[j + 1] f),
    mul_comm (divX^[j + 1] g), coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ g.coeff a * (divX^[j + 1] f).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ f.coeff a * (divX^[j + 1] g).coeff b),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [coeff_iterate_divX, coeff_iterate_divX, show i - k + (j + 1) = i + j + 1 - k by omega]
  ring

/-- The column `j` of the Bézout matrix holds the coefficients of
`divX^[j + 1] f * g - divX^[j + 1] g * f`. -/
theorem bezout_apply_eq_coeff (f g : R[X]) (d : ℕ) (i j : Fin d) :
    bezout f g d i j = (divX^[j + 1] f * g - divX^[j + 1] g * f).coeff i :=
  (coeff_iterate_divX_succ_mul_sub f g i j).symm

/-- For `deg f, deg g ≤ d`, the polynomial `divX^[j + 1] f * g - divX^[j + 1] g * f` has degree
less than `d`. -/
theorem coeff_iterate_divX_succ_mul_sub_eq_zero {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) (j : ℕ) {i : ℕ} (hi : d ≤ i) :
    (divX^[j + 1] f * g - divX^[j + 1] g * f).coeff i = 0 := by
  rw [coeff_iterate_divX_succ_mul_sub]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [coeff_eq_zero_of_natDegree_lt (p := f) (n := i + j + 1 - k) (by omega),
    coeff_eq_zero_of_natDegree_lt (p := g) (n := i + j + 1 - k) (by omega), zero_mul, mul_zero,
    sub_zero]

/-- For `deg f, deg g ≤ d`, the column `j` of the Bézout matrix is the coefficient vector of
`divX^[j + 1] f * g - divX^[j + 1] g * f`. -/
theorem sum_monomial_bezout {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (j : Fin d) :
    ∑ i : Fin d, monomial i (bezout f g d i j) = divX^[j + 1] f * g - divX^[j + 1] g * f := by
  set P := divX^[j + 1] f * g - divX^[j + 1] g * f
  have hP : P.natDegree < d := by
    have := j.isLt
    have : P.natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦
      coeff_iterate_divX_succ_mul_sub_eq_zero hf hg j (by omega)
    omega
  simp only [bezout_apply_eq_coeff]
  exact (sum_fin (fun i a ↦ monomial i a) monomial_zero_right
    (degree_le_natDegree.trans_lt (by exact_mod_cast hP))).trans (sum_monomial_eq P)

/-- The differences `divX^[n] f * g - divX^[n] g * f` telescope against `X - Y`. -/
private theorem X_sub_Y_mul_sum_range (f g : R[X]) (n : ℕ) :
    (C X - Y) * ∑ j ∈ Finset.range n, C (divX^[j + 1] f * g - divX^[j + 1] g * f) * Y ^ j =
      ∑ j ∈ Finset.range n, C (C (g.coeff j) * f - C (f.coeff j) * g) * Y ^ j -
        C (divX^[n] f * g - divX^[n] g * f) * Y ^ n := by
  induction n with
  | zero => simp [mul_comm f g]
  | succ n ih =>
    have h : X * (divX^[n + 1] f * g - divX^[n + 1] g * f) =
        (divX^[n] f * g - divX^[n] g * f) + (C (g.coeff n) * f - C (f.coeff n) * g) := by
      rw [← iterate_divX_succ_mul_X_add_C n f, ← iterate_divX_succ_mul_X_add_C n g]
      ring
    have hC := congrArg (C : R[X] →+* R[X][Y]) h
    simp only [map_mul, map_add] at hC
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih + Y ^ n * hC

/-- The defining identity of the Bézout matrix: for `deg f, deg g ≤ d`,
`(X - Y) ∑_{i,j} b_{ij} X^i Y^j = f(X) g(Y) - f(Y) g(X)` in `R[X][Y]`. -/
theorem X_sub_Y_mul_sum_bezout {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) :
    (C X - Y) * ∑ i, ∑ j, CC (bezout f g d i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ) =
      C f * g.map C - f.map C * C g := by
  have hsum : ∑ i, ∑ j, CC (bezout f g d i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ) =
      ∑ j ∈ Finset.range d, C (divX^[j + 1] f * g - divX^[j + 1] g * f) * Y ^ j := by
    rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ C (divX^[j + 1] f * g - divX^[j + 1] g * f) * Y ^ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_monomial_bezout hf hg j, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have hfd : divX^[d] f = C (f.coeff d) := iterate_divX_eq_C_iff.2 hf
  have hgd : divX^[d] g = C (g.coeff d) := iterate_divX_eq_C_iff.2 hg
  have hmap : ∀ p : R[X], p.natDegree ≤ d →
      p.map C = ∑ j ∈ Finset.range (d + 1), C (C (p.coeff j)) * Y ^ j := fun p hp ↦ by
    simpa only [coeff_map] using
      (p.map C).as_sum_range_C_mul_X_pow' (natDegree_map_le.trans_lt (by omega))
  rw [hsum, X_sub_Y_mul_sum_range, hfd, hgd, hmap f hf, hmap g hg, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_range_succ (n := d), sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_sub, map_mul]; ring
  · simp only [map_sub, map_mul]
    ring

/-- The coefficient of `X^i Y^j` in `∑_{i,j} m_{ij} X^i Y^j` is `m_{ij}`. -/
private theorem coeff_coeff_sum_bivariate {d : ℕ} (M : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    ((∑ i', ∑ j', CC (M i' j') * C X ^ (i' : ℕ) * Y ^ (j' : ℕ)).coeff j).coeff
      i = M i j := by
  have hm : ∀ i' j' : Fin d, CC (M i' j') * C X ^ (i' : ℕ) * Y ^ (j' : ℕ) =
      monomial j' (monomial i' (M i' j')) := fun i' j' ↦ by
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  simp only [hm, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj]
  simp [apply_ite (fun p : R[X] ↦ p.coeff i), coeff_monomial, Finsupp.single_apply, Fin.val_inj]

/-- The identity `(X - Y) ∑ b_{ij} X^i Y^j = f(X) g(Y) - f(Y) g(X)` characterizes the Bézout
matrix among all `d × d` matrices, for `deg f, deg g ≤ d`. -/
theorem eq_bezout_iff {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    {M : Matrix (Fin d) (Fin d) R} :
    M = bezout f g d ↔
      (C X - Y) * ∑ i, ∑ j, CC (M i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ) =
        C f * g.map C - f.map C * C g := by
  refine ⟨fun h ↦ h ▸ X_sub_Y_mul_sum_bezout hf hg, fun h ↦ ?_⟩
  rw [← X_sub_Y_mul_sum_bezout hf hg, ← sub_eq_zero, ← mul_sub] at h
  set D := (∑ i, ∑ j, CC (M i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ)) -
    ∑ i, ∑ j, CC (bezout f g d i j) * C X ^ (i : ℕ) * Y ^ (j : ℕ) with hD
  have h' : (Y - C X) * D = 0 := by linear_combination -h
  rw [(monic_X_sub_C (X : R[X])).mul_right_eq_zero_iff, hD, sub_eq_zero] at h'
  ext i j
  rw [← coeff_coeff_sum_bivariate M, h', coeff_coeff_sum_bivariate]

/-- The upper triangular matrix `(p_{d+m-j})_{m,j<d}` that reduces the Sylvester matrix to the
Bézout matrix. -/
private noncomputable def sylvesterReduction (p : R[X]) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun m j ↦ (divX^[d - j] p).coeff m

private theorem det_sylvesterReduction {p : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    (sylvesterReduction p d).det = p.coeff d ^ d := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [sylvesterReduction, Matrix.of_apply, coeff_iterate_divX]
    rw [Finset.prod_congr rfl fun j _ ↦ by rw [show (j : ℕ) + (d - j) = d by omega],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro m j hjm
    simp only [sylvesterReduction, Matrix.of_apply, coeff_iterate_divX]
    exact coeff_eq_zero_of_natDegree_lt (by have : (j : ℕ) < m := hjm; omega)

/-- `∑_{a<d} (Xᵃ q)_n c_a` is the coefficient of `Xⁿ` in `(∑_{a<d} c_a Xᵃ) q`. -/
private theorem sum_coeff_X_pow_mul (q : R[X]) {d : ℕ} (c : Fin d → R) (n : ℕ) :
    ∑ a : Fin d, (X ^ (a : ℕ) * q).coeff n * c a =
      ((∑ a : Fin d, monomial a (c a)) * q).coeff n := by
  rw [Finset.sum_mul, finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, mul_comm]

/-- The Sylvester matrix times `[[U f, 0], [-U g, 1]]` is block upper triangular, with the
Bézout matrix (columns reversed) and `U f` on the diagonal. -/
private theorem sylvester_mul_fromBlocks {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) :
    (sylvester f g d d).submatrix finSumFinEquiv finSumFinEquiv *
        Matrix.fromBlocks (sylvesterReduction f d) 0 (-sylvesterReduction g d) 1 =
      Matrix.fromBlocks ((bezout f g d).submatrix id Fin.revPerm)
        (Matrix.of fun i j ↦ (X ^ (j : ℕ) * f).coeff i) 0 (sylvesterReduction f d) := by
  have hsum (p : R[X]) (hp : p.natDegree ≤ d) (j : Fin d) :
      ∑ a : Fin d, monomial a ((divX^[d - j] p).coeff a) = divX^[d - j] p := by
    have hd := natDegree_iterate_divX_le (d - j) p
    have hdeg : (divX^[d - j] p).natDegree < d := by omega
    exact (sum_fin (fun i a ↦ monomial i a) monomial_zero_right
      (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg))).trans (sum_monomial_eq _)
  set e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
  set N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) R :=
    Matrix.fromBlocks (sylvesterReduction f d) 0 (-sylvesterReduction g d) 1
  have hs : ∀ x a, (sylvester f g d d).submatrix e e x (Sum.inl a) =
      (X ^ (a : ℕ) * g).coeff (e x) := fun x a ↦ by
    simp only [Matrix.submatrix_apply, sylvester_eq_coeff_X_pow_mul hf hg, Matrix.of_apply, e,
      finSumFinEquiv_apply_left, Fin.addCases_left]
  have hs' : ∀ x b, (sylvester f g d d).submatrix e e x (Sum.inr b) =
      (X ^ (b : ℕ) * f).coeff (e x) := fun x b ↦ by
    simp only [Matrix.submatrix_apply, sylvester_eq_coeff_X_pow_mul hf hg, Matrix.of_apply, e,
      finSumFinEquiv_apply_right, Fin.addCases_right]
  -- The first `d` columns of the product are those of `divX^[d - j] f * g - divX^[d - j] g * f`,
  -- the last `d` those of `X ^ j * f`.
  have hcol : ∀ x j, ((sylvester f g d d).submatrix e e * N) x (Sum.inl j) =
      (divX^[d - j] f * g - divX^[d - j] g * f).coeff (e x) := fun x j ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, hs, hs', N, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁, sylvesterReduction, Matrix.of_apply, Matrix.neg_apply,
      mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, sum_coeff_X_pow_mul,
      hsum f hf, hsum g hg, coeff_sub]
  have hcol' : ∀ x j, ((sylvester f g d d).submatrix e e * N) x (Sum.inr j) =
      (X ^ (j : ℕ) * f).coeff (e x) := fun x j ↦ by
    rw [← hs']
    simp [Matrix.mul_apply, Fintype.sum_sum_type, N, Matrix.one_apply]
  have hd : ∀ j : Fin d, d - j = (Fin.rev j : ℕ) + 1 := fun j ↦ by
    rw [Fin.val_rev]; omega
  ext (i | i) (j | j)
  · rw [hcol, hd, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, id, Fin.revPerm_apply,
      bezout_apply_eq_coeff]
    simp [e]
  · rw [hcol', Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    simp [e]
  · rw [hcol, hd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact coeff_iterate_divX_succ_mul_sub_eq_zero hf hg _ (by simp [e])
  · have he : ((e (Sum.inr i) : Fin (d + d)) : ℕ) = d + i := by
      simp only [e, finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [hcol', Matrix.fromBlocks_apply₂₂, he, coeff_X_pow_mul']
    simp only [sylvesterReduction, Matrix.of_apply, coeff_iterate_divX]
    split_ifs with h
    · congr 1
      omega
    · omega

/-- Multiplied by `f_d ^ d`, the determinant of the Bézout matrix with its columns reversed is the
resultant. -/
private theorem resultant_mul_coeff_pow {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d)
    (hg : g.natDegree ≤ d) :
    resultant f g d d * f.coeff d ^ d =
      ((bezout f g d).submatrix id Fin.revPerm).det * f.coeff d ^ d := by
  have hN : (Matrix.fromBlocks (sylvesterReduction f d) 0 (-sylvesterReduction g d) 1).det =
      f.coeff d ^ d := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, det_sylvesterReduction hf]
  rw [resultant, ← Matrix.det_submatrix_equiv_self finSumFinEquiv, ← hN, ← Matrix.det_mul,
    sylvester_mul_fromBlocks hf hg, Matrix.det_fromBlocks_zero₂₁, det_sylvesterReduction hf, hN]

/-- The determinant of the Bézout matrix is the resultant up to the sign
`(-1) ^ (d (d - 1) / 2)`: for `deg f, deg g ≤ d`,
`det (bezout f g d) = (-1) ^ (d (d - 1) / 2) * resultant f g d d`. For `f, g` of degree exactly
`d`, the right side is `(-1) ^ (d (d - 1) / 2) * resultant f g`. -/
theorem det_bezout {f g : R[X]} {d : ℕ} (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (bezout f g d).det = (-1) ^ (d * (d - 1) / 2) * resultant f g d d := by
  -- Replace `f` by `f + T X^d` over `R[T]`, whose coefficient of `X^d` is regular.
  set F : R[X][X] := f.map C + monomial d X
  set G : R[X][X] := g.map C
  have hF : F.natDegree ≤ d :=
    (natDegree_add_le _ _).trans (max_le (natDegree_map_le.trans hf) (natDegree_monomial_le _))
  have hG : G.natDegree ≤ d := natDegree_map_le.trans hg
  have hreg : IsRegular (F.coeff d ^ d) := by
    have : F.coeff d = X + C (f.coeff d) := by
      simp only [F, coeff_add, coeff_map, coeff_monomial_same, add_comm]
    rw [this]
    exact (monic_X_add_C _).isRegular.pow d
  have h := hreg.right (resultant_mul_coeff_pow hF hG)
  rw [Matrix.det_permute', Fin.sign_revPerm] at h
  set φ : R[X] →+* R := evalRingHom 0
  have hφC : φ.comp C = RingHom.id R := RingHom.ext fun r ↦ by simp [φ]
  have hFφ : F.map φ = f := by
    simp only [F, Polynomial.map_add, map_map, map_monomial, φ, coe_evalRingHom, eval_X]
    rw [hφC, map_id, monomial_zero_right, add_zero]
  have hGφ : G.map φ = g := by
    rw [map_map, hφC, map_id]
  have h' := congrArg φ h
  rw [← resultant_map_map, hFφ, hGφ, map_mul, RingHom.map_det, ← bezout_map, hFφ, hGφ] at h'
  rw [h', ← mul_assoc, Nat.choose_two_right]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, map_pow, map_neg, map_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Over a domain, coprime polynomials `f` of degree `d` and `g` of degree at most `d` have a
Bézout matrix of nonzero determinant. -/
theorem det_bezout_ne_zero [IsDomain R] {f g : R[X]} {d : ℕ} (hf : f.natDegree = d)
    (hg : g.natDegree ≤ d) (h : IsCoprime f g) : (bezout f g d).det ≠ 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
  have hres := resultant_add_right_deg (f := f) (g := g) (m := d) (n := g.natDegree) (k := k) le_rfl
  rw [← hk] at hres
  have hlc : f.coeff d ^ k ≠ 0 := by
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [show k = 0 by simp at hf; omega, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (hf ▸ leadingCoeff_ne_zero.2 hf0)
  have hfg := resultant_ne_zero f g h
  rw [hf] at hfg
  rw [det_bezout hf.le hg, hres]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (mul_ne_zero hlc hfg)

end CommRing

section Field

variable {K : Type*} [Field K]

/-- For `deg g ≤ deg f`, the column `j` of the Bézout matrix of `f` and `g` at size `deg f` holds
the coefficients of the remainder of `divX^[j + 1] f * g` modulo `f`. -/
theorem bezout_apply_eq_coeff_mul_mod {f g : K[X]} (hg : g.natDegree ≤ f.natDegree)
    (i j : Fin f.natDegree) :
    bezout f g f.natDegree i j = (divX^[j + 1] f * g % f).coeff i := by
  have hf : f ≠ 0 := by
    rintro rfl
    simpa using i.isLt
  -- `divX^[j + 1] f * g - divX^[j + 1] g * f` has degree less than `deg f` and is congruent to
  -- `divX^[j + 1] f * g` modulo `f`, so it is the remainder.
  have hP : (divX^[j + 1] f * g - divX^[j + 1] g * f).degree < f.degree := by
    rw [degree_eq_natDegree hf, degree_lt_iff_coeff_zero]
    exact fun m hm ↦ coeff_iterate_divX_succ_mul_sub_eq_zero le_rfl hg j (by exact_mod_cast hm)
  rw [bezout_apply_eq_coeff, mod_eq_of_dvd_sub (p₂ := divX^[j + 1] f * g - divX^[j + 1] g * f)
    ⟨divX^[j + 1] g, by ring⟩, (mod_eq_self_iff hf).2 hP]

end Field

end Polynomial

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.GradedAlgebra.Lefschetz.Basic
import TauCeti.Combinatorics.NonintersectingPaths.Binomial.Hankel
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Hodge–Riemann relations for a truncated polynomial algebra in two variables

For natural numbers `a` and `b`, let `T = K[x, y] / (x ^ (a + 1), y ^ (b + 1))` over a field `K`,
graded by total degree, with top degree `a + b` and degree functional `deg (x ^ a * y ^ b) = 1`.
We prove that the degree-one class `ℓ = x + y` satisfies the hard Lefschetz property in
characteristic zero and the Hodge–Riemann relations over a linearly ordered field: for
`2 * q ≤ a + b`, multiplication by `ℓ ^ (a + b - 2 * q)` maps degree `q` bijectively onto degree
`a + b - q`, and the signed form `(u, v) ↦ (-1) ^ q * deg (ℓ ^ (a + b - 2 * q) * u * v)` is
positive definite on the kernel of multiplication by `ℓ ^ (a + b - 2 * q + 1)` in degree `q`.

This algebra is the tensor product of the Poincaré duality algebras `K[x] / (x ^ (a + 1))` and
`K[y] / (y ^ (b + 1))`. Decomposing two algebras satisfying the Hodge–Riemann relations into
primitive pieces reduces the Hodge–Riemann relations for their tensor product to this case.

## Main definitions

* `TauCeti.TruncatedBivariate K a b`: the algebra `K[x, y] / (x ^ (a + 1), y ^ (b + 1))`.
* `TauCeti.TruncatedBivariate.grading`: the span of the monomials of total degree `n`.
* `TauCeti.TruncatedBivariate.deg`: the coefficient of `x ^ a * y ^ b`.
* `TauCeti.TruncatedBivariate.lefschetzClass`: the degree-one class `x + y`.

## Main results

* `TauCeti.TruncatedBivariate.finrank_grading_le` and
  `TauCeti.TruncatedBivariate.finrank_grading_of_le`: the degree-`n` piece has dimension at most
  `min a n + 1 - (n - b)`, with equality `q + 1` for `q ≤ min a b`.
* `TauCeti.TruncatedBivariate.powMul_bijective`: hard Lefschetz for `x + y`.
* `TauCeti.TruncatedBivariate.posDef_restrict_primitive`: the Hodge–Riemann relations for
  `x + y`.

## Implementation notes

Put `m = min a b`. For `q ≤ m`, the monomials `x ^ i * y ^ (q - i)` with `i ≤ q` form a basis
of the degree-`q` piece, and they pair under the signed form by `(-1) ^ q` times the binomial
Hankel matrix `(C(a + b - 2 * q, a - i - j))_{i, j}`, whose determinant has sign
`(-1) ^ (q * (q + 1) / 2)` by `TauCeti.det_choose_hankel_sign`. Hence the form is nondegenerate
in characteristic zero, and over a linearly ordered field its negative index of inertia has the
parity of `(q + 1) / 2`. Splitting off the image of multiplication by `ℓ`,
whose complement is the one-dimensional primitive space, determines the negative index as
`(q + 1) / 2` by induction and makes the primitive form positive. For `m < q`, the dimensions
are constant from degree `m` to degree `a + b - m`, so the primitive space vanishes by
`TauCeti.Lefschetz.primitive_eq_bot_of_finrank_le`.

## References

* K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), 381–452, Lemma 7.8.
-/

public noncomputable section

open MvPolynomial Module Function TauCeti.Lefschetz

namespace TauCeti

/-- The monomial ideal `(x ^ (a + 1), y ^ (b + 1))` of `K[x, y]`, where `x = X 0` and
`y = X 1`. -/
def TruncatedBivariate.ideal (K : Type*) [CommRing K] (a b : ℕ) :
    Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 0 ^ (a + 1), X 1 ^ (b + 1)}

/-- The truncated polynomial algebra `K[x, y] / (x ^ (a + 1), y ^ (b + 1))`. -/
abbrev TruncatedBivariate (K : Type*) [CommRing K] (a b : ℕ) : Type _ :=
  MvPolynomial (Fin 2) K ⧸ TruncatedBivariate.ideal K a b

namespace TruncatedBivariate

section CommRing

variable (K : Type*) [CommRing K] (a b : ℕ)

theorem ideal_def : ideal K a b = Ideal.span {X 0 ^ (a + 1), X 1 ^ (b + 1)} := (rfl)

variable {K a b}

/-- The class of the first variable. -/
def x : TruncatedBivariate K a b := Ideal.Quotient.mk _ (X 0)

/-- The class of the second variable. -/
def y : TruncatedBivariate K a b := Ideal.Quotient.mk _ (X 1)

theorem x_def : (x : TruncatedBivariate K a b) = Ideal.Quotient.mk _ (X 0) := (rfl)

theorem y_def : (y : TruncatedBivariate K a b) = Ideal.Quotient.mk _ (X 1) := (rfl)

/-- Powers of `x` above `a` vanish. -/
theorem x_pow_eq_zero {i : ℕ} (h : a < i) : (x : TruncatedBivariate K a b) ^ i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [x_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, show a + k + 1 = a + 1 + k by omega,
    pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-- Powers of `y` above `b` vanish. -/
theorem y_pow_eq_zero {j : ℕ} (h : b < j) : (y : TruncatedBivariate K a b) ^ j = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [y_def, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, show b + k + 1 = b + 1 + k by omega,
    pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

/-- A monomial in `x` and `y` is the class of the corresponding monomial of `K[x, y]`. -/
theorem x_pow_mul_y_pow (i j : ℕ) :
    (x : TruncatedBivariate K a b) ^ i * y ^ j =
      Ideal.Quotient.mk _ (monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1) := by
  rw [x_def, y_def, ← map_pow, ← map_pow, ← map_mul, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul]

variable (K a b)

/-- The coefficients of the monomials `x ^ i * y ^ j` with `i ≤ a` and `j ≤ b` vanish on the
ideal `(x ^ (a + 1), y ^ (b + 1))`. -/
private theorem coeff_eq_zero_of_mem_ideal {p : MvPolynomial (Fin 2) K} (hp : p ∈ ideal K a b)
    {m : Fin 2 →₀ ℕ} (ha : m 0 ≤ a) (hb : m 1 ≤ b) : p.coeff m = 0 := by
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hp
  have h0 : ¬Finsupp.single (0 : Fin 2) (a + 1) ≤ m := fun h ↦ by
    have := h 0
    simp only [Finsupp.single_eq_same] at this
    omega
  have h1 : ¬Finsupp.single (1 : Fin 2) (b + 1) ≤ m := fun h ↦ by
    have := h 1
    simp only [Finsupp.single_eq_same] at this
    omega
  simp only [X_pow_eq_monomial, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
    coeff_mul_monomial', h0, h1, ite_false, add_zero]

/-- The degree functional, the coefficient of `x ^ a * y ^ b`. -/
def deg : TruncatedBivariate K a b →ₗ[K] K :=
  ((ideal K a b).restrictScalars K).liftQ (lcoeff K (Finsupp.single 0 a + Finsupp.single 1 b))
      (fun _ hp ↦ coeff_eq_zero_of_mem_ideal K a b hp (by simp) (by simp)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv K (ideal K a b)).symm.toLinearMap

/-- The degree of a class is the coefficient of `x ^ a * y ^ b` of any representative. -/
@[simp] theorem deg_mk (p : MvPolynomial (Fin 2) K) :
    deg K a b (Ideal.Quotient.mk _ p) = p.coeff (Finsupp.single 0 a + Finsupp.single 1 b) :=
  (rfl)

variable {K a b}

/-- The degree of a monomial is `1` for `x ^ a * y ^ b` and `0` otherwise. -/
@[simp] theorem deg_x_pow_mul_y_pow (i j : ℕ) :
    deg K a b (x ^ i * y ^ j) = if i = a ∧ j = b then 1 else 0 := by
  classical
  rw [x_pow_mul_y_pow, deg_mk, coeff_monomial]
  refine if_congr ⟨fun h ↦ ⟨by simpa using (DFunLike.congr_fun h 0).symm,
    by simpa using (DFunLike.congr_fun h 1).symm⟩, ?_⟩ rfl rfl
  rintro ⟨rfl, rfl⟩
  rfl

variable (K a b)

/-- The degree-`n` piece: the span of the monomials `x ^ i * y ^ j` with `i + j = n`. -/
def grading (n : ℕ) : Submodule K (TruncatedBivariate K a b) :=
  Submodule.span K ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' (Finset.antidiagonal n : Set (ℕ × ℕ)))

theorem grading_def (n : ℕ) :
    grading K a b n =
      Submodule.span K
        ((fun p : ℕ × ℕ ↦ x ^ p.1 * y ^ p.2) '' (Finset.antidiagonal n : Set (ℕ × ℕ))) :=
  (rfl)

variable {K a b}

/-- A monomial lies in the piece of its total degree. -/
theorem x_pow_mul_y_pow_mem_grading (i j : ℕ) :
    (x : TruncatedBivariate K a b) ^ i * y ^ j ∈ grading K a b (i + j) :=
  Submodule.subset_span ⟨(i, j), by simp, rfl⟩

instance : SetLike.GradedMul (grading K a b) where
  mul_mem {i j} u v hu hv := by
    have : grading K a b i * grading K a b j ≤ grading K a b (i + j) := by
      rw [grading_def, grading_def, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨p', hp', rfl⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hp'
      dsimp only
      have he : x ^ p.1 * y ^ p.2 * (x ^ p'.1 * y ^ p'.2) =
          (x : TruncatedBivariate K a b) ^ (p.1 + p'.1) * y ^ (p.2 + p'.2) := by ring
      rw [he, ← hp, ← hp', add_add_add_comm]
      exact x_pow_mul_y_pow_mem_grading _ _
    exact this (Submodule.mul_mem_mul hu hv)

instance (n : ℕ) : Module.Finite K (grading K a b n) :=
  Module.Finite.span_of_finite K ((Finset.antidiagonal n).finite_toSet.image _)

variable (K a b)

/-- The degree-one class `x + y`. -/
def lefschetzClass : grading K a b 1 :=
  ⟨x + y, add_mem (by simpa using x_pow_mul_y_pow_mem_grading (K := K) (a := a) (b := b) 1 0)
    (by simpa using x_pow_mul_y_pow_mem_grading (K := K) (a := a) (b := b) 0 1)⟩

@[simp] theorem coe_lefschetzClass :
    (lefschetzClass K a b : TruncatedBivariate K a b) = x + y := (rfl)

end CommRing

section Field

variable {K : Type*} [Field K] {a b : ℕ}

/-- The degree-`n` piece is spanned by the monomials `x ^ i * y ^ (n - i)` with
`n - b ≤ i ≤ min a n`, so its dimension is at most `min a n + 1 - (n - b)`. -/
theorem finrank_grading_le (n : ℕ) :
    finrank K (grading K a b n) ≤ min a n + 1 - (n - b) := by
  classical
  set s := (Finset.Icc (n - b) (min a n)).image fun i ↦ (x : TruncatedBivariate K a b) ^ i *
    y ^ (n - i)
  have hle : grading K a b n ≤ Submodule.span K (s : Set (TruncatedBivariate K a b)) := by
    rw [grading_def, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij
    dsimp only
    by_cases hi : a < i
    · rw [x_pow_eq_zero hi, zero_mul]
      exact zero_mem _
    by_cases hj : b < j
    · rw [y_pow_eq_zero hj, mul_zero]
      exact zero_mem _
    refine Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, ?_, ?_⟩))
    · rw [Finset.mem_Icc]
      omega
    · rw [show n - i = j by omega]
  have h1 := Submodule.finrank_mono hle
  have h2 : finrank K (Submodule.span K (s : Set (TruncatedBivariate K a b))) ≤ s.card :=
    finrank_span_finset_le_card s
  have h3 : s.card ≤ (Finset.Icc (n - b) (min a n)).card := Finset.card_image_le
  rw [Nat.card_Icc] at h3
  omega

/-- Pairing two monomials of degree `q ≤ min a b` against `(x + y) ^ (a + b - 2 * q)` and taking
the degree gives the binomial coefficient `C(a + b - 2 * q, a - i - j)`, and zero if `a < i + j`. -/
private theorem deg_add_pow_mul {q i j : ℕ} (hi : i ≤ q) (hj : j ≤ q) (hqa : q ≤ a)
    (hqb : q ≤ b) :
    deg K a b ((x + y) ^ (a + b - 2 * q) * (x ^ i * y ^ (q - i) * (x ^ j * y ^ (q - j)))) =
      ((if i + j ≤ a then ((a + b - 2 * q).choose (a - (i + j)) : ℤ) else 0 : ℤ) : K) := by
  have hm : (x : TruncatedBivariate K a b) ^ i * y ^ (q - i) * (x ^ j * y ^ (q - j)) =
      x ^ (i + j) * y ^ (2 * q - (i + j)) := by
    rw [show 2 * q - (i + j) = q - i + (q - j) by omega]
    ring
  have hterm (k : ℕ) (hk : k ∈ Finset.range (a + b - 2 * q + 1)) :
      deg K a b (x ^ k * y ^ (a + b - 2 * q - k) *
        ((a + b - 2 * q).choose k : TruncatedBivariate K a b) *
        (x ^ (i + j) * y ^ (2 * q - (i + j)))) =
      if k = a - (i + j) then (if i + j ≤ a then ((a + b - 2 * q).choose k : K) else 0) else 0 := by
    rw [Finset.mem_range] at hk
    have he : (x : TruncatedBivariate K a b) ^ k * y ^ (a + b - 2 * q - k) *
        ((a + b - 2 * q).choose k : TruncatedBivariate K a b) *
        (x ^ (i + j) * y ^ (2 * q - (i + j))) = ((a + b - 2 * q).choose k : K) •
          (x ^ (k + (i + j)) * y ^ (a + b - 2 * q - k + (2 * q - (i + j)))) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      ring
    rw [he, map_smul, deg_x_pow_mul_y_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr (by omega) rfl rfl
  rw [hm, add_pow, Finset.sum_mul, map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hs : i + j ≤ a
  · by_cases hN : a - (i + j) < a + b - 2 * q + 1
    · simp [hs, Finset.mem_range.mpr hN]
    · have hc : (a + b - 2 * q).choose (a - (i + j)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hs, Finset.mem_range, hN, hc]
  · simp [hs]

/-- The Hankel sequence `k ↦ C(a + b - 2 * q, a - k)`, zero for `k > a`. -/
private abbrev hankelSeq (a b q : ℕ) (k : ℕ) : ℤ :=
  if k ≤ a then ((a + b - 2 * q).choose (a - k) : ℤ) else 0

/-- In the monomial basis of the degree-`q` piece for `q ≤ min a b`, the signed form is `(-1) ^ q`
times the binomial Hankel matrix. -/
private theorem toMatrix_form {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b)
    {e : Basis (Fin (q + 1)) K (grading K a b q)}
    (he : ∀ i, (e i : TruncatedBivariate K a b) = x ^ (i : ℕ) * y ^ (q - i)) :
    (form (lefschetzClass K a b) (deg K a b) (a + b) q).toMatrix e =
      (-1 : K) ^ q • (hankelMatrix (hankelSeq a b q) (q + 1)).map (Int.cast : ℤ → K) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, form_apply, he, he, coe_lefschetzClass,
    deg_add_pow_mul (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hqa hqb]
  simp only [Matrix.smul_apply, Matrix.map_apply, hankelMatrix_apply, smul_eq_mul]

/-- In the monomial basis, the Gram determinant of the signed form is the binomial Hankel
determinant: the sign `((-1) ^ q) ^ (q + 1)` is `1`. -/
private theorem det_toMatrix_form {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b)
    {e : Basis (Fin (q + 1)) K (grading K a b q)}
    (he : ∀ i, (e i : TruncatedBivariate K a b) = x ^ (i : ℕ) * y ^ (q - i)) :
    ((form (lefschetzClass K a b) (deg K a b) (a + b) q).toMatrix e).det =
      ((hankelDet (hankelSeq a b q) (q + 1) : ℤ) : K) := by
  rw [toMatrix_form hqa hqb he, Matrix.det_smul, Fintype.card_fin, ← pow_mul,
    (Nat.even_mul_succ_self q).neg_one_pow, one_mul, ← Int.cast_det, det_hankelMatrix]

/-- For `q ≤ min a b`, the monomials `x ^ i * y ^ (q - i)` with `i ≤ q` form a basis of the
degree-`q` piece: their coefficients survive in the quotient. -/
private theorem exists_basis {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    ∃ e : Basis (Fin (q + 1)) K (grading K a b q),
      ∀ i, (e i : TruncatedBivariate K a b) = x ^ (i : ℕ) * y ^ (q - i) := by
  classical
  set m : Fin (q + 1) → Fin 2 →₀ ℕ := fun i ↦ Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (q - i)
  set v : Fin (q + 1) → TruncatedBivariate K a b := fun i ↦ x ^ (i : ℕ) * y ^ (q - i)
  have hm : Function.Injective m := fun i j h ↦ Fin.ext (by simpa [m] using DFunLike.congr_fun h 0)
  -- A vanishing combination of the monomials lifts to the ideal, whose relevant coefficients
  -- vanish.
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hmem : ∑ i, c i • monomial (m i) (1 : K) ∈ ideal K a b := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, map_sum]
      simpa only [map_smul, Ideal.Quotient.mkₐ_eq_mk, v, x_pow_mul_y_pow] using hc
    have h := coeff_eq_zero_of_mem_ideal K a b hmem (m := m j)
      (by simp [m]; omega) (by simp [m]; omega)
    simpa [coeff_sum, coeff_monomial, hm.eq_iff] using h
  have hspan : Submodule.span K (Set.range v) = grading K a b q := by
    rw [grading_def]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_antidiagonal, v]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(i, q - i), by omega, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      exact ⟨⟨i, by omega⟩, by dsimp only; rw [show q - i = j by omega]⟩
  exact ⟨(Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), fun i ↦ by simp [v]⟩

/-- For `q ≤ min a b`, the degree-`q` piece has dimension `q + 1`. -/
theorem finrank_grading_of_le {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    finrank K (grading K a b q) = q + 1 := by
  obtain ⟨e, -⟩ := exists_basis (K := K) hqa hqb
  simp [finrank_eq_card_basis e]

end Field

section CharZero

variable {K : Type*} [Field K] [CharZero K] {a b : ℕ}

/-- For `q ≤ min a b`, the signed form in degree `q` is nondegenerate: its Gram determinant in
the monomial basis is a nonzero binomial Hankel determinant. -/
private theorem nondegenerate_form {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    (form (lefschetzClass K a b) (deg K a b) (a + b) q).Nondegenerate := by
  obtain ⟨e, he⟩ := exists_basis (K := K) hqa hqb
  have hsign := det_choose_hankel_sign hqa hqb
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mpr ?_
  rw [det_toMatrix_form hqa hqb he, Int.cast_ne_zero]
  intro h
  simp [h] at hsign

/-- Hard Lefschetz in degree `q ≤ min a b`: the Lefschetz map is injective since the signed
form is nondegenerate, and its target has dimension at most `q + 1`. -/
private theorem powMul_bijective_of_le_min {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    Bijective (powMul (lefschetzClass K a b) q (a + b - q) (by omega)) := by
  have hd := finrank_grading_of_le (K := K) hqa hqb
  have hinj := powMul_injective_of_separatingLeft (by omega) (nondegenerate_form (K := K) hqa hqb).1
  have hle := finrank_grading_le (K := K) (a := a) (b := b) (a + b - q)
  have hge := LinearMap.finrank_le_finrank_of_injective hinj
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj⟩

/-- **Hard Lefschetz for `K[x, y] / (x ^ (a + 1), y ^ (b + 1))`** in characteristic zero. For
`2 * q ≤ a + b`, multiplication by `(x + y) ^ (a + b - 2 * q)` maps the degree-`q` piece
bijectively onto the degree-`(a + b - q)` piece. -/
theorem powMul_bijective {q : ℕ} (hq : 2 * q ≤ a + b) :
    Bijective (powMul (lefschetzClass K a b) q (a + b - q) (by omega)) := by
  rcases le_or_gt q (min a b) with hm | hm
  · exact powMul_bijective_of_le_min (hm.trans (min_le_left a b)) (hm.trans (min_le_right a b))
  -- Above `min a b` the dimensions are constant up to the complementary degree.
  have hd := finrank_grading_of_le (K := K) (min_le_left a b) (min_le_right a b)
  have hi := finrank_grading_le (K := K) (a := a) (b := b) q
  have hj := finrank_grading_le (K := K) (a := a) (b := b) (a + b - q)
  exact powMul_bijective_of_finrank_le (a := min a b) (b := a + b - min a b) hm.le (by omega)
    (by omega) (powMul_bijective_of_le_min (min_le_left a b) (min_le_right a b)).1 (by omega)
    (by omega)

end CharZero

section LinearOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b : ℕ}

/-- `(q + 1).choose 2 = q * (q + 1) / 2` has the parity of `(q + 1) / 2`. -/
private theorem choose_two_mod_two (q : ℕ) : (q + 1).choose 2 % 2 = (q + 1) / 2 % 2 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, show 1 + 1 = 2 from rfl]
    obtain ⟨k, hk | hk⟩ : ∃ k, q = 2 * k ∨ q = 2 * k + 1 := ⟨q / 2, by omega⟩ <;> subst hk <;>
      omega

/-- For `q ≤ min a b`, the negative index of inertia of the signed form has the parity of
`(q + 1) / 2`: the sign of the Gram determinant is that of the binomial Hankel determinant,
`(-1) ^ (q * (q + 1) / 2)`. -/
private theorem sigNeg_form_mod_two {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    sigNeg (form (lefschetzClass K a b) (deg K a b) (a + b) q).toQuadraticMap % 2 =
      (q + 1) / 2 % 2 := by
  obtain ⟨e, he⟩ := exists_basis (K := K) hqa hqb
  have hs := LinearMap.BilinForm.sign_det_toMatrix_eq_neg_one_pow_sigNeg e (isSymm_form _ _ _ _)
    (nondegenerate_form hqa hqb)
  rw [det_toMatrix_form hqa hqb he, sign_intCast] at hs
  have hpos : SignType.sign ((-1 : ℤ) ^ (q * (q + 1) / 2) *
      hankelDet (hankelSeq a b q) (q + 1)) = 1 := sign_pos (det_choose_hankel_sign hqa hqb)
  have ht : q * (q + 1) / 2 = (q + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  rw [sign_mul, sign_pow, sign_neg neg_one_lt_zero, hs, ← pow_add, ht,
    neg_one_pow_eq_one_iff_even (by decide), Nat.even_iff] at hpos
  rw [← choose_two_mod_two]
  omega

/-- For `q ≤ min a b`, the two indices of inertia of the signed form add up to `q + 1`. -/
private theorem sigPos_add_sigNeg_form {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    sigPos (form (lefschetzClass K a b) (deg K a b) (a + b) q).toQuadraticMap +
      sigNeg (form (lefschetzClass K a b) (deg K a b) (a + b) q).toQuadraticMap = q + 1 := by
  let := invertibleOfNonzero (two_ne_zero' K)
  rw [QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    ((LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff (isSymm_form _ _ _ _)).2
      (nondegenerate_form hqa hqb)), finrank_grading_of_le hqa hqb]

/-- For `q ≤ min a b`, the signed form in degree `q` has negative index `(q + 1) / 2`. In the
inductive step the degree-`(q + 1)` piece splits orthogonally into the image of multiplication
by `x + y`, carrying the negative of the degree-`q` form, and the one-dimensional primitive
space; the parity of the negative index then fixes the sign on the primitive space. -/
private theorem sigNeg_form {q : ℕ} (hqa : q ≤ a) (hqb : q ≤ b) :
    sigNeg (form (lefschetzClass K a b) (deg K a b) (a + b) q).toQuadraticMap = (q + 1) / 2 := by
  induction q with
  | zero =>
    have hs := sigPos_add_sigNeg_form (K := K) hqa hqb
    have hp := sigNeg_form_mod_two (K := K) hqa hqb
    omega
  | succ q ih =>
    have hqa' : q ≤ a := by omega
    have hqb' : q ≤ b := by omega
    have ih := ih hqa' hqb'
    have hs := sigPos_add_sigNeg_form (K := K) hqa' hqb'
    have hs' := sigPos_add_sigNeg_form (K := K) hqa hqb
    have hp' := sigNeg_form_mod_two (K := K) hqa hqb
    have hd := finrank_grading_of_le (K := K) hqa' hqb'
    have hd' := finrank_grading_of_le (K := K) hqa hqb
    have hl := powMul_bijective_of_le_min (K := K) hqa' hqb'
    have hsig := sigPos_sub_sigNeg_restrict_primitive_succ (deg := deg K a b) (by omega) hl
    have hdP := finrank_primitive_succ_add_finrank (by omega) hl
    -- Both indices on the one-dimensional primitive space are at most `1`.
    have hP := QuadraticForm.sigPos_add_sigNeg_add_radical
      (M := primitive (lefschetzClass K a b) (a + b) (q + 1))
      (Q := (form (lefschetzClass K a b) (deg K a b) (a + b) (q + 1)).toQuadraticMap.restrict
        (primitive (lefschetzClass K a b) (a + b) (q + 1)))
    omega

/-- **The Hodge–Riemann relations for `K[x, y] / (x ^ (a + 1), y ^ (b + 1))`**
(Adiprasito–Huh–Katz, Lemma 7.8). For `2 * q ≤ a + b`, the signed form
`(u, v) ↦ (-1) ^ q * deg ((x + y) ^ (a + b - 2 * q) * u * v)` is positive definite on the
primitive subspace of degree `q`, the kernel of multiplication by `(x + y) ^ (a + b - 2 * q + 1)`.
-/
theorem posDef_restrict_primitive {q : ℕ} (hq : 2 * q ≤ a + b) :
    ((form (lefschetzClass K a b) (deg K a b) (a + b) q).toQuadraticMap.restrict
      (primitive (lefschetzClass K a b) (a + b) q)).PosDef := by
  rcases le_or_gt q (min a b) with hm | hm
  · have hqa := hm.trans (min_le_left a b)
    have hqb := hm.trans (min_le_right a b)
    have hs := sigPos_add_sigNeg_form (K := K) hqa hqb
    have hn := sigNeg_form (K := K) hqa hqb
    have hd := finrank_grading_of_le (K := K) hqa hqb
    cases q with
    | zero =>
      -- In degree zero the whole form is positive definite.
      refine QuadraticMap.PosDef.restrict ?_ _
      rw [QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank]
      omega
    | succ q =>
      have hqa' : q ≤ a := by omega
      have hqb' : q ≤ b := by omega
      have hs' := sigPos_add_sigNeg_form (K := K) hqa' hqb'
      have hn' := sigNeg_form (K := K) hqa' hqb'
      have hd' := finrank_grading_of_le (K := K) hqa' hqb'
      rw [posDef_restrict_primitive_succ_iff hq (powMul_bijective_of_le_min (K := K) hqa' hqb')]
      omega
  -- Above `min a b` the primitive space vanishes.
  have hd := finrank_grading_of_le (K := K) (min_le_left a b) (min_le_right a b)
  have hi := finrank_grading_le (K := K) (a := a) (b := b) q
  have hP := primitive_eq_bot_of_finrank_le (a := min a b) (b := a + b - min a b) hm (by omega)
    (powMul_bijective_of_le_min (K := K) (min_le_left a b) (min_le_right a b)).1 (by omega)
  rw [show min a b + (a + b - min a b) = a + b by omega] at hP
  rw [hP]
  intro z hz
  exact absurd (Submodule.eq_zero_of_bot_submodule z) hz

end LinearOrderedField

end TruncatedBivariate

end TauCeti

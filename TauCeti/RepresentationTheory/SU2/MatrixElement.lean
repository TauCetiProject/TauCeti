/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.UnitaryModel
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# Matrix elements of the irreducible representations of `SU(2)`

The matrix element `D^j_{m'm}(g) = ⟪e_{m'}, T^j(g) e_m⟫` (`TauCeti.SU2.matrixElement`) is read in
the unitary model `TauCeti.SU2.unitaryModel d` of spin `j = d / 2`, whose `i`-th basis vector is
the normalized monomial `e_i = z₁^i z₂^{d-i} / √(i! (d - i)!)` with magnetic quantum number
`m = i - d / 2`. These are Wigner's `D`-functions in Edmonds's convention: the inner product is
conjugate linear in its first argument, so `D_{m'm}` is the conjugate of the matrix coefficient
`g ↦ ⟪T(g) e_m, e_{m'}⟫`.

Since `T(g)` substitutes `z₁ ↦ g₀₀ z₁ + g₁₀ z₂` and `z₂ ↦ g₀₁ z₁ + g₁₁ z₂`, the binomial
expansion of `(g₀₀ z₁ + g₁₀ z₂)^k (g₀₁ z₁ + g₁₁ z₂)^{d-k}` writes every matrix element as an
explicit polynomial in the four entries of `g` (`TauCeti.SU2.matrixElement_eq_entrySum`). This is
the formula from which the matrix elements in Euler angles and their expressions through Jacobi
and Legendre polynomials are computed. In spin `1/2` it recovers the defining representation. The
group law, unitarity and the action of the torus and of the centre `{±1}` on the matrix elements
follow from the corresponding properties of the unitary model.

## Main definitions

* `TauCeti.SU2.matrixElement`: the matrix element `D^j_{m'm}(g)` of spin `j = d / 2`.
* `TauCeti.SU2.entrySum`: the polynomial in the entries of a `2 × 2` matrix that computes it.

## Main results

* `TauCeti.SU2.unitaryModel_single`: the basis expansion `T(g) e_m = ∑_{m'} D_{m'm}(g) e_{m'}`.
* `TauCeti.SU2.matrixElement_eq_entrySum`: the explicit polynomial formula for `D^j_{m'm}(g)`.
* `TauCeti.SU2.matrixElement_spinHalf`: in spin `1/2` the matrix of `T(g)` is `g`.
* `TauCeti.SU2.matrixElement_mul`: the group law `D(gh) = D(g) D(h)`.
* `TauCeti.SU2.matrixElement_inv`: unitarity, `D_{m'm}(g⁻¹) = conj D_{mm'}(g)`.
* `TauCeti.SU2.sum_conj_matrixElement_mul_matrixElement`,
  `TauCeti.SU2.sum_matrixElement_mul_conj_matrixElement`: the columns and the rows of `D(g)` are
  orthonormal.
* `TauCeti.SU2.matrixElement_torusExp_pi_mul`: the centre element `-1` acts by `(-1)^d`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957, §4.1,
  (4.1.5), p. 54, (4.1.10), p. 55, and p. 56: the matrix elements and their spinor computation;
  (4.1.13), p. 56: spin one half; §4.2, (4.2.1), p. 59: the centre.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.1, p. 280, (3): the matrix elements as polynomials in the entries of `g`,
  in the opposite indexing.
-/

public section

open MvPolynomial Finset
open scoped InnerProductSpace Nat ComplexConjugate Real

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-- **The matrix element** `D^j_{m'm}(g) = ⟪e_{m'}, T^j(g) e_m⟫` of the unitary model of spin
`j = d / 2`, with `m' = i - d / 2` and `m = k - d / 2`. -/
noncomputable def matrixElement (i k : Fin (d + 1)) (g : SU2) : ℂ :=
  ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ

theorem matrixElement_def (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ :=
  (rfl)

/-- The matrix element `D_{m'm}(g)` is the `m'`-th coordinate of `T(g) e_m`. -/
theorem matrixElement_eq_apply (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = unitaryModel d g (EuclideanSpace.single k 1) i := by
  simp [matrixElement_def, EuclideanSpace.inner_single_left]

/-- **The basis expansion** `T(g) e_m = ∑_{m'} D_{m'm}(g) e_{m'}`. -/
theorem unitaryModel_single (g : SU2) (k : Fin (d + 1)) :
    unitaryModel d g (EuclideanSpace.single k 1) =
      ∑ i, matrixElement d i k g • EuclideanSpace.single i 1 := by
  conv_lhs => rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr (unitaryModel d g _)]
  simp [matrixElement_eq_apply]

/-- The matrix element is the conjugate of the matrix coefficient `g ↦ ⟪T(g) e_m, e_{m'}⟫`. -/
theorem matrixElement_eq_conj_matrixCoeff (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      conj (ContRepresentation.matrixCoeff (unitaryModel d) (continuous_unitaryModel d)
        (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) g) := by
  simp [matrixElement_def]

/-- **The entry polynomial** of the matrix elements: the polynomial
`∑_s √(i! (d - i)! j! (d - j)!) A₀₀^{s+i+j-d} A₀₁^{d-j-s} A₁₀^{d-i-s} A₁₁^s /
(s! (s + i + j - d)! (d - j - s)! (d - i - s)!)` in the entries of `A`, summed over the `s` for
which every exponent is a natural number. -/
noncomputable def entrySum (i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ s ∈ range (d + 1),
    if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
      ((√(i ! * (d - i)! * j ! * (d - j)!) /
          (s ! * (s + i + j - d)! * (d - j - s)! * (d - i - s)!) : ℝ) : ℂ) *
        A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
    else 0

theorem entrySum_def (i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j A = ∑ s ∈ range (d + 1),
      if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
        ((√(i ! * (d - i)! * j ! * (d - j)!) /
            (s ! * (s + i + j - d)! * (d - j - s)! * (d - i - s)!) : ℝ) : ℂ) *
          A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
      else 0 :=
  (rfl)

/-- The coefficient of `z₁^i z₂^{k+l-i}` in `(a z₁ + b z₂)^k (c z₁ + e z₂)^l`. -/
private theorem coeff_linearForm_pow_mul_linearForm_pow (a b c e : ℂ) (k l i : ℕ) :
    ((C a * X 0 + C b * X 1) ^ k * (C c * X 0 + C e * X 1) ^ l : MvPolynomial (Fin 2) ℂ).coeff
        (Finsupp.single 0 i + Finsupp.single 1 (k + l - i)) =
      ∑ x ∈ (range (k + 1) ×ˢ range (l + 1)).filter (fun x ↦ x.1 + x.2 = i),
        (a ^ x.1 * b ^ (k - x.1) * k.choose x.1) * (c ^ x.2 * e ^ (l - x.2) * l.choose x.2) := by
  rw [C_mul_X_add_C_mul_X_pow, C_mul_X_add_C_mul_X_pow, sum_mul_sum, ← sum_product', sum_filter,
    coeff_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [mem_product, mem_range, mem_range] at hx
  rw [monomial_mul_monomial, coeff_monomial, add_add_add_comm, ← Finsupp.single_add,
    ← Finsupp.single_add]
  refine if_congr ?_ rfl rfl
  simp [Finsupp.ext_iff, Fin.forall_fin_two]
  omega

/-- In binary forms, the weight-basis model sends `z₁^k z₂^{d-k}` to
`(g₀₀ z₁ + g₁₀ z₂)^k (g₀₁ z₁ + g₁₁ z₂)^{d-k}`. -/
private theorem toBinaryForm_symPowerModel_single (g : SU2) (k : Fin (d + 1)) :
    toBinaryForm d (symPowerModel d g (EuclideanSpace.single k 1)) =
      (C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * X 0 +
          C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * X 1) ^ (k : ℕ) *
        (C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * X 0 +
          C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) * X 1) ^ (d - k) := by
  rw [toBinaryForm_symPowerModel, toBinaryForm_single,
    polynomialMonomial_of_le (Nat.sub_le _ _), Nat.sub_sub_self k.is_le, map_mul, map_pow,
    map_pow, polynomialAction_X, polynomialAction_X, Fin.sum_univ_two, Fin.sum_univ_two]

/-- The coefficients of `entrySum`, read off the expansion of
`(A₀₀ z₁ + A₁₀ z₂)^k (A₀₁ z₁ + A₁₁ z₂)^{d-k}`: the term of index `s` is the coefficient of
`A₀₀^p A₁₀^{k-p} A₀₁^q A₁₁^{d-k-q}` with `p = s + i + k - d` and `q = d - k - s`. -/
private theorem entrySum_eq_sum_filter {i k : ℕ} (hk : k ≤ d)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i k A = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      ∑ x ∈ (range (k + 1) ×ˢ range (d - k + 1)).filter (fun x ↦ x.1 + x.2 = i),
        (A 0 0 ^ x.1 * A 1 0 ^ (k - x.1) * k.choose x.1) *
          (A 0 1 ^ x.2 * A 1 1 ^ (d - k - x.2) * (d - k).choose x.2) := by
  rw [entrySum_def, ← sum_filter, mul_sum]
  refine sum_nbij' (fun s ↦ (s + i + k - d, d - k - s)) (fun x ↦ d - k - x.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_range, mem_product] at hs ⊢
    omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_product] at hx ⊢
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    omega
  · intro x hx
    simp only [mem_filter, mem_range, mem_product] at hx
    ext <;> simp only <;> omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    have hp : k - (s + i + k - d) = d - i - s := by omega
    have hq : d - k - (d - k - s) = s := by omega
    have key : (√(i ! * (d - i)! * k ! * (d - k)!) /
        (s ! * (s + i + k - d)! * (d - k - s)! * (d - i - s)!) : ℝ) =
        √(i ! * (d - i)!) / √(k ! * (d - k)!) *
          (k.choose (s + i + k - d) * (d - k).choose (d - k - s) : ℕ) := by
      have hv : √(k ! * (d - k)! : ℝ) ^ 2 = k ! * (d - k)! := Real.sq_sqrt (by positivity)
      have hv0 : √(k ! * (d - k)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      rw [Nat.cast_mul, Nat.cast_choose ℝ (by omega : s + i + k - d ≤ k),
        Nat.cast_choose ℝ (Nat.sub_le _ _), hp, hq,
        show (i ! * (d - i)! * k ! * (d - k)! : ℝ) = (i ! * (d - i)!) * (k ! * (d - k)!) by ring,
        Real.sqrt_mul (by positivity)]
      field_simp
      rw [hv]
    simp only [hp, hq, key]
    push_cast
    ring

/-- **The explicit polynomial formula**: `D^j_{m'm}(g)` is the polynomial `entrySum` in the
four entries of `g`. -/
theorem matrixElement_eq_entrySum (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = entrySum d i k (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hn : ∀ l : Fin (d + 1), (monomialNorm d l : ℂ) = ((√(l ! * (d - l)!) : ℝ) : ℂ) :=
    fun l ↦ by rw [monomialNorm_def]
  rw [entrySum_eq_sum_filter d k.is_le, ← coeff_linearForm_pow_mul_linearForm_pow,
    Nat.add_sub_cancel' k.is_le, ← toBinaryForm_symPowerModel_single, coeff_toBinaryForm,
    matrixElement_eq_apply, unitaryModel_apply, monomialScale_apply, monomialScale_symm_single,
    map_smul, PiLp.smul_apply, smul_eq_mul, hn, hn, Complex.ofReal_div]
  ring

/-- **Spin one half is the defining representation.** In the order `i = 1, 0` of the magnetic
quantum numbers `m = 1/2, -1/2`, the matrix of `T^{1/2}(g)` is `g`. -/
theorem matrixElement_spinHalf (i j : Fin 2) (g : SU2) :
    matrixElement 1 i j g = (g : Matrix (Fin 2) (Fin 2) ℂ) (Fin.rev i) (Fin.rev j) := by
  rw [matrixElement_eq_entrySum]
  fin_cases i <;> fin_cases j <;> simp [entrySum_def, sum_range_succ]

/-! ### The group law, unitarity and the centre -/

/-- The matrix elements of the identity form the identity matrix. -/
@[simp]
theorem matrixElement_one (i j : Fin (d + 1)) :
    matrixElement d i j 1 = if i = j then 1 else 0 := by
  simp [matrixElement_def, EuclideanSpace.inner_single_left]

/-- **The group law** `D(gh) = D(g) D(h)`. -/
theorem matrixElement_mul (i j : Fin (d + 1)) (g h : SU2) :
    matrixElement d i j (g * h) = ∑ k, matrixElement d i k g * matrixElement d k j h := by
  rw [matrixElement_def, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    unitaryModel_single, map_sum, inner_sum]
  simp [inner_smul_right, matrixElement_def, mul_comm]

/-- **Unitarity**: `D_{m'm}(g⁻¹) = conj D_{mm'}(g)`. -/
theorem matrixElement_inv (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g⁻¹ = conj (matrixElement d j i g) := by
  rw [matrixElement_def, (isUnitary_unitaryModel d).inner_map_right, inv_inv, matrixElement_def,
    inner_conj_symm]

/-- The columns of `D(g)` are orthonormal. -/
theorem sum_conj_matrixElement_mul_matrixElement (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, conj (matrixElement d k i g) * matrixElement d k j g = if i = j then 1 else 0 := by
  simp_rw [← matrixElement_inv, ← matrixElement_mul, inv_mul_cancel, matrixElement_one]

/-- The rows of `D(g)` are orthonormal. -/
theorem sum_matrixElement_mul_conj_matrixElement (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, matrixElement d i k g * conj (matrixElement d j k g) = if i = j then 1 else 0 := by
  simp_rw [← matrixElement_inv, ← matrixElement_mul, mul_inv_cancel, matrixElement_one]

/-- The torus is diagonal in the matrix elements: `D_{m'm}(diag(e^{iθ}, e^{-iθ}))` is
`e^{2imθ}` when `m' = m` and `0` otherwise. -/
theorem matrixElement_torusExp (i j : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i j (torusExp θ) =
      if i = j then Complex.exp (2 * magneticWeight d i * θ * Complex.I) else 0 := by
  rw [matrixElement_def, unitaryModel_torusExp_single, inner_smul_right,
    EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- **The centre**: `torusExp π = -1` acts by `(-1)^d`. -/
theorem matrixElement_torusExp_pi_mul (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j (torusExp π * g) = (-1) ^ d * matrixElement d i j g := by
  have he : Complex.exp (2 * magneticWeight d i * π * Complex.I) = (-1) ^ d := by
    have : (2 * magneticWeight d i * π * Complex.I : ℂ) =
        (i : ℕ) * (2 * π * Complex.I) + d * -(π * Complex.I) := by
      rw [magneticWeight_def]
      push_cast
      ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_natCast_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  simp [matrixElement_mul, matrixElement_torusExp, he]

end SU2

end TauCeti

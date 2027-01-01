/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.UnitaryModel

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
follow from the corresponding properties of the unitary model. Since the centre acts by
`(-1)^d`, for even `d` the unitary model factors through the double cover `SU(2) → SO(3)`.

## Main definitions

* `TauCeti.SU2.matrixElement`: the matrix element `D^j_{m'm}(g)` of spin `j = d / 2`.
* `TauCeti.SU2.entrySum`: the polynomial in the entries of a `2 × 2` matrix that computes it.
* `TauCeti.SU2.repMatrix`: the matrix `D^j(g)` of the matrix elements.

## Main results

* `TauCeti.SU2.unitaryModel_single`: the basis expansion `T(g) e_m = ∑_{m'} D_{m'm}(g) e_{m'}`.
* `TauCeti.SU2.continuous_matrixElement`: the matrix elements are continuous.
* `TauCeti.SU2.matrixElement_eq_coeff_linearSubst`: `D^j_{m'm}(g)` as a rescaled coefficient of
  the binary form `(g₀₀ z₁ + g₁₀ z₂)^k (g₀₁ z₁ + g₁₁ z₂)^{d-k}`.
* `TauCeti.SU2.matrixElement_eq_entrySum`: the explicit polynomial formula for `D^j_{m'm}(g)`.
* `TauCeti.SU2.entrySum_eq_zero_of_lt_left`, `TauCeti.SU2.entrySum_eq_zero_of_lt_right`: the
  polynomial is `0` when an index exceeds `d`.
* `TauCeti.SU2.entrySum_eq_sum_choose`: the same polynomial with binomial coefficients.
* `TauCeti.SU2.entrySum_eq_sum_choose_scaled`: the formula for matrices with equal diagonal
  entries and lower-left entry a multiple of the upper-right entry.
* `TauCeti.SU2.entrySum_diagonal_mul_mul_diagonal`: multiplication of the matrix by diagonal
  matrices on both sides multiplies the polynomial by monomials.
* `TauCeti.SU2.matrixElement_spinHalf`: in spin `1/2` the matrix of `T(g)` is `g`.
* `TauCeti.SU2.matrixElement_last_last`: the highest-weight element `D^j_{jj}(g) = g₀₀^{2j}`.
* `TauCeti.SU2.matrixElement_mul`, `TauCeti.SU2.repMatrix_mul`: the group law
  `D(gh) = D(g) D(h)`.
* `TauCeti.SU2.matrixElement_inv`, `TauCeti.SU2.repMatrix_inv`: unitarity,
  `D_{m'm}(g⁻¹) = conj D_{mm'}(g)`.
* `TauCeti.SU2.sum_conj_matrixElement_mul_matrixElement`,
  `TauCeti.SU2.sum_matrixElement_mul_conj_matrixElement`: the columns and the rows of `D(g)` are
  orthonormal.
* `TauCeti.SU2.matrixElement_torusExp_pi_mul`: the centre element `-1` acts by `(-1)^d`.
* `TauCeti.SU2.exists_unitaryModel_eq_comp_pauliRotation`: for even `d` there is a continuous
  unitary representation `ρ` of `SO(3)` with
  `ρ ⟨pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g), hg⟩ = T(g)`,
  so the unitary model factors through the double cover `TauCeti.SU2.toSO3`.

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
open scoped InnerProductSpace Nat ComplexConjugate Real Matrix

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

/-- The matrix element `D_{m'm}(g)` is the `m'`-th coordinate of `g e_m` in the weight-basis model
`TauCeti.SU2.symPowerModel d`, rescaled by `√(i! (d - i)!) / √(k! (d - k)!)`. -/
theorem matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = ((monomialNorm d i / monomialNorm d k : ℝ) : ℂ) *
      symPowerModel d g (EuclideanSpace.single k 1) i := by
  simp only [matrixElement_eq_apply, unitaryModel_apply, monomialScale_apply,
    monomialScale_symm_single, map_smul, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_div]
  ring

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

/-- The matrix elements are continuous functions on `SU(2)`. -/
@[fun_prop]
theorem continuous_matrixElement (i k : Fin (d + 1)) : Continuous (matrixElement d i k) := by
  simp only [funext (matrixElement_eq_conj_matrixCoeff d i k)]
  exact Complex.continuous_conj.comp (ContinuousMap.continuous _)

/-- The matrix coefficient `⟪T(g) e_m, e_{m'}⟫` is the conjugate of the matrix element
`D_{m'm}(g)`. -/
theorem inner_unitaryModel_single_single (i k : Fin (d + 1)) (g : SU2) :
    ⟪unitaryModel d g (EuclideanSpace.single k 1), EuclideanSpace.single i 1⟫_ℂ =
      conj (matrixElement d i k g) := by
  rw [matrixElement_def, inner_conj_symm]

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

/-- The factorial coefficient of `entrySum` as a product of binomial coefficients,
rescaled by the ratio of monomial norms, on the summation support. -/
theorem entrySum_coeff_eq_choose {i k s : ℕ}
    (h : d ≤ s + i + k ∧ s + i ≤ d ∧ s + k ≤ d) :
    (√(i ! * (d - i)! * k ! * (d - k)!) /
      (s ! * (s + i + k - d)! * (d - k - s)! * (d - i - s)!) : ℝ) =
    √(i ! * (d - i)!) / √(k ! * (d - k)!) *
      (k.choose (s + i + k - d) * (d - k).choose (d - k - s) : ℕ) := by
  have hp : k - (s + i + k - d) = d - i - s := by omega
  have hr : d - k - (d - k - s) = s := by omega
  have hv : √(k ! * (d - k)! : ℝ) ^ 2 = k ! * (d - k)! := Real.sq_sqrt (by positivity)
  have hv0 : √(k ! * (d - k)! : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Nat.cast_mul, Nat.cast_choose ℝ (by omega : s + i + k - d ≤ k),
    Nat.cast_choose ℝ (Nat.sub_le _ _), hp, hr,
    show (i ! * (d - i)! * k ! * (d - k)! : ℝ) = (i ! * (d - i)!) * (k ! * (d - k)!) by ring,
    Real.sqrt_mul (by positivity)]
  field_simp
  rw [hv]

/-- The entry polynomial vanishes when the row index exceeds `d`. -/
theorem entrySum_eq_zero_of_lt_left {i : ℕ} (h : d < i) (j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j A = 0 := by
  rw [entrySum_def]
  exact sum_eq_zero fun s _ ↦ ite_eq_right (by omega)

/-- The entry polynomial vanishes when the column index exceeds `d`. -/
theorem entrySum_eq_zero_of_lt_right {j : ℕ} (h : d < j) (i : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j A = 0 := by
  rw [entrySum_def]
  exact sum_eq_zero fun s _ ↦ ite_eq_right (by omega)

/-- **The entry polynomial with binomial coefficients**: for indices `i, k ≤ d`,
`entrySum d i k A` is `√(i! (d - i)!) / √(k! (d - k)!)` times
`Σ_s C(k, d-i-s) C(d-k, s) A₀₀^{s+i+k-d} A₀₁^{d-k-s} A₁₀^{d-i-s} A₁₁^s`, `0 ≤ s ≤ d - i`. An
exponent is a truncated difference only where a binomial coefficient vanishes. -/
theorem entrySum_eq_sum_choose {i k : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i k A = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      ∑ s ∈ range (d - i + 1), (k.choose (d - i - s) * (d - k).choose s : ℕ) *
        A 0 0 ^ (s + i + k - d) * A 0 1 ^ (d - k - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s := by
  rw [entrySum_def, mul_sum,
    ← sum_subset (range_mono (by omega : d - i + 1 ≤ d + 1)) fun s _ hs ↦ by
      rw [mem_range, not_lt] at hs
      rw [ite_eq_right (by omega)]]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsi : s ≤ d - i := Nat.lt_succ_iff.1 (mem_range.1 hs)
  split_ifs with h
  · rw [entrySum_coeff_eq_choose d h, ← Nat.choose_symm (by omega : s + i + k - d ≤ k),
      Nat.choose_symm (by omega : s ≤ d - k), (by omega : k - (s + i + k - d) = d - i - s)]
    push_cast
    ring
  · rcases not_and_or.1 (fun h' : d - i - s ≤ k ∧ s ≤ d - k ↦ h (by omega)) with h' | h' <;>
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h')]

/-- The binomial sum for a matrix with diagonal entries `c` and off-diagonal entries `x` and
`u * x`. The cases `u = 1` and `u = -1` give the boost and rotation formulas respectively. -/
theorem entrySum_eq_sum_choose_scaled {i k : ℕ} (hi : i ≤ d) (hk : k ≤ d) (c x u : ℂ) :
    entrySum d i k !![c, x; u * x, c] = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      ∑ s ∈ range (d - i + 1), (k.choose (d - i - s) * (d - k).choose s : ℕ) *
        u ^ (d - i - s) * c ^ (2 * s + i + k - d) * x ^ (2 * d - i - k - 2 * s) := by
  rw [entrySum_eq_sum_choose d hi hk]
  refine congrArg (_ * ·) (sum_congr rfl fun s hs ↦ ?_)
  have hsi : s ≤ d - i := Nat.lt_succ_iff.1 (mem_range.1 hs)
  by_cases h : d - i - s ≤ k ∧ s ≤ d - k
  · have hc : 2 * s + i + k - d = s + i + k - d + s := by omega
    have hx : 2 * d - i - k - 2 * s = d - k - s + (d - i - s) := by omega
    simp only [hc, hx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow, pow_add]
    ring
  · rcases not_and_or.1 h with h | h <;> simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-- **Weights of the entry polynomial.** Multiplication of the matrix by diagonal matrices on the
left and on the right multiplies `entrySum d i j` by monomials:
`u^i v^{d-i}` for `diag(u, v)` on the left and `x^j y^{d-j}` for `diag(x, y)` on the right. -/
theorem entrySum_diagonal_mul_mul_diagonal (i j : ℕ) (u v x y : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j (Matrix.diagonal ![u, v] * A * Matrix.diagonal ![x, y]) =
      u ^ i * v ^ (d - i) * (x ^ j * y ^ (d - j)) * entrySum d i j A := by
  rw [entrySum_def, entrySum_def, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  split_ifs with h
  · simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_pow]
    have hu : u ^ i = u ^ (s + i + j - d) * u ^ (d - j - s) := by
      rw [← pow_add]; congr 1; omega
    have hv : v ^ (d - i) = v ^ (d - i - s) * v ^ s := by rw [← pow_add]; congr 1; omega
    have hx : x ^ j = x ^ (s + i + j - d) * x ^ (d - i - s) := by
      rw [← pow_add]; congr 1; omega
    have hy : y ^ (d - j) = y ^ (d - j - s) * y ^ s := by rw [← pow_add]; congr 1; omega
    rw [hu, hv, hx, hy]
    ring
  · rw [mul_zero]

/-- The coefficients of `entrySum`, read off the expansion of
`(A₀₀ z₁ + A₁₀ z₂)^k (A₀₁ z₁ + A₁₁ z₂)^{d-k}`: the term of index `s` is the coefficient of
`A₀₀^l A₁₀^{k-l} A₀₁^{i-l} A₁₁^{d-k-(i-l)}` with `l = s + i + k - d`. -/
private theorem entrySum_eq_sum_range {i k : ℕ} (hk : k ≤ d)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i k A = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      ∑ l ∈ range (k + 1), if l ≤ i ∧ i - l ≤ d - k then
        k.choose l * (d - k).choose (i - l) * A 0 0 ^ l * A 1 0 ^ (k - l) * A 0 1 ^ (i - l) *
          A 1 1 ^ (d - k - (i - l)) else 0 := by
  rw [entrySum_def, ← sum_filter, ← sum_filter, mul_sum]
  refine sum_nbij' (fun s ↦ s + i + k - d) (fun l ↦ d - k - (i - l)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_range] at hs ⊢
    omega
  · intro l hl
    simp only [mem_filter, mem_range] at hl ⊢
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    omega
  · intro l hl
    simp only [mem_filter, mem_range] at hl
    omega
  · intro s hs
    simp only [mem_filter, mem_range] at hs
    have hp : k - (s + i + k - d) = d - i - s := by omega
    have hq : i - (s + i + k - d) = d - k - s := by omega
    have hr : d - k - (d - k - s) = s := by omega
    simp only [entrySum_coeff_eq_choose d hs.2, hp, hq, hr]
    push_cast
    ring

/-- **The matrix element as a coefficient of a binary form**: `D^j_{m'm}(g)` is
`√(i!(d-i)!) / √(k!(d-k)!)` times the coefficient of `z₁^i z₂^{d-i}` in
`(g₀₀ z₁ + g₁₀ z₂)^k (g₀₁ z₁ + g₁₁ z₂)^{d-k}`, the substitution of `gᵀ` in `z₁^k z₂^{d-k}`. -/
theorem matrixElement_eq_coeff_linearSubst (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
      (linearSubst (g : Matrix (Fin 2) (Fin 2) ℂ).transpose (X 0 ^ (k : ℕ) * X 1 ^ (d - k))).coeff
        (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (d - i)) := by
  calc matrixElement d i k g
      -- the matrix element is a rescaled coefficient of the binary form of `T(g) e_k`
      = ((√(i ! * (d - i)!) / √(k ! * (d - k)!) : ℝ) : ℂ) *
          (toBinaryForm d (symPowerModel d g (EuclideanSpace.single k 1))).coeff
            (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (d - i)) := by
        rw [matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply, coeff_toBinaryForm,
          monomialNorm_def, monomialNorm_def]
    -- that binary form is `z₁^k z₂^{d-k}` under the substitution by `gᵀ`
    _ = _ := by
        rw [toBinaryForm_symPowerModel, toBinaryForm_single,
          polynomialMonomial_of_le (Nat.sub_le _ _), Nat.sub_sub_self k.is_le,
          polynomialAction_eq_linearSubst_transpose]

/-- **The explicit polynomial formula**: `D^j_{m'm}(g)` is the polynomial `entrySum` in the
four entries of `g`. -/
theorem matrixElement_eq_entrySum (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = entrySum d i k (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  -- the coefficients of the binary form are the binomial expansion, reindexed to Edmonds's
  -- summation variable
  have h := coeff_linearSubst_X_pow_mul_X_pow (g : Matrix (Fin 2) (Fin 2) ℂ).transpose k (d - k) i
  rw [Nat.add_sub_cancel' k.is_le] at h
  rw [matrixElement_eq_coeff_linearSubst, h, entrySum_eq_sum_range d k.is_le]
  simp only [Matrix.transpose_apply]

/-- **Spin one half is the defining representation.** In the order `i = 1, 0` of the magnetic
quantum numbers `m = 1/2, -1/2`, the matrix of `T^{1/2}(g)` is `g`. -/
theorem matrixElement_spinHalf (i j : Fin 2) (g : SU2) :
    matrixElement 1 i j g = (g : Matrix (Fin 2) (Fin 2) ℂ) (Fin.rev i) (Fin.rev j) := by
  rw [matrixElement_eq_entrySum]
  fin_cases i <;> fin_cases j <;> simp [entrySum_def, sum_range_succ]

/-- **The highest-weight matrix element.** `D^j_{jj}(g) = g₀₀^{2j}`, the `d`-th power of the
top-left entry of `g`, where `j = d / 2`. -/
theorem matrixElement_last_last (g : SU2) :
    matrixElement d (Fin.last d) (Fin.last d) g = (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ d := by
  rw [matrixElement_eq_entrySum, entrySum_def, Fin.val_last, sum_eq_single 0]
  · have h : (0 : ℝ) < (d ! : ℝ) := by positivity
    simp [← sq, Real.sqrt_sq h.le, h.ne']
  · intro s _ hs
    exact ite_eq_right (by omega)
  · simp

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

/-- The matrix `D^j(g)` of the matrix elements of spin `d / 2`, with entries
`TauCeti.SU2.matrixElement d i k g`. -/
noncomputable def repMatrix (g : SU2) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.of fun i k ↦ matrixElement d i k g

/-- The entries of `D^j(g)` are the matrix elements. -/
@[simp]
theorem repMatrix_apply (g : SU2) (i k : Fin (d + 1)) :
    repMatrix d g i k = matrixElement d i k g := by
  rw [repMatrix, Matrix.of_apply]

/-- **The group law in matrix form**: `D(gh) = D(g) D(h)`. -/
theorem repMatrix_mul (g h : SU2) : repMatrix d (g * h) = repMatrix d g * repMatrix d h := by
  ext i k
  simp only [repMatrix_apply, Matrix.mul_apply, matrixElement_mul]

/-- The matrix of the identity is the identity matrix. -/
@[simp]
theorem repMatrix_one : repMatrix d 1 = 1 := by
  ext i k
  rw [repMatrix_apply, matrixElement_one, Matrix.one_apply]

/-- **Unitarity**: `D_{m'm}(g⁻¹) = conj D_{mm'}(g)`. -/
@[simp]
theorem matrixElement_inv (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g⁻¹ = conj (matrixElement d j i g) := by
  rw [matrixElement_def, (isUnitary_unitaryModel d).inner_map_right, inv_inv, matrixElement_def,
    inner_conj_symm]

/-- **Unitarity in matrix form**: `D(g⁻¹) = D(g)ᴴ`. -/
@[simp]
theorem repMatrix_inv (g : SU2) : repMatrix d g⁻¹ = (repMatrix d g)ᴴ := by
  ext i k
  rw [repMatrix_apply, matrixElement_inv, Matrix.conjTranspose_apply, repMatrix_apply,
    Complex.star_def]

/-- The columns of `D(g)` are orthonormal: `D(g)ᴴ D(g) = 1`. -/
@[simp]
theorem conjTranspose_repMatrix_mul_self (g : SU2) : (repMatrix d g)ᴴ * repMatrix d g = 1 := by
  rw [← repMatrix_inv, ← repMatrix_mul, inv_mul_cancel, repMatrix_one]

/-- The rows of `D(g)` are orthonormal: `D(g) D(g)ᴴ = 1`. -/
@[simp]
theorem repMatrix_mul_conjTranspose_self (g : SU2) : repMatrix d g * (repMatrix d g)ᴴ = 1 := by
  rw [← repMatrix_inv, ← repMatrix_mul, mul_inv_cancel, repMatrix_one]

/-- `D(g)` is a unitary matrix. -/
theorem repMatrix_mem_unitaryGroup (g : SU2) :
    repMatrix d g ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, repMatrix_mul_conjTranspose_self]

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
@[simp]
theorem matrixElement_torusExp (i j : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i j (torusExp θ) =
      if i = j then Complex.exp (2 * magneticWeight d i * θ * Complex.I) else 0 := by
  rw [matrixElement_def, unitaryModel_torusExp_single, inner_smul_right,
    EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The torus acts diagonally in matrix form: `D(diag(e^{iθ}, e^{-iθ}))` is the diagonal matrix
with entries `e^{2imθ}`. -/
@[simp]
theorem repMatrix_torusExp (θ : ℝ) :
    repMatrix d (torusExp θ) =
      Matrix.diagonal fun i : Fin (d + 1) ↦
        Complex.exp (2 * magneticWeight d i * θ * Complex.I) := by
  ext i k
  rw [repMatrix_apply, matrixElement_torusExp, Matrix.diagonal_apply]

/-- **The centre**: `torusExp π = -1` acts by `(-1)^d`. -/
theorem matrixElement_torusExp_pi_mul (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j (torusExp π * g) = (-1) ^ d * matrixElement d i j g := by
  simp [matrixElement_mul, exp_two_mul_magneticWeight_mul_pi_mul_I]

/-- **The representations of SO(3).** For even `d` the unitary model factors through the double
cover `TauCeti.SU2.toSO3`, whose matrix is `TauCeti.pauliRotation`: there is a continuous unitary
representation `ρ` of `SO(3)` with `ρ (pauliRotation g) = unitaryModel d g`. -/
theorem exists_unitaryModel_eq_comp_pauliRotation (hd : Even d) :
    ∃ ρ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
        (EuclideanSpace ℂ (Fin (d + 1))),
      Continuous ρ ∧ ContRepresentation.IsUnitary ρ ∧
        ∀ (g : SU2) (hg : pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g)
            ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ),
          ρ ⟨pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g), hg⟩ =
            unitaryModel d g := by
  have hker : ∀ g ∈ toSO3.ker, (unitaryModel d).toMonoidHom g = 1 := by
    intro g hg
    rcases (toSO3_eq_one_iff g).1 hg with h | h
    · rw [show g = 1 from Subtype.ext h, map_one]
    · rw [show g = torusExp π from Subtype.ext (h.trans coe_torusExp_pi.symm),
        ContRepresentation.toMonoidHom_apply, unitaryModel_torusExp_pi, hd.neg_one_pow, one_smul]
      rw [ContinuousLinearMap.one_def]
  let ψ := QuotientGroup.lift toSO3.ker (unitaryModel d).toMonoidHom hker
  let ρ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (EuclideanSpace ℂ (Fin (d + 1))) :=
    .ofMonoidHom (ψ.comp quotientKerToSO3.symm.toMulEquiv.toMonoidHom)
  have hρ : ∀ g : SU2, ρ (toSO3 g) = unitaryModel d g := fun g ↦ by
    have hmk : quotientKerToSO3.symm (toSO3 g) = (g : SU2 ⧸ toSO3.ker) := by
      rw [ContinuousMulEquiv.symm_apply_eq, quotientKerToSO3_mk]
    -- `ofMonoidHom` is the structure constructor; reduce only this wrapper and composition.
    rw [← ContRepresentation.toMonoidHom_apply]
    dsimp only [ρ, MonoidHom.comp_apply]
    simp only [MulEquiv.coe_toMonoidHom, ContinuousMulEquiv.toMulEquiv_eq_coe,
      MulEquiv.coe_toMulEquiv]
    rw [hmk]
    simpa only [ContRepresentation.toMonoidHom_apply] using
      (QuotientGroup.lift_mk toSO3.ker hker g)
  have hψ_mk : ψ ∘ QuotientGroup.mk = unitaryModel d := funext fun g ↦ by
    simpa only [Function.comp_apply, ψ, ContRepresentation.toMonoidHom_apply] using
      (QuotientGroup.lift_mk' toSO3.ker hker g)
  have hψ : Continuous ψ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (by
    rw [hψ_mk]
    exact continuous_unitaryModel d)
  have hρ_cont : Continuous ρ := by
    -- Coercing the `ofMonoidHom` constructor definitionally gives the composite function;
    -- only the structure and homomorphism coercions are reduced here, not the quotient lift.
    exact hψ.comp quotientKerToSO3.symm.continuous
  refine ⟨ρ, hρ_cont,
    (ContRepresentation.isUnitary_iff_norm_map ρ).2 fun h v ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := toSO3_surjective h
    rw [hρ]
    exact (isUnitary_unitaryModel d).norm_map g v
  · rw [← hρ g]
    congr 1
    exact Subtype.ext (coe_toSO3 g).symm

end SU2

end TauCeti

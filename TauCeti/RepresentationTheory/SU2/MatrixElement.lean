/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.UnitaryModel
import TauCeti.Algebra.Polynomial.Binomial

/-!
# Matrix elements of the irreducible representations of `SU(2)`

The matrix element `TauCeti.SU2.matrixElement d i k g = ⟪e_i, T(g) e_k⟫` of the unitary model
`T = TauCeti.SU2.unitaryModel d` of spin `j = d / 2` is Edmonds's Wigner function
`D^j_{m'm}(g)` with `m' = i - d / 2` and `m = k - d / 2`, so that
`T(g) e_m = Σ_{m'} D^j_{m'm}(g) e_{m'}`. It is an explicit polynomial in the four entries of `g`,
it is multiplicative and unitary as a matrix function of `g`, the centre `{±1}` of `SU(2)` acts by
`(±1)^d`, and for even `d` the representation factors through the double cover `SU(2) → SO(3)`.

## Main definitions

* `TauCeti.SU2.matrixElement d i k g`: the matrix element `⟪e_i, T(g) e_k⟫`.
* `TauCeti.SU2.entrySum d i j A`: Edmonds's polynomial in the entries of a `2 × 2` matrix `A`.

## Main results

* `TauCeti.SU2.matrixElement_eq_conj_matrixCoeff`: the matrix element is the conjugate of the
  matrix coefficient `⟪T(g) e_k, e_i⟫`.
* `TauCeti.SU2.unitaryModel_single`: `T(g) e_k = Σ_i D_{ik}(g) e_i` (Edmonds (4.1.5)).
* `TauCeti.SU2.matrixElement_eq_entrySum`: `D_{ij}(g) = entrySum d i j g`, the binomial expansion
  of the action of `g` on the normalized monomials `z₁^i z₂^{d-i} / √(i! (d - i)!)`.
* `TauCeti.SU2.matrixElement_spinHalf`: for `d = 1` the matrix of `T(g)` is `g` with both indices
  reversed (Edmonds (4.1.13)).
* `TauCeti.SU2.matrixElement_one`, `TauCeti.SU2.matrixElement_mul`: `D(1) = 1` and
  `D(gh) = D(g) D(h)`.
* `TauCeti.SU2.matrixElement_inv`, `TauCeti.SU2.sum_conj_matrixElement_mul_matrixElement`,
  `TauCeti.SU2.sum_matrixElement_mul_conj_matrixElement`: `D(g⁻¹) = D(g)*`, and the columns and
  the rows of `D(g)` are orthonormal.
* `TauCeti.SU2.matrixElement_torusExp`: the torus element `diag(e^{iθ}, e^{-iθ})` has the diagonal
  matrix `diag(e^{2imθ})`.
* `TauCeti.SU2.matrixElement_torusExp_pi_mul`: `torusExp π = -1` acts by `(-1)^d`.
* `TauCeti.SU2.exists_unitaryModel_eq_comp_pauliRotation`: for even `d` there is a continuous
  unitary representation `ρ` of `SO(3)` with
  `ρ ⟨pauliRotation (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g), hg⟩ = T(g)`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.1.5), p. 54; (4.1.10), p. 55; pp. 56–57; §4.2, pp. 59–60.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.3.1, p. 280, (3); §6.3.6, p. 287.

The entry polynomial and its proof and `matrixElement_spinHalf` are adapted from
`SFVK.SU2.entrySum`, `SFVK.SU2.matrixElement_eq_entrySum` (file
`SFVK/SU2/Basic/MatrixElements.lean`) and `SFVK.SU2.matrixElement_spinHalf` (file
`SFVK/SU2/MatrixElements.lean`) in B. Braams' lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>).
-/

public section

open Matrix Polynomial
open scoped ComplexConjugate InnerProductSpace TensorProduct Real

namespace TauCeti

namespace SU2

/-! ### The matrix element -/

/-- **The matrix element** `D^j_{m'm}(g) = ⟪e_{m'}, T^j(g) e_m⟫` (Edmonds (4.1.10)) of the unitary
model of spin `j = d / 2`, with `m' = i - d / 2` and `m = k - d / 2`. -/
noncomputable def matrixElement (d : ℕ) (i k : Fin (d + 1)) (g : SU2) : ℂ :=
  ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ

/-- Unfolding `TauCeti.SU2.matrixElement`. -/
theorem matrixElement_def (d : ℕ) (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      ⟪EuclideanSpace.single i (1 : ℂ), unitaryModel d g (EuclideanSpace.single k 1)⟫_ℂ :=
  (rfl)

/-- The matrix element `D_{ik}(g)` is the `i`-th coordinate of `T(g) e_k`. -/
theorem matrixElement_eq_apply (d : ℕ) (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g = unitaryModel d g (EuclideanSpace.single k 1) i := by
  rw [matrixElement_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The matrix element is the conjugate of Tau Ceti's matrix coefficient `⟪T(g) e_k, e_i⟫`. -/
theorem matrixElement_eq_conj_matrixCoeff (d : ℕ) (i k : Fin (d + 1)) (g : SU2) :
    matrixElement d i k g =
      conj (ContRepresentation.matrixCoeff (unitaryModel d) (continuous_unitaryModel d)
        (EuclideanSpace.single k 1) (EuclideanSpace.single i 1) g) := by
  rw [ContRepresentation.matrixCoeff_apply, inner_conj_symm, matrixElement_def]

/-- **The basis expansion** `T(g) e_m = Σ_{m'} D_{m'm}(g) e_{m'}` (Edmonds (4.1.5)). -/
theorem unitaryModel_single (d : ℕ) (g : SU2) (k : Fin (d + 1)) :
    unitaryModel d g (EuclideanSpace.single k 1) =
      ∑ i, matrixElement d i k g • EuclideanSpace.single i 1 := by
  ext j
  simp [matrixElement_eq_apply, Pi.single_apply]

/-! ### The entry polynomial -/

/-- **Edmonds's polynomial** in the entries of a `2 × 2` matrix `A`:
`Σ_s √(i! (d-i)! j! (d-j)!) A₀₀^{s+i+j-d} A₀₁^{d-j-s} A₁₀^{d-i-s} A₁₁^s /
(s! (s+i+j-d)! (d-j-s)! (d-i-s)!)`, the sum over the `s` for which every exponent is a natural
number. -/
noncomputable def entrySum (d i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ s ∈ Finset.range (d + 1),
    if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
      ((Real.sqrt (i.factorial * (d - i).factorial * j.factorial * (d - j).factorial) /
          (s.factorial * (s + i + j - d).factorial * (d - j - s).factorial *
            (d - i - s).factorial) : ℝ) : ℂ) *
        A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
    else 0

/-- Unfolding `TauCeti.SU2.entrySum`. -/
theorem entrySum_def (d i j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    entrySum d i j A = ∑ s ∈ Finset.range (d + 1),
      if d ≤ s + i + j ∧ s + i ≤ d ∧ s + j ≤ d then
        ((Real.sqrt (i.factorial * (d - i).factorial * j.factorial * (d - j).factorial) /
            (s.factorial * (s + i + j - d).factorial * (d - j - s).factorial *
              (d - i - s).factorial) : ℝ) : ℂ) *
          A 0 0 ^ (s + i + j - d) * A 0 1 ^ (d - j - s) * A 1 0 ^ (d - i - s) * A 1 1 ^ s
      else 0 :=
  (rfl)

/-- Dehomogenizing the binary form at `z₂ = 1` recovers the weight coordinates. -/
private theorem coeff_toForm (d : ℕ) (v : EuclideanSpace ℂ (Fin (d + 1)))
    (i : Fin (d + 1)) :
    (MvPolynomial.aeval ![X, 1] (toForm d v)).coeff i = v i := by
  have h : (lcoeff ℂ i).comp
      ((MvPolynomial.aeval ![X, 1]).toLinearMap.comp (toForm d)) =
      (EuclideanSpace.proj i).toLinearMap := by
    refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun k ↦ ?_
    simp [toForm_single, polynomialMonomial_of_le (Nat.sub_le d k),
      Nat.sub_sub_self (Nat.le_of_lt_succ k.isLt), Fin.ext_iff]
  exact DFunLike.congr_fun h v

/-- The matrix element is a rescaled coefficient of the product of two powers of linear
polynomials. -/
private theorem matrixElement_eq_coeff (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g = (monomialNorm d i / monomialNorm d j : ℝ) *
      (((C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) + C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * X) ^
          (j : ℕ) *
        (C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) + C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * X) ^
          (d - (j : ℕ))).coeff i) := by
  have hform :
      MvPolynomial.aeval ![X, 1]
          (toForm d (symPowerModel d g (EuclideanSpace.single j 1))) =
        (C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) +
          C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * X) ^ (j : ℕ) *
        (C ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
          C ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * X) ^ (d - (j : ℕ)) := by
    rw [toForm_symPowerModel, toForm_single,
      polynomialMonomial_of_le (Nat.sub_le d j)]
    simp [polynomialAction_X, Fin.sum_univ_two,
      Nat.sub_sub_self (Nat.le_of_lt_succ j.isLt), add_comm]
  rw [matrixElement_eq_apply, unitaryModel_apply, monomialScale_symm_single, map_smul,
    monomialScale_apply, ← coeff_toForm]
  simp only [map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hform, Complex.ofReal_div]
  ring

/-- The ratio of monomial norms combines with two binomial coefficients into the factorial
coefficient of `entrySum`. -/
private theorem normalized_choose_mul (d : ℕ) (i j : Fin (d + 1)) (a b : ℕ)
    (ha : a ≤ (j : ℕ)) (hb : b ≤ d - (j : ℕ)) :
    (monomialNorm d i / monomialNorm d j) *
        (((j : ℕ).choose a : ℝ) * ((d - (j : ℕ)).choose b : ℝ)) =
      Real.sqrt ((i : ℕ).factorial * (d - (i : ℕ)).factorial *
        (j : ℕ).factorial * (d - (j : ℕ)).factorial) /
        ((((d - (j : ℕ) - b).factorial : ℝ) * a.factorial * b.factorial *
          ((j : ℕ) - a).factorial)) := by
  have hleft : ((j : ℕ).choose a : ℝ) * a.factorial * ((j : ℕ) - a).factorial =
      (j : ℕ).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have hright : ((d - (j : ℕ)).choose b : ℝ) * b.factorial * (d - (j : ℕ) - b).factorial =
      (d - (j : ℕ)).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have hsqrt : Real.sqrt ((i : ℕ).factorial * (d - (i : ℕ)).factorial *
        (j : ℕ).factorial * (d - (j : ℕ)).factorial) =
        monomialNorm d i * monomialNorm d j := by
    rw [monomialNorm_def, monomialNorm_def, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hj := monomialNorm_sq d j
  have hj0 := (monomialNorm_pos d j).ne'
  rw [hsqrt, eq_div_iff (by positivity)]
  field_simp
  linear_combination (monomialNorm d i * ((j : ℕ).choose a : ℝ) * a.factorial *
    ((j : ℕ) - a).factorial) * hright + monomialNorm d i * ((d - (j : ℕ)).factorial : ℝ) *
      hleft - monomialNorm d i * hj

/-- The coefficient of the product of the two powers, rescaled, is `entrySum`. -/
private theorem coeff_mul_eq_entrySum (d : ℕ) (i j : Fin (d + 1))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (monomialNorm d i / monomialNorm d j : ℝ) *
      (((C (A 1 0) + C (A 0 0) * X) ^ (j : ℕ) *
        (C (A 1 1) + C (A 0 1) * X) ^ (d - (j : ℕ))).coeff i) =
      entrySum d i j A := by
  classical
  rw [entrySum, ← Finset.sum_filter, coeff_mul, Finset.mul_sum]
  simp_rw [TauCeti.coeff_C_add_C_mul_X_pow]
  -- the terms of the convolution outside the two binomial ranges vanish
  rw [← Finset.sum_subset (Finset.filter_subset
      (fun p : ℕ × ℕ ↦ p.1 ≤ (j : ℕ) ∧ p.2 ≤ d - (j : ℕ)) (Finset.antidiagonal (i : ℕ)))]
  · -- reindex by the number `s = d - j - b` of second-column factors in the bottom row
    refine Finset.sum_nbij' (fun p : ℕ × ℕ ↦ d - (j : ℕ) - p.2)
      (fun s ↦ (s + (i : ℕ) + (j : ℕ) - d, d - (j : ℕ) - s)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hp ⊢
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_range] at hs ⊢
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      exact Prod.ext (by omega) (by omega)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have he : d - (j : ℕ) - b + (i : ℕ) + (j : ℕ) - d = a := by omega
      have hf : d - (j : ℕ) - (d - (j : ℕ) - b) = b := by omega
      have hg : d - (i : ℕ) - (d - (j : ℕ) - b) = (j : ℕ) - a := by omega
      simp only [he, hf, hg]
      have hc := congrArg Complex.ofReal (normalized_choose_mul d i j a b hp.2.1 hp.2.2)
      push_cast at hc ⊢
      rw [← hc]
      ring
  · intro p hp hnot
    simp only [Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
    rcases hnot with ha | hb
    · simp [Nat.choose_eq_zero_of_lt ha]
    · simp [Nat.choose_eq_zero_of_lt hb]

/-- **The explicit polynomial formula**: `D_{ij}(g)` is Edmonds's polynomial `entrySum d i j` in
the entries of `g`, the binomial expansion of the action of `g` on normalized monomials. -/
theorem matrixElement_eq_entrySum (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g = entrySum d i j (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  (matrixElement_eq_coeff d i j g).trans (coeff_mul_eq_entrySum d i j g)

/-- **Spin one half is the defining representation.** Edmonds's order `m = 1/2, -1/2` is
`i = 1, 0`, and in that order the matrix of `T^{1/2}(g)` is `g`. -/
theorem matrixElement_spinHalf (i j : Fin 2) (g : SU2) :
    matrixElement 1 i j g = (g : Matrix (Fin 2) (Fin 2) ℂ) (Fin.rev i) (Fin.rev j) := by
  rw [matrixElement_eq_entrySum]
  fin_cases i <;> fin_cases j <;>
    norm_num [entrySum, Finset.sum_range_succ, Nat.factorial, Fin.rev]

/-! ### The group law, unitarity and the centre -/

/-- The matrix elements of the identity form the identity matrix. -/
@[simp]
theorem matrixElement_one (d : ℕ) (i j : Fin (d + 1)) :
    matrixElement d i j 1 = if i = j then 1 else 0 := by
  simp [matrixElement, EuclideanSpace.inner_single_left]

/-- **The group law** `D(gh) = D(g) D(h)`. -/
theorem matrixElement_mul (d : ℕ) (i j : Fin (d + 1)) (g h : SU2) :
    matrixElement d i j (g * h) = ∑ k, matrixElement d i k g * matrixElement d k j h := by
  rw [matrixElement_def, map_mul, mul_apply_eq_comp,
    unitaryModel_single d h j, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm, ← matrixElement_def]

/-- **The inverse** `D_{m'm}(g⁻¹) = conj D_{mm'}(g)`, by unitarity. -/
theorem matrixElement_inv (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j g⁻¹ = conj (matrixElement d j i g) := by
  rw [matrixElement_def, matrixElement_def, ← (isUnitary_unitaryModel d).inner_map_map g,
    ContRepresentation.apply_inv_apply, inner_conj_symm]

/-- The inner product of two columns of `D(g)` is the inner product of the images of two basis
vectors. -/
private theorem sum_conj_mul_eq_inner (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, conj (matrixElement d k i g) * matrixElement d k j g =
      ⟪unitaryModel d g (EuclideanSpace.single i 1),
        unitaryModel d g (EuclideanSpace.single j 1)⟫_ℂ := by
  simp only [matrixElement_eq_apply, PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The columns of `D(g)` are orthonormal. -/
theorem sum_conj_matrixElement_mul_matrixElement (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, conj (matrixElement d k i g) * matrixElement d k j g = if i = j then 1 else 0 := by
  rw [sum_conj_mul_eq_inner, (isUnitary_unitaryModel d).inner_map_map g,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  simp

/-- The rows of `D(g)` are orthonormal. -/
theorem sum_matrixElement_mul_conj_matrixElement (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    ∑ k, matrixElement d i k g * conj (matrixElement d j k g) = if i = j then 1 else 0 := by
  rw [← sum_conj_matrixElement_mul_matrixElement d i j g⁻¹]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [matrixElement_inv, matrixElement_inv, Complex.conj_conj]

/-- **The torus is diagonal**: `D_{ik}(diag(e^{iθ}, e^{-iθ})) = δ_{ik} e^{2imθ}` with
`m = i - d / 2` the magnetic quantum number. -/
theorem matrixElement_torusExp (d : ℕ) (i k : Fin (d + 1)) (θ : ℝ) :
    matrixElement d i k (torusExp θ) =
      if i = k then Complex.exp (2 * magneticWeight d i * θ * Complex.I) else 0 := by
  rw [matrixElement_def, unitaryModel_torusExp_single, inner_smul_right,
    EuclideanSpace.inner_single_left]
  by_cases h : i = k
  · subst h
    simp
  · simp [h]

/-- **The centre.** `torusExp π = -1` acts by `(-1)^d`. -/
theorem matrixElement_torusExp_pi_mul (d : ℕ) (i j : Fin (d + 1)) (g : SU2) :
    matrixElement d i j (torusExp π * g) = (-1) ^ d * matrixElement d i j g := by
  simp only [matrixElement_mul, matrixElement_torusExp, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, exp_two_mul_magneticWeight_mul_pi]

/-- **The representations of SO(3).** For even `d` the unitary model factors through the double
cover `TauCeti.SU2.toSO3`, whose matrix is `TauCeti.pauliRotation`: there is a continuous unitary
representation `ρ` of `SO(3)` with `ρ (pauliRotation g) = unitaryModel d g`. -/
theorem exists_unitaryModel_eq_comp_pauliRotation (d : ℕ) (hd : Even d) :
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
  let φ := QuotientGroup.lift toSO3.ker (unitaryModel d).toMonoidHom hker
  let ρ : ContRepresentation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (EuclideanSpace ℂ (Fin (d + 1))) :=
    .ofMonoidHom (φ.comp quotientKerToSO3.symm.toMulEquiv.toMonoidHom)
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
  have hφ_mk : φ ∘ QuotientGroup.mk = unitaryModel d := funext fun g ↦ by
    simpa only [Function.comp_apply, φ, ContRepresentation.toMonoidHom_apply] using
      (QuotientGroup.lift_mk' toSO3.ker hker g)
  have hφ : Continuous φ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (by
    rw [hφ_mk]
    exact continuous_unitaryModel d)
  have hρ_cont : Continuous ρ := by
    -- Coercing the `ofMonoidHom` constructor definitionally gives the composite function;
    -- only the structure and homomorphism coercions are reduced here, not the quotient lift.
    exact hφ.comp quotientKerToSO3.symm.continuous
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

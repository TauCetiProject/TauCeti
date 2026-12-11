/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The Jacobian at the origin and the formal inverse function theorem

For a family `g = (gᵢ)` of multivariate power series in the variables `Xⱼ`, the Jacobian matrix
at the origin is the matrix `(∂gᵢ/∂Xⱼ)(0) = [Xⱼ] gᵢ` of linear coefficients. It satisfies the
chain rule at the origin: when the series `hⱼ` have zero constant coefficients and there are
finitely many of them, the Jacobian of `g(h) = (gᵢ(h₁, h₂, …))` is the product of the Jacobians of
`g` and of `h`.

The **formal inverse function theorem** follows: over a commutative ring, finitely many series `g`
with zero constant coefficients, in as many variables, have a two-sided compositional inverse `h`
with zero constant coefficients exactly when their Jacobian matrix at the origin is invertible, and
the inverse is then unique. The substitution `gᵢ(h)` is Mathlib's `MvPowerSeries.subst`.

## Main definitions

* `MvPowerSeries.jacobianAtZero`: the matrix of linear coefficients of a family of series.

## Main results

* `MvPowerSeries.jacobianAtZero_X`: the Jacobian of the variables is `1`.
* `MvPowerSeries.jacobianAtZero_subst`: the chain rule at the origin.
* `MvPowerSeries.exists_subst_eq_X_of_isUnit_jacobianAtZero`: an invertible Jacobian gives a right
  compositional inverse.
* `MvPowerSeries.existsUnique_subst_inverse_iff`: the formal inverse function theorem.

## Implementation notes

The right inverse is obtained from main's solution of substitution equations with identity linear
part, `MvPowerSeries.existsUnique_subst_eq_of_two_le_order_sub_X`: with `M` the inverse of the
Jacobian `J` of `g`, the series `g′ = M g` have identity linear part, and `gᵢ(h) = Xᵢ` is
`g′(h) = M X`. The right inverse `h` has Jacobian `J⁻¹`, so it has a right inverse `k`, and
`g = g(h(k)) = k` makes `h` two-sided. Two two-sided inverses agree: `h = h(g(h′)) = h′`.

The definitions and the argument are adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), `COMB/FormalSeries/InverseFunction.lean`
(`jacobianAtZero`, `coeff_single_subst`, `jacobianAtZero_subst`, `exists_subst_inverse_iff`),
with the chain rule for different variable types, the existence through main's implicit function
lemma, and uniqueness added.

## References

* B. Sambale, *An invitation to formal power series*, Jahresber. Dtsch. Math.-Ver. 125 (2023),
  §8, p. 49, and Theorem 9.7, p. 60.
-/

public section

open Finset

namespace MvPowerSeries

variable {σ τ υ R : Type*}

section Semiring

variable [Semiring R]

/-- The **Jacobian matrix at the origin** of a family `g` of power series: its `(i, j)` entry is
the coefficient of `Xⱼ` in `gᵢ`, that is `(∂gᵢ/∂Xⱼ)(0)`. -/
noncomputable def jacobianAtZero (g : σ → MvPowerSeries τ R) : Matrix σ τ R :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (g i)

/-- The `(i, j)` entry of the Jacobian matrix at the origin is the coefficient of `Xⱼ` in `gᵢ`. -/
@[simp]
theorem jacobianAtZero_apply (g : σ → MvPowerSeries τ R) (i : σ) (j : τ) :
    jacobianAtZero g i j = coeff (Finsupp.single j 1) (g i) := by
  rw [jacobianAtZero, Matrix.of_apply]

/-- The Jacobian matrix at the origin of the variables is the identity matrix. -/
@[simp]
theorem jacobianAtZero_X [DecidableEq σ] : jacobianAtZero (X : σ → MvPowerSeries σ R) = 1 := by
  ext i j
  simp [coeff_X, Matrix.one_apply, Finsupp.single_left_inj one_ne_zero, eq_comm]

end Semiring

section CommRing

variable [CommRing R]

/-- **The chain rule at the origin.** If the finitely many series `hⱼ` have zero constant
coefficients, the Jacobian matrix at the origin of `g(h)` is the product of those of `g` and
`h`. -/
theorem jacobianAtZero_subst [Fintype τ] (g : σ → MvPowerSeries τ R)
    {h : τ → MvPowerSeries υ R} (hh : ∀ j, constantCoeff (h j) = 0) :
    jacobianAtZero (fun i ↦ (g i).subst h) = jacobianAtZero g * jacobianAtZero h := by
  ext i j
  -- The linear coefficients of `gᵢ(h) - gᵢ(0)` are those of `∑ₖ [Xₖ] gᵢ • hₖ`.
  have hord (k : τ) : ((1 : ℕ) : ℕ∞) ≤ (h k - (0 : τ → MvPowerSeries υ R) k).order := by
    rw [Pi.zero_apply, sub_zero, Nat.cast_one, one_le_order_iff_constCoeff_eq_zero]
    exact hh k
  have hlin := coeff_subst_sub_subst_of_degree_le (g i) (b := 0) hh (fun _ ↦ map_zero _) hord
    (e := Finsupp.single j 1) (by simp)
  rw [subst_zero_eq_C_constantCoeff, map_sub, coeff_map, coeff_C_of_ne_zero (by simp),
    map_zero, sub_zero] at hlin
  simpa [Matrix.mul_apply] using hlin

/-- Two matrices acting in turn on a family of series act as their product. -/
private theorem sum_smul_sum_smul [Fintype σ] [Fintype τ] (A : Matrix υ σ R)
    (B : Matrix σ τ R) (f : τ → MvPowerSeries σ R) (i : υ) :
    ∑ k, A i k • ∑ l, B k l • f l = ∑ l, (A * B) i l • f l := by
  simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
  exact sum_comm

/-- The identity matrix acts trivially on a family of series. -/
private theorem sum_one_smul [Fintype σ] [DecidableEq σ] (f : σ → MvPowerSeries τ R) (i : σ) :
    ∑ l, (1 : Matrix σ σ R) i l • f l = f i := by
  simp [Matrix.one_apply]

/-- A family with zero constant coefficients and Jacobian matrix `1` at the origin agrees with
the variables up to order two. -/
private theorem two_le_order_sub_X [DecidableEq σ] {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hJ : jacobianAtZero g = 1) (i : σ) :
    (2 : ℕ∞) ≤ (g i - X i).order := by
  refine nat_le_order fun e he ↦ ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | he
  · obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (Nat.lt_one_iff.1 he)
    simp [hg]
  · obtain ⟨j, rfl⟩ := (Set.ext_iff.1 Finsupp.range_single_one e).2 he
    have := congrFun₂ (hJ.trans (jacobianAtZero_X (R := R)).symm) i j
    rw [jacobianAtZero_apply, jacobianAtZero_apply] at this
    rw [map_sub, this, sub_self]

/-- **Right inverses.** If finitely many series `g` with zero constant coefficients, in as many
variables, have an invertible Jacobian matrix at the origin, there are series `h` with zero
constant coefficients with `gᵢ(h) = Xᵢ` for all `i`. -/
theorem exists_subst_eq_X_of_isUnit_jacobianAtZero [Fintype σ] [DecidableEq σ]
    {g : σ → MvPowerSeries σ R} (hg : ∀ i, constantCoeff (g i) = 0)
    (hJ : IsUnit (jacobianAtZero g)) :
    ∃ h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧ ∀ i, (g i).subst h = X i := by
  obtain ⟨M, hJM, hMJ⟩ : ∃ M, jacobianAtZero g * M = 1 ∧ M * jacobianAtZero g = 1 :=
    ⟨_, hJ.mul_val_inv, hJ.val_inv_mul⟩
  -- `g′ = M g` has identity linear part, and `gᵢ(h) = Xᵢ` is `g′(h) = M X`.
  set g' : σ → MvPowerSeries σ R := fun i ↦ ∑ l, M i l • g l
  have hg' (i : σ) : constantCoeff (g' i) = 0 := by simp [g', hg]
  have hJ' : jacobianAtZero g' = 1 := by
    ext i j
    simp only [g', jacobianAtZero_apply, map_sum, map_smul, smul_eq_mul]
    rw [← hMJ, Matrix.mul_apply]
    simp
  obtain ⟨⟨h, h₀⟩, hh, -⟩ := existsUnique_subst_eq_of_two_le_order_sub_X g'
    (two_le_order_sub_X hg' hJ') (fun i ↦ ∑ l, M i l • X l) (fun i ↦ by simp)
  refine ⟨h, h₀, fun i ↦ ?_⟩
  have hgi : g i = ∑ k, jacobianAtZero g i k • g' k := by
    rw [sum_smul_sum_smul, hJM, sum_one_smul]
  rw [← substAlgHom_apply (hasSubst_of_constantCoeff_zero h₀), hgi, map_sum]
  simp only [map_smul, hh]
  rw [sum_smul_sum_smul, hJM, sum_one_smul]

/-- **The formal inverse function theorem** (Sambale, Theorem 9.7). Over a commutative ring,
finitely many series `g` with zero constant coefficients, in as many variables, have a two-sided
compositional inverse `h` with zero constant coefficients, which is then unique, if and only if
the Jacobian matrix of `g` at the origin is invertible. -/
theorem existsUnique_subst_inverse_iff [Fintype σ] [DecidableEq σ] {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) :
    (∃! h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧
        (∀ i, (g i).subst h = X i) ∧ ∀ i, (h i).subst g = X i) ↔
      IsUnit (jacobianAtZero g) := by
  have hgs := hasSubst_of_constantCoeff_zero hg
  refine ⟨fun ⟨h, ⟨h₀, hgh, hhg⟩, _⟩ ↦ ?_, fun hJ ↦ ?_⟩
  · -- The chain rule gives `J(g) J(h) = 1 = J(h) J(g)`.
    have h₁ : jacobianAtZero g * jacobianAtZero h = 1 := by
      simpa [hgh] using (jacobianAtZero_subst g h₀).symm
    have h₂ : jacobianAtZero h * jacobianAtZero g = 1 := by
      simpa [hhg] using (jacobianAtZero_subst h hg).symm
    exact ⟨⟨_, _, h₁, h₂⟩, rfl⟩
  obtain ⟨h, h₀, hgh⟩ := exists_subst_eq_X_of_isUnit_jacobianAtZero hg hJ
  have hhs := hasSubst_of_constantCoeff_zero h₀
  -- The right inverse `h` has an invertible Jacobian, hence a right inverse `k`, and `g = k`.
  have hJh : jacobianAtZero g * jacobianAtZero h = 1 := by
    simpa [hgh] using (jacobianAtZero_subst g h₀).symm
  obtain ⟨k, k₀, hhk⟩ := exists_subst_eq_X_of_isUnit_jacobianAtZero h₀
    ⟨⟨_, _, mul_eq_one_comm.1 hJh, hJh⟩, rfl⟩
  have hks := hasSubst_of_constantCoeff_zero k₀
  have hgk : g = k := funext fun i ↦ by
    have := subst_comp_subst_apply hhs hks (g i)
    rw [hgh, subst_X hks, funext hhk, subst_self] at this
    exact this.symm
  refine ⟨h, ⟨h₀, hgh, hgk ▸ hhk⟩, fun h' ⟨_, _, hhg'⟩ ↦ funext fun i ↦ ?_⟩
  -- Uniqueness: `h′ = h′(g(h)) = h`.
  have := subst_comp_subst_apply hgs hhs (h' i)
  rw [hhg', subst_X hhs, funext hgh, subst_self] at this
  exact this.symm

end CommRing

end MvPowerSeries

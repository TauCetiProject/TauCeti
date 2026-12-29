/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The formal inverse function theorem

For a family `g : σ → MvPowerSeries τ R`, the Jacobian matrix at the origin
`MvPowerSeries.jacobianAtZero g` has entry `(i, j)` the coefficient of `Xⱼ` in `gᵢ`, the partial
derivative `∂gᵢ/∂xⱼ` at `0`. Substituting a family with zero constant coefficients multiplies
Jacobians at the origin (`MvPowerSeries.jacobianAtZero_subst`), which is the chain rule at `0`.

The formal inverse function theorem (`MvPowerSeries.existsUnique_subst_inverse_iff`) says that,
over a commutative ring, finitely many series `g` in as many variables, with zero constant
coefficients, have a two-sided compositional inverse with zero constant coefficients exactly when
`jacobianAtZero g` is invertible, and that this inverse is then unique. No hypothesis on the
coefficient ring is needed beyond commutativity. Any substitutable family with a right
compositional inverse induces an injective substitution on power series.

## Main definitions

* `MvPowerSeries.jacobianAtZero`: the matrix of linear coefficients of a family of series.

## Main results

* `MvPowerSeries.jacobianAtZero_X`: the Jacobian of the variables is `1`.
* `MvPowerSeries.jacobianAtZero_subst`: the chain rule `J(g(h))(0) = J(g)(0) J(h)(0)`.
* `MvPowerSeries.two_le_order_sub_X_iff`: `g` agrees with the variables through degree one
  exactly when it has zero constant coefficients and Jacobian `1` at the origin.
* `MvPowerSeries.isUnit_jacobianAtZero_of_subst_eq_X`: a family with a right compositional inverse
  has invertible Jacobian at the origin.
* `MvPowerSeries.exists_subst_eq_X_of_isUnit_jacobianAtZero`: conversely, a family with zero
  constant coefficients and invertible Jacobian at the origin has a right compositional inverse.
* `MvPowerSeries.substAlgHom_injective_of_substAlgHom_apply_eq_X`: a family with a right
  compositional inverse induces an injective substitution.
* `MvPowerSeries.eq_of_subst_eq_X_of_subst_eq_X`: a left compositional inverse equals every right
  one.
* `MvPowerSeries.existsUnique_subst_inverse_iff`: the formal inverse function theorem.

## Implementation notes

The right inverse is built from the case of identity linear part,
`MvPowerSeries.existsUnique_subst_eq_of_two_le_order_sub_X`, a degree-by-degree fixed point: for
`L` the inverse of the Jacobian, the family `g(L x)` has identity Jacobian, so it has a right
inverse `k`, and `L k` is a right inverse of `g`. A right inverse `h` of `g` has invertible
Jacobian as well, so it has a right inverse of its own, which must be `g`; hence `h` is two-sided.

## References

* B. Sambale, *An invitation to formal power series*, Jahresber. Dtsch. Math.-Ver. 125 (2023),
  3–69, Theorem 9.7, p. 60 (over a field).
-/

public section

namespace MvPowerSeries

variable {σ τ υ R : Type*}

section Semiring

variable [Semiring R]

/-- The Jacobian matrix at the origin of a family `g` of power series: its entry `(i, j)` is the
coefficient of `Xⱼ` in `gᵢ`, the partial derivative `∂gᵢ/∂xⱼ` at `0`. -/
noncomputable def jacobianAtZero (g : σ → MvPowerSeries τ R) : Matrix σ τ R :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (g i)

@[simp]
theorem jacobianAtZero_apply (g : σ → MvPowerSeries τ R) (i : σ) (j : τ) :
    jacobianAtZero g i j = coeff (Finsupp.single j 1) (g i) :=
  (rfl)

/-- The Jacobian at the origin of the variables is the identity matrix. -/
@[simp]
theorem jacobianAtZero_X [DecidableEq σ] :
    jacobianAtZero (X : σ → MvPowerSeries σ R) = 1 := by
  ext i j
  simp [coeff_X, Matrix.one_apply, Finsupp.single_left_inj one_ne_zero, eq_comm]

/-- The Jacobian at the origin of the linear family `xᵢ ↦ ∑ⱼ Lᵢⱼ xⱼ` is `L`. -/
@[simp]
theorem jacobianAtZero_sum_C_mul_X [Fintype τ] (L : Matrix σ τ R) :
    jacobianAtZero (fun i ↦ ∑ j, C (L i j) * X j) = L := by
  classical
  ext i k
  simp [coeff_X, Finsupp.single_left_inj one_ne_zero]

end Semiring

section Ring

variable [Ring R]

/-- A family agrees with the variables up to terms of order at least two exactly when it has zero
constant coefficients and its Jacobian at the origin is the identity matrix. -/
theorem two_le_order_sub_X_iff [DecidableEq σ] {g : σ → MvPowerSeries σ R} :
    (∀ i, 2 ≤ (g i - X i).order) ↔ (∀ i, constantCoeff (g i) = 0) ∧ jacobianAtZero g = 1 := by
  constructor
  · intro hg
    have hlow {i : σ} {d : σ →₀ ℕ} (hd : d.degree < 2) : coeff d (g i) = coeff d (X i) :=
      sub_eq_zero.mp (by
        rw [← map_sub]
        exact coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le (hg i)))
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa using hlow (i := i) (d := 0) (by simp)
    · ext i j
      rw [jacobianAtZero_apply, hlow (by simp), ← jacobianAtZero_apply, jacobianAtZero_X]
  · rintro ⟨hg, hJ⟩ i
    refine nat_le_order (n := 2) fun d hd ↦ ?_
    rcases (by omega : d.degree = 0 ∨ d.degree = 1) with hdeg | hdeg
    · simp [(Finsupp.degree_eq_zero_iff d).mp hdeg, hg i]
    · obtain ⟨j, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one d).mpr hdeg
      have hij := congrFun (congrFun hJ i) j
      rw [← jacobianAtZero_X (R := R)] at hij
      simpa [sub_eq_zero] using hij

end Ring

section CommRing

variable [CommRing R]

/-- **The chain rule at the origin**: if the series `hⱼ` have zero constant coefficients, the
Jacobian at the origin of `g(h)` is the product of those of `g` and of `h`. The constant
coefficients of `g` play no role. -/
theorem jacobianAtZero_subst [Fintype τ] (g : σ → MvPowerSeries τ R)
    {h : τ → MvPowerSeries υ R} (hh : ∀ j, constantCoeff (h j) = 0) :
    jacobianAtZero (fun i ↦ (g i).subst h) = jacobianAtZero g * jacobianAtZero h := by
  have hs : HasSubst h := hasSubst_of_constantCoeff_zero hh
  have hl := hs.homogeneousComponent_one
  ext i k
  -- Read the coefficient of `Xₖ` off the linear part of `g i` substituted into the linear parts
  -- of the `h j`.
  have e := congrArg (coeff (Finsupp.single k 1)) (homogeneousComponent_one_subst (g i) hs hh)
  rw [homogeneousComponent_one_eq_sum (g i), ← substAlgHom_apply hl, map_sum] at e
  simp only [← smul_eq_C_mul, map_smul, substAlgHom_X] at e
  simpa [coeff_homogeneousComponent, Matrix.mul_apply] using e

/-- If `g(h)` is the family of variables and the series `hⱼ` have zero constant coefficients, the
Jacobians at the origin of `g` and `h` are mutually inverse on one side. -/
theorem jacobianAtZero_mul_jacobianAtZero_of_subst_eq_X [Fintype τ] [DecidableEq σ]
    {g : σ → MvPowerSeries τ R} {h : τ → MvPowerSeries σ R} (hh : ∀ j, constantCoeff (h j) = 0)
    (hgh : ∀ i, (g i).subst h = X i) :
    jacobianAtZero g * jacobianAtZero h = 1 := by
  rw [← jacobianAtZero_subst g hh, funext hgh, jacobianAtZero_X]

/-- If substituting `h` in the family `g` gives back the variables, substitution by `g` is
injective on power series. -/
theorem substAlgHom_injective_of_substAlgHom_apply_eq_X {g : σ → MvPowerSeries τ R}
    (hg : HasSubst g) {h : τ → MvPowerSeries σ R} (hh : HasSubst h)
    (hgh : ∀ i, substAlgHom (R := R) hh (g i) = X i) :
    Function.Injective (substAlgHom (R := R) hg) := by
  have hvars : (fun i ↦ subst h (g i)) = X := by
    funext i
    simpa only [coe_substAlgHom] using hgh i
  refine Function.LeftInverse.injective (g := substAlgHom (R := R) hh) ?_
  intro f
  simp only [coe_substAlgHom, subst_comp_subst_apply hg hh, hvars, subst_self, id_eq]

/-- A left compositional inverse of a family equals any right compositional inverse of it. -/
theorem eq_of_subst_eq_X_of_subst_eq_X {g : σ → MvPowerSeries τ R}
    {a b : τ → MvPowerSeries σ R} (hg : HasSubst g) (hb : HasSubst b)
    (ha : ∀ j, (a j).subst g = (X j : MvPowerSeries τ R))
    (hgb : ∀ i, (g i).subst b = (X i : MvPowerSeries σ R)) :
    a = b := by
  funext j
  rw [← subst_X (R := R) hb j, ← ha j, subst_comp_subst_apply hg hb, funext hgb,
    congrFun subst_self (a j), id_eq]

section Square

variable [Fintype σ] [DecidableEq σ]

/-- A family has a right compositional inverse with zero constant coefficients only if its
Jacobian at the origin is invertible. -/
theorem isUnit_jacobianAtZero_of_subst_eq_X {g h : σ → MvPowerSeries σ R}
    (hh : ∀ j, constantCoeff (h j) = 0) (hgh : ∀ i, (g i).subst h = X i) :
    IsUnit (jacobianAtZero g) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse (jacobianAtZero_mul_jacobianAtZero_of_subst_eq_X hh hgh))

/-- A family with zero constant coefficients whose Jacobian at the origin is invertible has a right
compositional inverse with zero constant coefficients. -/
theorem exists_subst_eq_X_of_isUnit_jacobianAtZero {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hJ : IsUnit (jacobianAtZero g)) :
    ∃ h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧ ∀ i, (g i).subst h = X i := by
  -- Precompose `g` with the linear family `ℓ` of the inverse of its Jacobian, reducing to
  -- identity linear part.
  let L : Matrix σ σ R := ↑hJ.unit⁻¹
  let ℓ : σ → MvPowerSeries σ R := fun j ↦ ∑ k, C (L j k) * X k
  have hJℓ : jacobianAtZero ℓ = L := jacobianAtZero_sum_C_mul_X L
  have hℓ₀ (j : σ) : constantCoeff (ℓ j) = 0 := by simp [ℓ]
  have hℓ : HasSubst ℓ := hasSubst_of_constantCoeff_zero hℓ₀
  have hg' : ∀ i, 2 ≤ ((g i).subst ℓ - X i).order := two_le_order_sub_X_iff.mpr
    ⟨fun i ↦ constantCoeff_subst_eq_zero hℓ hℓ₀ (hg i), by
      rw [jacobianAtZero_subst g hℓ₀, hJℓ, ← hJ.unit_spec,
        Units.mul_inv]⟩
  obtain ⟨⟨k, hk₀⟩, hk, -⟩ :=
    existsUnique_subst_eq_of_two_le_order_sub_X _ hg' X constantCoeff_X
  have hks : HasSubst k := hasSubst_of_constantCoeff_zero hk₀
  refine ⟨fun j ↦ (ℓ j).subst k, fun j ↦ constantCoeff_subst_eq_zero hks hk₀ (hℓ₀ j),
    fun i ↦ ?_⟩
  rw [← subst_comp_subst_apply hℓ hks, ← substAlgHom_apply hks]
  exact hk i

/-- **The formal inverse function theorem.** Over a commutative ring, finitely many series `g` in
as many variables, with zero constant coefficients, have a two-sided compositional inverse with
zero constant coefficients if and only if their Jacobian matrix at the origin is invertible; this
inverse is then unique. -/
theorem existsUnique_subst_inverse_iff {g : σ → MvPowerSeries σ R}
    (hg : ∀ i, constantCoeff (g i) = 0) :
    (∃! h : σ → MvPowerSeries σ R, (∀ i, constantCoeff (h i) = 0) ∧
        (∀ i, (g i).subst h = X i) ∧ ∀ i, (h i).subst g = X i) ↔
      IsUnit (jacobianAtZero g) := by
  have hgs : HasSubst g := hasSubst_of_constantCoeff_zero hg
  refine ⟨fun ⟨h, ⟨hh₀, hgh, _⟩, _⟩ ↦ isUnit_jacobianAtZero_of_subst_eq_X hh₀ hgh, fun hJ ↦ ?_⟩
  obtain ⟨h, hh₀, hgh⟩ := exists_subst_eq_X_of_isUnit_jacobianAtZero hg hJ
  have hhs : HasSubst h := hasSubst_of_constantCoeff_zero hh₀
  -- The right inverse `h` has invertible Jacobian, so it has a right inverse `k`, which is `g`.
  have hJh : IsUnit (jacobianAtZero h) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (jacobianAtZero_mul_jacobianAtZero_of_subst_eq_X hh₀ hgh))
  obtain ⟨k, hk₀, hhk⟩ := exists_subst_eq_X_of_isUnit_jacobianAtZero hh₀ hJh
  have hgk : g = k := eq_of_subst_eq_X_of_subst_eq_X hhs (hasSubst_of_constantCoeff_zero hk₀)
    hgh hhk
  refine ⟨h, ⟨hh₀, hgh, hgk ▸ hhk⟩, fun h' ⟨_, _, hh'g⟩ ↦ ?_⟩
  exact eq_of_subst_eq_X_of_subst_eq_X hgs hhs hh'g hgh

end Square

end CommRing

end MvPowerSeries

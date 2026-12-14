/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial Demazure–Lusztig operators

For distinct variable indices `i` and `j` and a parameter `t` in a commutative ring `R`,
`demazureLusztig R t h` is the operator on `MvPolynomial σ R` given by

`T f = t f + ((t X i - X j) / (X i - X j)) (s f - f)`,

where `s` exchanges `X i` and `X j`. The quotient is computed by the integral divided difference
`demazure R h`, so `T f = t f - (t X i - X j) ∂ f`, and no element of `R` or of the polynomial
ring has to be inverted; `algebraMap_demazureLusztig` recovers the displayed formula in any field
containing the polynomial ring.

Together with multiplication by the variables, these operators on adjacent pairs of variables
satisfy the relations of the Bernstein presentation of the affine Hecke algebra of `GL_n`, so the
polynomial ring is stable under them inside the representation of that algebra on Laurent
polynomials. This file proves these relations, for every commutative ring `R` and every `t : R`:

* `demazureLusztig_demazureLusztig`: the quadratic relation `T² = (t - 1) T + t`, and
  `inv_smul_demazureLusztig_mul_self`: its rescaling `q⁻¹ • T` at `t = q ^ 2`, which satisfies
  the type-A Hecke quadratic relation;
* `demazureLusztig_mul`: the Bernstein relation
  `T (p f) = (s p) (T f) + (1 - t) X j (∂ p) f` for every polynomial `p`, which specializes to
  every monomial `X^λ`;
* `demazureLusztig_X_left_mul_demazureLusztig`: the cross relation `T X i T = t X j`;
* `demazureLusztig_comm` and `demazureLusztig_braid`: commutation for disjoint pairs and the
  braid relation on three distinct variables.

At `t = 1` the operator is the transposition of the two variables (`demazureLusztig_one`).

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.3, for the Demazure–Lusztig operators and the polynomial
  representation, and §4.2 for the Bernstein relation.
-/

public section

namespace TauCeti

open MvPolynomial

variable (R : Type*) [CommRing R] {σ : Type*} [DecidableEq σ] {i j : σ}

/-- The polynomial Demazure–Lusztig operator `f ↦ t f - (t X i - X j) ∂ f` for an ordered pair of
distinct variables, where `∂` is the integral divided difference `demazure R h`. Equivalently
`f ↦ t f + ((t X i - X j) / (X i - X j)) (s f - f)`, with `s` exchanging `X i` and `X j`. -/
noncomputable def demazureLusztig (t : R) (h : i ≠ j) : Module.End R (MvPolynomial σ R) :=
  t • LinearMap.id - LinearMap.mulLeft R (C t * X i - X j) ∘ₗ demazure R h

variable {R} (t : R)

/-- The Demazure–Lusztig operator in terms of the integral divided difference. -/
theorem demazureLusztig_apply (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig R t h f = C t * f - (C t * X i - X j) * demazure R h f := by
  simp [demazureLusztig, smul_eq_C_mul]

/-- The defining identity of the Demazure–Lusztig operator, with the denominator `X i - X j`
cleared. -/
theorem X_sub_X_mul_demazureLusztig (h : i ≠ j) (f : MvPolynomial σ R) :
    (X i - X j) * demazureLusztig R t h f =
      (1 - C t) * X j * f + (C t * X i - X j) * rename (Equiv.swap i j) f := by
  rw [demazureLusztig_apply]
  linear_combination (-(C t * X i - X j)) * X_sub_X_mul_demazure h f

/-- A polynomial is the Demazure–Lusztig image of `f` exactly when it satisfies the defining
identity. -/
theorem demazureLusztig_eq_iff (h : i ≠ j) {f g : MvPolynomial σ R} :
    demazureLusztig R t h f = g ↔
      (X i - X j) * g = (1 - C t) * X j * f + (C t * X i - X j) * rename (Equiv.swap i j) f := by
  rw [← X_sub_X_mul_demazureLusztig t h]
  exact ⟨fun he ↦ by rw [he], fun he ↦ (isRegular_X_sub_X (R := R) h).left he.symm⟩

/-- In a field containing the polynomial ring, the Demazure–Lusztig operator is given by the
rational formula `t f + ((t X i - X j) / (X i - X j)) (s f - f)`. -/
theorem algebraMap_demazureLusztig {K : Type*} [Field K] [Algebra (MvPolynomial σ R) K]
    [FaithfulSMul (MvPolynomial σ R) K] (h : i ≠ j) (f : MvPolynomial σ R) :
    algebraMap (MvPolynomial σ R) K (demazureLusztig R t h f) =
      algebraMap (MvPolynomial σ R) K (C t) * algebraMap (MvPolynomial σ R) K f +
        algebraMap (MvPolynomial σ R) K (C t * X i - X j) /
            algebraMap (MvPolynomial σ R) K (X i - X j) *
          (algebraMap (MvPolynomial σ R) K (rename (Equiv.swap i j) f) -
            algebraMap (MvPolynomial σ R) K f) := by
  have : Nontrivial (MvPolynomial σ R) := (algebraMap (MvPolynomial σ R) K).domain_nontrivial
  have hne : algebraMap (MvPolynomial σ R) K (X i - X j) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (MvPolynomial σ R) K)).2
      (isRegular_X_sub_X (R := R) h).left.ne_zero
  have key := congrArg (algebraMap (MvPolynomial σ R) K) (X_sub_X_mul_demazureLusztig t h f)
  simp only [map_mul, map_add, map_sub, map_one] at key hne ⊢
  field_simp
  linear_combination key

/-- The Demazure–Lusztig operator sends constants to their multiples by `t`. -/
@[simp]
theorem demazureLusztig_C (h : i ≠ j) (r : R) : demazureLusztig R t h (C r) = C (t * r) := by
  simp [demazureLusztig_apply]

/-- The Demazure–Lusztig operator sends `1` to `t`. -/
@[simp]
theorem demazureLusztig_apply_one (h : i ≠ j) : demazureLusztig R t h 1 = C t := by
  simpa using demazureLusztig_C t h 1

/-- The Demazure–Lusztig operator sends the first variable to the second. -/
@[simp]
theorem demazureLusztig_X_left (h : i ≠ j) : demazureLusztig R t h (X i) = X j := by
  simp [demazureLusztig_apply]

/-- The Demazure–Lusztig operator sends the second variable to `t X i + (t - 1) X j`. -/
@[simp]
theorem demazureLusztig_X_right (h : i ≠ j) :
    demazureLusztig R t h (X j) = C t * X i + (C t - 1) * X j := by
  simp [demazureLusztig_apply]
  ring

/-- The Demazure–Lusztig operator multiplies every other variable by `t`. -/
@[simp]
theorem demazureLusztig_X_of_ne (h : i ≠ j) {l : σ} (hi : l ≠ i) (hj : l ≠ j) :
    demazureLusztig R t h (X l) = C t * X l := by
  simp [demazureLusztig_apply, demazure_X_of_ne h hi hj]

/-- At `t = 1` the Demazure–Lusztig operator is the transposition of the two variables. -/
@[simp]
theorem demazureLusztig_one (h : i ≠ j) :
    demazureLusztig R 1 h = (rename (R := R) (Equiv.swap i j)).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  rw [demazureLusztig_eq_iff]
  simp

/-- The Bernstein relation: commuting a multiplication operator past the Demazure–Lusztig
operator applies the transposition to the multiplier, up to the correction
`(1 - t) X j ∂ p`. -/
theorem demazureLusztig_mul (h : i ≠ j) (p f : MvPolynomial σ R) :
    demazureLusztig R t h (p * f) =
      rename (Equiv.swap i j) p * demazureLusztig R t h f +
        (1 - C t) * X j * demazure R h p * f := by
  simp only [demazureLusztig_apply, demazure_mul]
  linear_combination (-C t * f) * X_sub_X_mul_demazure h p

/-- Multiplication by a polynomial fixed by the transposition commutes with the
Demazure–Lusztig operator. -/
theorem demazureLusztig_mul_of_rename_eq (h : i ≠ j) {p : MvPolynomial σ R}
    (hp : rename (Equiv.swap i j) p = p) (f : MvPolynomial σ R) :
    demazureLusztig R t h (p * f) = p * demazureLusztig R t h f := by
  rw [demazureLusztig_mul, hp, (demazure_eq_zero_iff h).2 hp, mul_zero, zero_mul, add_zero]

/-- Multiplication by any other variable commutes with the Demazure–Lusztig operator. -/
theorem demazureLusztig_X_mul_of_ne (h : i ≠ j) {l : σ} (hi : l ≠ i) (hj : l ≠ j)
    (f : MvPolynomial σ R) :
    demazureLusztig R t h (X l * f) = X l * demazureLusztig R t h f :=
  demazureLusztig_mul_of_rename_eq t h (by simp [Equiv.swap_apply_of_ne_of_ne hi hj]) f

/-- The Bernstein relation for the first variable. -/
theorem demazureLusztig_X_left_mul (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig R t h (X i * f) =
      X j * demazureLusztig R t h f + (1 - C t) * X j * f := by
  simp [demazureLusztig_mul]

/-- The Bernstein relation for the second variable. -/
theorem demazureLusztig_X_right_mul (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig R t h (X j * f) =
      X i * demazureLusztig R t h f - (1 - C t) * X j * f := by
  simp [demazureLusztig_mul]
  ring

/-- The quadratic relation `T (T f) = (t - 1) T f + t f`: the eigenvalues are `t` and `-1`. -/
theorem demazureLusztig_demazureLusztig (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig R t h (demazureLusztig R t h f) =
      (C t - 1) * demazureLusztig R t h f + C t * f := by
  simp only [demazureLusztig_apply, map_sub, demazure_mul, demazure_C, demazure_X_left,
    demazure_X_right, demazure_demazure, rename_C, map_mul, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- The quadratic relation of the Demazure–Lusztig operator as an identity of endomorphisms. -/
theorem demazureLusztig_mul_self (h : i ≠ j) :
    demazureLusztig R t h * demazureLusztig R t h =
      (t - 1) • demazureLusztig R t h + t • 1 := by
  refine LinearMap.ext fun f ↦ ?_
  simp [demazureLusztig_demazureLusztig, smul_eq_C_mul]

/-- **The Hecke normalization.** For a unit `q`, the rescaled Demazure–Lusztig operator
`q⁻¹ • T` with parameter `q ^ 2` satisfies the type-A Hecke quadratic relation
`(q⁻¹ • T) * (q⁻¹ • T) = (q - q⁻¹) • (q⁻¹ • T) + 1`. -/
theorem inv_smul_demazureLusztig_mul_self (q : Rˣ) (h : i ≠ j) :
    ((↑q⁻¹ : R) • demazureLusztig R ((q : R) ^ 2) h) *
        ((↑q⁻¹ : R) • demazureLusztig R ((q : R) ^ 2) h) =
      ((q : R) - ↑q⁻¹) • ((↑q⁻¹ : R) • demazureLusztig R ((q : R) ^ 2) h) + 1 := by
  have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
  rw [smul_mul_smul_comm, demazureLusztig_mul_self]
  match_scalars
  · linear_combination ((↑q⁻¹ : R) * q) * hq
  · linear_combination ((↑q⁻¹ : R) * q + 1) * hq

/-- The cross relation `T X i T = t X j` of the Demazure–Lusztig operator. -/
theorem demazureLusztig_X_left_mul_demazureLusztig (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig R t h (X i * demazureLusztig R t h f) = C t * X j * f := by
  rw [demazureLusztig_X_left_mul, demazureLusztig_demazureLusztig]
  ring

/-- Injectively renaming variables transports a Demazure–Lusztig operator to the renamed
ordered pair. -/
theorem rename_demazureLusztig {τ : Type*} [DecidableEq τ] {e : σ → τ} (h : i ≠ j)
    (he : Function.Injective e) (f : MvPolynomial σ R) :
    rename e (demazureLusztig R t h f) = demazureLusztig R t (he.ne h) (rename e f) := by
  simp [demazureLusztig_apply, rename_demazure h he]

/-- Demazure–Lusztig operators for disjoint pairs commute. -/
theorem demazureLusztig_comm {k l : σ} (h : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (demazureLusztig R t h) (demazureLusztig R t hkl) := by
  refine LinearMap.ext fun f ↦ ?_
  have hc := LinearMap.congr_fun (demazure_comm (R := R) h hkl hik hil hjk hjl).eq f
  simp only [mul_apply_eq_comp] at hc ⊢
  simp only [demazureLusztig_apply, map_sub, demazure_mul, demazure_C,
    demazure_X_of_ne h hik.symm hjk.symm, demazure_X_of_ne h hil.symm hjl.symm,
    demazure_X_of_ne hkl hik hil, demazure_X_of_ne hkl hjk hjl, rename_C, map_mul, rename_X,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
    Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
  linear_combination (C t * X i - X j) * (C t * X k - X l) * hc

/-- Demazure–Lusztig operators on three distinct variables satisfy the braid relation. -/
theorem demazureLusztig_braid {k : σ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    demazureLusztig R t hij * demazureLusztig R t hjk * demazureLusztig R t hij =
      demazureLusztig R t hjk * demazureLusztig R t hij * demazureLusztig R t hjk := by
  refine LinearMap.ext fun f ↦ ?_
  have hb := LinearMap.congr_fun (demazure_braid (R := R) hij hjk hik) f
  simp only [mul_apply_eq_comp] at hb ⊢
  -- Expand both sides by the twisted Leibniz rule into divided-difference words applied to `f`;
  -- the two longest words agree by the braid relation for divided differences.
  simp only [demazureLusztig_apply, map_sub, map_add, demazure_mul, demazure_C, demazure_X_left,
    demazure_X_right, demazure_demazure, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
    zero_sub, map_neg, demazure_one, neg_zero, demazure_X_of_ne hij hik.symm hjk.symm,
    demazure_X_of_ne hjk hij hik, rename_C, map_mul, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hij hik]
  linear_combination (-(C t * X i - X j) * (C t * X i - X k) * (C t * X j - X k)) * hb

end TauCeti

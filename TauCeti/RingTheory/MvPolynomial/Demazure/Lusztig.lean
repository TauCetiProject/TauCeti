/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Demazure–Lusztig operators on polynomials

For a commutative ring `R`, a parameter `t : R` and distinct variable indices `i ≠ j`, the
Demazure–Lusztig operator `demazureLusztig t h` acts on `MvPolynomial σ R` by
`T f = t f - (t X i - X j) ∂ f`, where `∂ = demazure R h` is the exact divided difference
`(f - s f) / (X i - X j)` and `s` swaps `X i` and `X j`. Over a field, this is the rational
formula `T f = t f + ((t X i - X j) / (X i - X j)) (s f - f)`; the integral divided difference
shows that the quotient is a polynomial, with no inverse of `X i - X j` needed in `R`.
The operators satisfy the relations of the finite Hecke algebra in the normalization with
eigenvalues `t` and `-1`, together with the cross relation `T X_i T = t X_j`.

## Main definitions

* `TauCeti.demazureLusztig t h`: the Demazure–Lusztig operator for the ordered pair `(i, j)`.
* `TauCeti.adjDemazureLusztig t n i`: the operator `T_i` for the adjacent variables `i` and
  `i + 1` of `Fin n`.

## Main results

* `TauCeti.demazureLusztig_apply`, `TauCeti.X_sub_X_mul_demazureLusztig`,
  `TauCeti.demazureLusztig_eq_iff`: the integral and the cleared-denominator forms of the
  operator.
* `TauCeti.map_demazureLusztig`: in a division ring where `X i` and `X j` have distinct images, the
  operator is given by the rational formula.
* `TauCeti.demazureLusztig_of_rename_eq`, `TauCeti.demazureLusztig_one`,
  `TauCeti.demazureLusztig_X_left`, `TauCeti.demazureLusztig_X_right`: evaluations, in
  particular `T 1 = t`, `T X_i = X_j` and `T X_j = t X_i + (t - 1) X_j`.
* `TauCeti.demazureLusztig_one_eq_rename`: at `t = 1` the operator is the transposition of the
  two variables.
* `TauCeti.demazureLusztig_sq`: the quadratic relation `T² = (t - 1) T + t`, and
  `TauCeti.inv_smul_demazureLusztig_mul_self`: its rescaling `q⁻¹ • T` at `t = q ^ 2`, which
  satisfies the type-A Hecke quadratic relation `T² = (q - q⁻¹) T + 1`.
* `TauCeti.demazureLusztig_mul`: the Bernstein relation
  `T (p f) = (s p) (T f) - (t - 1) X_j (∂ p) f` for every polynomial `p`, with the special cases
  `TauCeti.demazureLusztig_X_left_mul`, `T (X_i f) = X_j T f - (t - 1) X_j f`, and
  `TauCeti.demazureLusztig_X_right_mul`; the consequence
  `TauCeti.demazureLusztig_X_left_mul_demazureLusztig` is the cross relation `T X_i T = t X_j`.
* `TauCeti.demazureLusztig_X_mul_of_ne`, `TauCeti.demazureLusztig_comm`: operators commute
  with the other variables and with each other for disjoint pairs.
* `TauCeti.rename_demazureLusztig`: injective renamings of the variables transport the operators.
* `TauCeti.demazureLusztig_braid`: the braid relation for three distinct variables.
* `TauCeti.adjDemazureLusztig_sq`, `TauCeti.adjDemazureLusztig_braid`,
  `TauCeti.adjDemazureLusztig_comm`: the quadratic, braid and far-commutation relations for the
  adjacent operators.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, Cambridge University Press, 2003, §4.3, (4.3.1)–(4.3.3), pp. 62–63, and §4.2
  for the Bernstein relation.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] {i j k l : σ}

/-- The Demazure–Lusztig operator `f ↦ t f - (t X i - X j) ∂ f` for an ordered pair of distinct
variables, where `∂` is the divided difference `demazure R h`. -/
noncomputable def demazureLusztig (t : R) (h : i ≠ j) : Module.End R (MvPolynomial σ R) :=
  t • LinearMap.id - LinearMap.mulLeft R (C t * X i - X j) ∘ₗ demazure R h

/-- The Demazure–Lusztig operator as a combination of the identity and the divided
difference. -/
theorem demazureLusztig_def (t : R) (h : i ≠ j) :
    demazureLusztig t h =
      t • LinearMap.id - LinearMap.mulLeft R (C t * X i - X j) ∘ₗ demazure R h := (rfl)

/-- The Demazure–Lusztig operator for the adjacent variables numbered `i` and `i + 1` in
`Fin n`. For zero or one variable, the indexing type is empty. -/
noncomputable def adjDemazureLusztig (t : R) (n : ℕ) (i : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  demazureLusztig t (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.ext_iff])

/-- The adjacent operator is the Demazure–Lusztig operator for its two consecutive indices. -/
theorem adjDemazureLusztig_def (t : R) (n : ℕ) (i : Fin (n - 1)) :
    adjDemazureLusztig t n i =
      demazureLusztig t (i := (⟨i, by omega⟩ : Fin n)) (j := ⟨i + 1, by omega⟩)
        (by simp [Fin.ext_iff]) := (rfl)

/-- The Demazure–Lusztig operator evaluated through the divided difference. -/
theorem demazureLusztig_apply (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig t h f = C t * f - (C t * X i - X j) * demazure R h f := by
  rw [demazureLusztig_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_C_mul]

/-- Demazure–Lusztig operators depend only on the two variables. -/
theorem demazureLusztig_congr {i i' j j' : σ} (t : R) (hi : i = i') (hj : j = j') (h : i ≠ j)
    (h' : i' ≠ j') : demazureLusztig t h = demazureLusztig t h' := by
  subst hi hj
  rfl

/-- The Demazure–Lusztig operator with its denominator `X i - X j` cleared. -/
theorem X_sub_X_mul_demazureLusztig (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    (X i - X j) * demazureLusztig t h f =
      C t * (X i - X j) * f + (C t * X i - X j) * (rename (Equiv.swap i j) f - f) := by
  linear_combination (X i - X j) * demazureLusztig_apply t h f -
    (C t * X i - X j) * X_sub_X_mul_demazure h f

/-- A polynomial is the Demazure–Lusztig image of `f` exactly when it satisfies the
cleared-denominator identity. -/
theorem demazureLusztig_eq_iff (t : R) (h : i ≠ j) {f g : MvPolynomial σ R} :
    demazureLusztig t h f = g ↔
      (X i - X j) * g =
        C t * (X i - X j) * f + (C t * X i - X j) * (rename (Equiv.swap i j) f - f) := by
  rw [← X_sub_X_mul_demazureLusztig t h]
  exact ⟨fun he ↦ by rw [he], fun he ↦ (isRegular_X_sub_X (R := R) h).left he.symm⟩

/-- In a division ring where the two variables have distinct images, the Demazure–Lusztig
operator is `f ↦ t f + ((t X i - X j) / (X i - X j)) (s f - f)`, with `s` the transposition of
the two variables. -/
theorem map_demazureLusztig {K : Type*} [DivisionRing K] (φ : MvPolynomial σ R →+* K) (t : R)
    (h : i ≠ j) (hφ : φ (X i) ≠ φ (X j)) (f : MvPolynomial σ R) :
    φ (demazureLusztig t h f) = φ (C t) * φ f +
      (φ (C t) * φ (X i) - φ (X j)) / (φ (X i) - φ (X j)) *
        (φ (rename (Equiv.swap i j) f) - φ f) := by
  have hd : φ (X i - X j) ≠ 0 := by rwa [map_sub, sub_ne_zero]
  -- The image of `φ` is commutative, so the denominator commutes with the numerator.
  have hc : Commute (φ (X i - X j))⁻¹ (φ (C t * X i - X j)) :=
    ((Commute.all _ _).map φ).inv_left₀
  simp only [← map_mul, ← map_sub]
  calc φ (demazureLusztig t h f)
      = (φ (X i - X j))⁻¹ * φ ((X i - X j) * demazureLusztig t h f) := by
        rw [map_mul, inv_mul_cancel_left₀ hd]
    _ = (φ (X i - X j))⁻¹ * (φ (X i - X j) * φ (C t * f) +
          φ (C t * X i - X j) * φ (rename (Equiv.swap i j) f - f)) := by
        rw [X_sub_X_mul_demazureLusztig, ← map_mul, ← map_mul, ← map_add]
        exact congrArg (fun p ↦ (φ (X i - X j))⁻¹ * φ p) (by ring)
    _ = _ := by rw [mul_add, inv_mul_cancel_left₀ hd, div_eq_mul_inv, ← mul_assoc, hc.eq]

/-- A polynomial fixed by the transposition is an eigenvector of eigenvalue `t`. -/
theorem demazureLusztig_of_rename_eq (t : R) (h : i ≠ j) {f : MvPolynomial σ R}
    (hf : rename (Equiv.swap i j) f = f) : demazureLusztig t h f = C t * f := by
  rw [demazureLusztig_apply, (demazure_eq_zero_iff h).2 hf, mul_zero, sub_zero]

/-- Demazure–Lusztig operators multiply constants by `t`. -/
@[simp]
theorem demazureLusztig_C (t : R) (h : i ≠ j) (r : R) :
    demazureLusztig t h (C r : MvPolynomial σ R) = C (t * r) := by
  rw [demazureLusztig_of_rename_eq t h (rename_C _ r), C_mul]

/-- Demazure–Lusztig operators send `1` to `t`. -/
@[simp]
theorem demazureLusztig_one (t : R) (h : i ≠ j) :
    demazureLusztig t h (1 : MvPolynomial σ R) = C t := by
  rw [← C_1, demazureLusztig_C, mul_one]

/-- The Demazure–Lusztig operator for `(i, j)` sends `X i` to `X j`. -/
@[simp]
theorem demazureLusztig_X_left (t : R) (h : i ≠ j) : demazureLusztig t h (X i) = X j := by
  rw [demazureLusztig_apply, demazure_X_left]
  ring

/-- The Demazure–Lusztig operator for `(i, j)` sends `X j` to `t X i + (t - 1) X j`. -/
@[simp]
theorem demazureLusztig_X_right (t : R) (h : i ≠ j) :
    demazureLusztig t h (X j) = C t * X i + C (t - 1) * X j := by
  rw [demazureLusztig_apply, demazure_X_right, map_sub, map_one]
  ring

/-- A variable outside the pair is multiplied by `t`. -/
@[simp]
theorem demazureLusztig_X_of_ne (t : R) (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    demazureLusztig t h (X l) = C t * X l :=
  demazureLusztig_of_rename_eq t h (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hi hj])

/-- At `t = 1` the Demazure–Lusztig operator is the transposition of the two variables. -/
@[simp]
theorem demazureLusztig_one_eq_rename (h : i ≠ j) :
    demazureLusztig (1 : R) h = (rename (R := R) (Equiv.swap i j)).toLinearMap := by
  refine LinearMap.ext fun f ↦ ?_
  rw [demazureLusztig_eq_iff, map_one]
  simp only [AlgHom.toLinearMap_apply]
  ring

/-- The divided difference of a Demazure–Lusztig image is minus the divided difference. -/
@[simp]
theorem demazure_demazureLusztig (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazure R h (demazureLusztig t h f) = -demazure R h f := by
  simp only [demazureLusztig_apply, map_sub, demazure_mul, demazure_C, demazure_X_left,
    demazure_X_right, rename_C, demazure_demazure]
  ring

/-- The quadratic relation `T (T f) = (t - 1) T f + t f`. -/
@[simp]
theorem demazureLusztig_demazureLusztig (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig t h (demazureLusztig t h f) =
      C (t - 1) * demazureLusztig t h f + C t * f := by
  rw [demazureLusztig_apply _ _ (demazureLusztig t h f), demazure_demazureLusztig,
    demazureLusztig_apply, map_sub, map_one]
  ring

/-- The quadratic Hecke relation `T² = (t - 1) T + t` with eigenvalues `t` and `-1`. -/
@[simp]
theorem demazureLusztig_sq (t : R) (h : i ≠ j) :
    demazureLusztig t h ^ 2 = (t - 1) • demazureLusztig t h + t • 1 := by
  refine LinearMap.ext fun f ↦ ?_
  rw [pow_two, mul_apply_eq_comp, demazureLusztig_demazureLusztig, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_C_mul,
    smul_eq_C_mul]

/-- **The Hecke normalization.** For a unit `q`, the rescaled Demazure–Lusztig operator
`q⁻¹ • T` with parameter `q ^ 2` satisfies the type-A Hecke quadratic relation
`(q⁻¹ • T) * (q⁻¹ • T) = (q - q⁻¹) • (q⁻¹ • T) + 1`. -/
theorem inv_smul_demazureLusztig_mul_self (q : Rˣ) (h : i ≠ j) :
    ((↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) h) *
        ((↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) h) =
      ((q : R) - ↑q⁻¹) • ((↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) h) +
        (1 : Module.End R (MvPolynomial σ R)) := by
  have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
  rw [smul_mul_smul_comm, ← pow_two (demazureLusztig _ h), demazureLusztig_sq]
  match_scalars
  · linear_combination ((↑q⁻¹ : R) * q) * hq
  · linear_combination ((↑q⁻¹ : R) * q + 1) * hq

/-- The Bernstein relation: commuting a multiplication operator past the Demazure–Lusztig
operator applies the transposition to the multiplier, up to the correction
`-(t - 1) X j ∂ p`. -/
theorem demazureLusztig_mul (t : R) (h : i ≠ j) (p f : MvPolynomial σ R) :
    demazureLusztig t h (p * f) =
      rename (Equiv.swap i j) p * demazureLusztig t h f -
        C (t - 1) * X j * demazure R h p * f := by
  simp only [demazureLusztig_apply, demazure_mul, map_sub, map_one]
  linear_combination (-C t * f) * X_sub_X_mul_demazure h p

/-- The Bernstein relation `T (X_i f) = X_j T f - (t - 1) X_j f`. -/
theorem demazureLusztig_X_left_mul (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig t h (X i * f) = X j * demazureLusztig t h f - C (t - 1) * X j * f := by
  rw [demazureLusztig_apply, demazureLusztig_apply, demazure_X_left_mul, map_sub, map_one]
  ring

/-- The Bernstein relation for the second variable, `T (X_j f) = X_i T f + (t - 1) X_j f`. -/
theorem demazureLusztig_X_right_mul (t : R) (h : i ≠ j) (f : MvPolynomial σ R) :
    demazureLusztig t h (X j * f) = X i * demazureLusztig t h f + C (t - 1) * X j * f := by
  rw [demazureLusztig_mul, rename_X, Equiv.swap_apply_right, demazure_X_right]
  ring

/-- The cross relation `T X_i T = t X_j`. -/
theorem demazureLusztig_X_left_mul_demazureLusztig (t : R) (h : i ≠ j)
    (f : MvPolynomial σ R) :
    demazureLusztig t h (X i * demazureLusztig t h f) = C t * X j * f := by
  rw [demazureLusztig_X_left_mul, demazureLusztig_demazureLusztig]
  ring

/-- Multiplication by a polynomial fixed by the swap commutes with the Demazure–Lusztig
operator. -/
theorem demazureLusztig_mul_of_rename_eq (t : R) (h : i ≠ j) {g : MvPolynomial σ R}
    (hg : rename (Equiv.swap i j) g = g) (f : MvPolynomial σ R) :
    demazureLusztig t h (g * f) = g * demazureLusztig t h f := by
  rw [demazureLusztig_apply, demazureLusztig_apply, demazure_mul_of_rename_eq h hg]
  ring

/-- Multiplication by a variable outside the pair commutes with the Demazure–Lusztig
operator. -/
theorem demazureLusztig_X_mul_of_ne (t : R) (h : i ≠ j) (hi : l ≠ i) (hj : l ≠ j)
    (f : MvPolynomial σ R) :
    demazureLusztig t h (X l * f) = X l * demazureLusztig t h f :=
  demazureLusztig_mul_of_rename_eq t h (by rw [rename_X, Equiv.swap_apply_of_ne_of_ne hi hj]) f

/-- Injectively renaming variables transports a Demazure–Lusztig operator to the renamed
ordered pair. -/
theorem rename_demazureLusztig {τ : Type*} [DecidableEq τ] {e : σ → τ} (t : R) (h : i ≠ j)
    (he : Function.Injective e) (f : MvPolynomial σ R) :
    rename e (demazureLusztig t h f) = demazureLusztig t (he.ne h) (rename e f) := by
  simp [demazureLusztig_apply, rename_demazure h he]

/-- Demazure–Lusztig operators for disjoint pairs of variables commute. -/
theorem demazureLusztig_comm (t : R) (h : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (demazureLusztig t h) (demazureLusztig t hkl) := by
  refine LinearMap.ext fun f ↦ ?_
  have hc := LinearMap.congr_fun (demazure_comm (R := R) h hkl hik hil hjk hjl).eq f
  simp only [mul_apply_eq_comp] at hc ⊢
  simp only [demazureLusztig_apply, map_sub, map_mul, demazure_mul, demazure_C, rename_C,
    rename_X, demazure_X_of_ne h hik.symm hjk.symm, demazure_X_of_ne h hil.symm hjl.symm,
    demazure_X_of_ne hkl hik hil, demazure_X_of_ne hkl hjk hjl,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
    Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
  linear_combination (C t * X k - X l) * (C t * X i - X j) * hc

/-- Demazure–Lusztig operators on three distinct variables satisfy the braid relation. -/
theorem demazureLusztig_braid (t : R) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    demazureLusztig t hij * demazureLusztig t hjk * demazureLusztig t hij =
      demazureLusztig t hjk * demazureLusztig t hij * demazureLusztig t hjk := by
  refine LinearMap.ext fun f ↦ ?_
  have hb := LinearMap.congr_fun (demazure_braid (R := R) hij hjk hik) f
  simp only [mul_apply_eq_comp] at hb ⊢
  simp only [demazureLusztig_apply, map_sub, map_add, map_mul, demazure_mul, demazure_C,
    rename_C, rename_X, zero_mul, mul_zero, zero_add, add_zero, sub_zero, zero_sub, map_neg,
    demazure_one, neg_zero, demazure_X_left, demazure_X_right, demazure_demazure,
    demazure_X_of_ne hij hik.symm hjk.symm, demazure_X_of_ne hjk hij hik,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, Equiv.swap_apply_of_ne_of_ne hij hik]
  linear_combination -(C t * X i - X j) * (C t * X i - X k) * (C t * X j - X k) * hb

/-- The quadratic Hecke relation `T_i² = (t - 1) T_i + t` for the adjacent operators. -/
@[simp]
theorem adjDemazureLusztig_sq (t : R) (n : ℕ) (i : Fin (n - 1)) :
    adjDemazureLusztig t n i ^ 2 = (t - 1) • adjDemazureLusztig t n i + t • 1 :=
  demazureLusztig_sq t _

/-- The braid relation `T_i T_j T_i = T_j T_i T_j` for adjacent operators with `j = i + 1`. -/
theorem adjDemazureLusztig_braid (t : R) (n : ℕ) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) :
    adjDemazureLusztig t n i * adjDemazureLusztig t n j * adjDemazureLusztig t n i =
      adjDemazureLusztig t n j * adjDemazureLusztig t n i * adjDemazureLusztig t n j := by
  have hj : adjDemazureLusztig t n j =
      demazureLusztig t (i := (⟨i + 1, by omega⟩ : Fin n)) (j := ⟨i + 2, by omega⟩)
        (by simp [Fin.ext_iff]) :=
    demazureLusztig_congr t (Fin.ext hij.symm) (Fin.ext (by dsimp only; omega)) _ _
  rw [adjDemazureLusztig_def, hj]
  exact demazureLusztig_braid t _ _ (by simp [Fin.ext_iff])

/-- Adjacent operators `T_i` and `T_j` with `i + 1 < j` commute. -/
theorem adjDemazureLusztig_comm (t : R) (n : ℕ) {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 < j) :
    Commute (adjDemazureLusztig t n i) (adjDemazureLusztig t n j) := by
  rw [adjDemazureLusztig_def, adjDemazureLusztig_def]
  exact demazureLusztig_comm t _ _ (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega)) (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega))

end TauCeti

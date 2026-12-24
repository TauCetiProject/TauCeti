/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.MapCoeffs

/-!
# Extending a derivation to a polynomial ring, and adjoining a primitive

A derivation `D` of a commutative algebra `A` and a polynomial `v : A[X]` determine a unique
derivation of `A[X]` that extends `D` and sends `X` to `v`. This file constructs it as
`Derivation.extendPolynomial D v`, and proves the chain rule for evaluating polynomials in a ring
with its own derivation. It is the version over an arbitrary base ring of Mathlib's
`Differential.implicitDeriv`, which works with the derivation of a `Differential` ring.

The case `v = C e` adjoins a primitive `X` of the element `e` of `A`. Suppose that `A` is an
algebra over a commutative ring `K` without additive torsion, that the kernel of `D` is the image
of `K`, and that no nonzero `K`-scalar multiple of `e` has a primitive in `A`; when `K` is a field,
the last condition says that `e` has none. Then the kernel of the extension is still the image of
`K`, and differentiation lowers the degree in `X` by at most one. If `K` is a field of
characteristic zero and every element of `A` is a `K`-scalar multiple of `e` plus a derivative,
then every element of `A[X]` has a primitive in `A[X]`: integrate by parts, by induction on the
degree. The motivating case is the ring of analytic functions on an annulus with `e = t⁻¹`, where
`X` is a logarithm of the coordinate `t`.

## Main definitions

* `Derivation.extendPolynomial`: the derivation of `A[X]` extending `D` with `X ↦ v`.

## Main results

* `Derivation.eq_extendPolynomial`: uniqueness of the extension.
* `Derivation.apply_eval₂_eq_mul`: the chain rule for evaluation of polynomials.
* `Derivation.natDegree_le_of_degree_extendPolynomial_C_lt`: adjoining a primitive of an element
  with no exact nonzero scalar multiple, differentiation lowers the degree by at most one.
* `Derivation.extendPolynomial_C_eq_zero_iff`: the kernel after adjoining a primitive.
* `Derivation.extendPolynomial_C_surjective`: existence of primitives after adjoining one.

## References

* H. Furusho, *p-adic multiple zeta values I*, Invent. Math. 155 (2004), §2.1.
* A. Besser and R. de Jeu, *The syntomic regulator for K₄ of curves*, Pacific J. Math. 260
  (2012), §7.
-/

public section

open Polynomial

namespace Derivation

section Extension

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The `R`-derivation of `A[X]` that extends the derivation `D` of `A` and sends `X` to `v`. -/
noncomputable def extendPolynomial (D : Derivation R A A) (v : A[X]) : Derivation R A[X] A[X] :=
  D.mapCoeffsToPolynomial + v • (derivative' (R := A)).restrictScalars R

variable (D : Derivation R A A) (v : A[X])

theorem extendPolynomial_apply (F : A[X]) :
    D.extendPolynomial v F = D.mapCoeffsToPolynomial F + v * derivative F := by
  simp [extendPolynomial]

/-- The extension of `D` agrees with `D` on constant polynomials. -/
@[simp]
theorem extendPolynomial_C (a : A) : D.extendPolynomial v (C a) = C (D a) := by
  simp [extendPolynomial_apply]

/-- The extension of `D` sends the variable to the prescribed polynomial. -/
@[simp]
theorem extendPolynomial_X : D.extendPolynomial v X = v := by
  simp [extendPolynomial_apply]

/-- When the variable has derivative `e : A`, the coefficient of `Xᵏ` in the derivative of `F` is
`D Fₖ + (k + 1) Fₖ₊₁ e`. -/
@[simp]
theorem coeff_extendPolynomial_C (e : A) (F : A[X]) (k : ℕ) :
    (D.extendPolynomial (C e) F).coeff k = D (F.coeff k) + (k + 1) * F.coeff (k + 1) * e := by
  rw [extendPolynomial_apply, coeff_add, coeff_mapCoeffsToPolynomial, coeff_C_mul,
    coeff_derivative]
  ring

variable {D v}

/-- **The chain rule for evaluating polynomials.** Let `ψ : A → B` be a ring homomorphism, `x : B`
and `E` a derivation of `B`. If `E (ψ a) = ψ (D a) J` for all `a`, and `E x = v (x) J`, then
evaluation at `x` along `ψ` carries the extension of `D` with `X ↦ v` to `E`, with the same factor
`J`. -/
theorem apply_eval₂_eq_mul {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    {E : Derivation S B B} {ψ : A →+* B} {x J : B} (hψ : ∀ a, E (ψ a) = ψ (D a) * J)
    (hx : E x = eval₂ ψ x v * J) (F : A[X]) :
    E (eval₂ ψ x F) = eval₂ ψ x (D.extendPolynomial v F) * J := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [eval₂_add, map_add, hF, hG, map_add, eval₂_add, add_mul]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, leibniz, leibniz_pow, extendPolynomial_C,
      extendPolynomial_X, eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, smul_eq_mul,
      nsmul_eq_mul, eval₂_natCast, hψ, hx]
    ring

/-- **Uniqueness of the extension**: a derivation of `A[X]` that extends `D` and sends `X` to `v`
is `D.extendPolynomial v`. -/
theorem eq_extendPolynomial {E : Derivation R A[X] A[X]} (hC : ∀ a, E (C a) = C (D a))
    (hX : E X = v) : E = D.extendPolynomial v := by
  ext1 F
  simpa using apply_eval₂_eq_mul (D := D) (v := v) (E := E) (ψ := C) (x := X) (J := 1)
    (by simp [hC]) (by simp [hX]) F

/-- A ring homomorphism that commutes with derivations also commutes, coefficientwise, with their
extensions to polynomials, when the prescribed derivatives of the variable correspond. -/
theorem extendPolynomial_map {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    {E : Derivation S B B} {φ : A →+* B} (hφ : ∀ a, E (φ a) = φ (D a)) (F : A[X]) :
    E.extendPolynomial (v.map φ) (F.map φ) = (D.extendPolynomial v F).map φ := by
  have hmap (G : A[X]) : G.eval₂ ((C : B →+* B[X]).comp φ) X = G.map φ := by
    rw [← eval₂_map, eval₂_C_X]
  simpa only [hmap, mul_one] using apply_eval₂_eq_mul (D := D) (v := v)
    (E := E.extendPolynomial (v.map φ)) (ψ := (C : B →+* B[X]).comp φ) (x := X) (J := 1)
    (by simp [hφ]) (by simp [hmap]) F

end Extension

/-- In a `Differential` ring, `Derivation.extendPolynomial` is Mathlib's
`Differential.implicitDeriv`. -/
theorem _root_.Differential.implicitDeriv_eq_extendPolynomial {A : Type*} [CommRing A]
    [Differential A] (v : A[X]) :
    Differential.implicitDeriv v = (Differential.deriv (R := A)).extendPolynomial v :=
  eq_extendPolynomial (Differential.implicitDeriv_C v) (Differential.implicitDeriv_X v)

/-! ### Adjoining a primitive -/

section Constants

variable {R A : Type*} [CommRing R] [IsAddTorsionFree R] [CommRing A] [Algebra R A]
  {D : Derivation R A A} {e : A}

/-- **Differentiation lowers the degree by at most one** after adjoining a primitive `X` of an
element `e` no nonzero `R`-scalar multiple of which has a primitive in `A`, when the constants of
`A` come from the base ring `R`: if the derivative of `F` has degree less than `m`, then `F` has
degree at most `m`. Over a field, the condition on `e` follows from `e` having no primitive, by
`Derivation.apply_ne_smul`. -/
theorem natDegree_le_of_degree_extendPolynomial_C_lt
    (hD : ∀ a, D a = 0 → a ∈ (algebraMap R A).range) (he : ∀ c : R, c ≠ 0 → ∀ a, D a ≠ c • e)
    {F : A[X]} {m : ℕ}
    (hF : (D.extendPolynomial (C e) F).degree < m) : F.natDegree ≤ m := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
  have hzero (k : ℕ) (hk : m ≤ k) : D (F.coeff k) + (k + 1) * F.coeff (k + 1) * e = 0 := by
    rw [← coeff_extendPolynomial_C]
    exact coeff_eq_zero_of_degree_lt (hF.trans_le (by exact_mod_cast hk))
  -- The leading coefficient is a nonzero constant `c`, since its derivative is the top one.
  obtain ⟨c, hc⟩ := hD (F.coeff (n + 1)) (by
    simpa [coeff_eq_zero_of_natDegree_lt (show F.natDegree < n + 1 + 1 by omega)] using
      hzero (n + 1) (by omega))
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have hlead : F.leadingCoeff = 0 := by rw [leadingCoeff, hn, Nat.succ_eq_add_one, ← hc, map_zero]
    simp [leadingCoeff_eq_zero.1 hlead] at hn
  -- The next coefficient then exhibits a primitive of `((n + 1) c) e`.
  have h := hzero n (by omega)
  rw [← hc] at h
  refine he ((n + 1) • c) ((nsmul_eq_zero_iff_right n.succ_ne_zero).not.2 hc₀) (-F.coeff n) ?_
  rw [map_neg, neg_eq_iff_add_eq_zero, Algebra.smul_def]
  simpa using h

/-- **The constants after adjoining a primitive.** If the constants of `A` come from the base ring
`R` and no nonzero `R`-scalar multiple of `e` has a primitive in `A`, then adjoining a primitive of
`e` creates no new constants. -/
theorem extendPolynomial_C_eq_zero_iff (hD : ∀ a, D a = 0 → a ∈ (algebraMap R A).range)
    (he : ∀ c : R, c ≠ 0 → ∀ a, D a ≠ c • e) {F : A[X]} :
    D.extendPolynomial (C e) F = 0 ↔ ∃ c : R, F = algebraMap R A[X] c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hF := eq_C_of_natDegree_le_zero
      (natDegree_le_of_degree_extendPolynomial_C_lt (m := 0) hD he (F := F) (by simp [h]))
    rw [hF, extendPolynomial_C, C_eq_zero] at h
    obtain ⟨c, hc⟩ := hD _ h
    exact ⟨c, by rw [hF, ← hc, algebraMap_apply]⟩
  · rintro ⟨c, rfl⟩
    exact map_algebraMap _ c

end Constants

section Primitive

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {D : Derivation K A A} {e : A}

/-- Over a field `K`, if `e` has no primitive, then neither has any nonzero `K`-scalar multiple of
`e`. -/
theorem apply_ne_smul (he : ∀ a, D a ≠ e) {c : K} (hc : c ≠ 0) (a : A) : D a ≠ c • e :=
  fun h ↦ he (c⁻¹ • a) <| by rw [map_smul, h, inv_smul_smul₀ hc]

/-- **Existence of primitives after adjoining one.** If every element of `A` is a `K`-scalar
multiple of `e` plus a derivative, then every polynomial in a primitive `X` of `e` has a primitive
that is again a polynomial in `X`. -/
theorem extendPolynomial_C_surjective [CharZero K] (h : ∀ a, ∃ (c : K) (b : A), a = c • e + D b) :
    Function.Surjective (D.extendPolynomial (C e)) := by
  have hmon (n : ℕ) : ∀ a, ∃ G, D.extendPolynomial (C e) G = C a * X ^ n := by
    induction n with
    | zero =>
      intro a
      obtain ⟨c, b, rfl⟩ := h a
      exact ⟨c • X + C b, by simp [smul_C]⟩
    | succ n ih =>
      intro a
      obtain ⟨c, b, rfl⟩ := h a
      -- Integrate by parts: `b Xⁿ⁺¹` has derivative `(D b) Xⁿ⁺¹ + (n + 1) b e Xⁿ`.
      obtain ⟨G, hG⟩ := ih ((n + 1) * b * e)
      refine ⟨((n + 2 : K)⁻¹ * c) • X ^ (n + 2) + C b * X ^ (n + 1) - G, ?_⟩
      have hn : (n : K) + 2 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
      have hX : D.extendPolynomial (C e) (((n + 2 : K)⁻¹ * c) • X ^ (n + 2)) =
          C (c • e) * X ^ (n + 1) := by
        -- The scalar `(n + 2)⁻¹` cancels the exponent.
        have hc : ((n + 2 : K)⁻¹ * c) * (n + 2 : ℕ) = c := by push_cast; field_simp
        rw [map_smul, leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul, hc, ← smul_C]
        simp only [extendPolynomial_X, smul_eq_mul, smul_mul_assoc, Nat.add_one_sub_one,
          mul_comm (C e)]
      rw [map_sub, map_add, hG, hX, leibniz, leibniz_pow, extendPolynomial_X, extendPolynomial_C]
      simp only [C_add, C_mul, C_eq_natCast, map_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel]
      ring
  intro F
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨F', rfl⟩ := hF
    obtain ⟨G', rfl⟩ := hG
    exact ⟨F' + G', map_add _ _ _⟩
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact hmon n a

end Primitive

end Derivation

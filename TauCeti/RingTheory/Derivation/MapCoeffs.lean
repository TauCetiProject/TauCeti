/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Derivation.BaseChange
import TauCeti.RingTheory.Derivation.Basic

/-!
# Coefficientwise derivations on polynomials and their extensions

Any `R`-derivation `D : Derivation R A A` on a commutative `R`-algebra `A` acts coefficientwise
on the polynomial ring `A[X]`, giving `D.mapCoeffsToPolynomial : Derivation R A[X] A[X]`.

Over commutative rings, Mathlib defines
`Derivation.mapCoeffs : Derivation R A[X] (PolynomialModule A M)`.
This file constructs `Derivation.mapCoeffsToPolynomial` over any commutative semiring `R` and `A`
(without subtraction) by transporting `D.baseChange R[X]` along
`R[X] ⊗[R] A ≃ₐ[R] A ⊗[R] R[X] ≃ₐ[R] A[X]`, and records the comparison theorem
`Derivation.mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer` identifying it with
`PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs` when `R` and `A` are commutative rings.

The same construction in several variables is `D.mapCoeffsToMvPolynomial`.

Adding `v` times the derivative in `X` gives `D.implicitDeriv v`, the extension of `D` to `A[X]`
sending `X` to `v`, which is the `R`-linear form of Mathlib's `Differential.implicitDeriv`. It is
the only such extension, it satisfies the chain rule for evaluating polynomials in a ring with its
own derivation, and it commutes with ring homomorphisms that commute with the derivations.

When `X` is sent to a constant `u : A`, as for a formal logarithm `X` with `dX = u`, its kernel and
image are computed coefficientwise. Suppose `u` is not a derivative modulo constants:
`D a + b u = 0` with `D b = 0` forces `b = 0`. Then, without additive torsion, a descending
induction on the degree shows that the polynomials with derivative a constant polynomial `C w` are
the `f + c X` with `D c = 0` and `D f + c u = w`; in particular the kernel consists of the constants
`C c` with `D c = 0`. Over a `ℚ`-algebra in which every element is `D f + c u` with `D c = 0`,
integration by parts in `X` shows that `D.implicitDeriv (C u)` is surjective.

## Main declarations

* `Derivation.mapCoeffsToPolynomial`: the `R`-derivation on `A[X]` applying `D` coefficientwise.
* `Derivation.mapCoeffsToPolynomial_monomial`:
  `D.mapCoeffsToPolynomial (monomial n a) = monomial n (D a)`.
* `Derivation.coeff_mapCoeffsToPolynomial`: `(D.mapCoeffsToPolynomial f).coeff k = D (f.coeff k)`.
* `Derivation.mapCoeffsToMvPolynomial`: the `R`-derivation on `MvPolynomial σ A` applying `D`
  coefficientwise, with `Derivation.coeff_mapCoeffsToMvPolynomial`.
* `Derivation.mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer`: comparison with Mathlib's
  `Derivation.mapCoeffs` over commutative rings.
* `Derivation.implicitDeriv`: the extension of `D` to `A[X]` sending `X` to a given polynomial.
* `Derivation.apply_eval₂_eq_mul`: the chain rule for evaluation of polynomials.
* `Derivation.apply_mul_apply_eq_eval₂`: if a polynomial `P` and its derivative generate the
  constant `r`, then `r` times the derivative of a root of `P` is a polynomial in that root.
* `Derivation.eq_implicitDeriv` and `Derivation.implicitDeriv_map`: uniqueness of the extension, and
  its compatibility with ring homomorphisms.
* `Derivation.coeff_implicitDeriv`: the coefficient formula when `X` is sent to a constant.
* `Derivation.coeff_succ_eq_zero_of_coeff_implicitDeriv_eq_zero`,
  `Derivation.implicitDeriv_eq_C_iff` and `Derivation.implicitDeriv_eq_zero_iff`: descent from the
  top degree, the primitives of a constant polynomial, and the kernel.
* `Derivation.implicitDeriv_surjective`: surjectivity, by integration by parts.
-/

public section

namespace Derivation

open Polynomial

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The `R`-derivation on `A[X]` obtained by applying `D : Derivation R A A` coefficientwise.
Defined by transporting the scalar extension `D.baseChange R[X]` along
`R[X] ⊗[R] A ≃ₐ[R] A ⊗[R] R[X] ≃ₐ[R] A[X]`; this is the semiring analogue of Mathlib's
`Derivation.mapCoeffs` with target `A[X]`. -/
noncomputable def mapCoeffsToPolynomial (D : Derivation R A A) : Derivation R A[X] A[X] :=
  ((D.baseChange R[X]).restrictScalars R).conjAlgEquiv
    ((Algebra.TensorProduct.comm R R[X] A).trans (polyEquivTensor R A).symm)

/-- Applying `D.mapCoeffsToPolynomial` to a monomial differentiates its coefficient. -/
@[simp]
theorem mapCoeffsToPolynomial_monomial (D : Derivation R A A) (n : ℕ) (a : A) :
    D.mapCoeffsToPolynomial (monomial n a) = monomial n (D a) := by
  simp [mapCoeffsToPolynomial, ← C_mul_X_pow_eq_monomial, Algebra.smul_def]

/-- Applying `D.mapCoeffsToPolynomial` to a constant polynomial `C a` gives `C (D a)`. -/
@[simp]
theorem mapCoeffsToPolynomial_C (D : Derivation R A A) (a : A) :
    D.mapCoeffsToPolynomial (C a) = C (D a) := by
  simp [← monomial_zero_left]

/-- `D.mapCoeffsToPolynomial` kills the indeterminate `X`. -/
@[simp]
theorem mapCoeffsToPolynomial_X (D : Derivation R A A) :
    D.mapCoeffsToPolynomial (X : A[X]) = 0 := by
  simp [← monomial_one_one_eq_X]

/-- Each coefficient of `D.mapCoeffsToPolynomial f` is `D` applied to the corresponding
coefficient of `f`. -/
@[simp]
theorem coeff_mapCoeffsToPolynomial (D : Derivation R A A) (f : A[X]) (k : ℕ) :
    (D.mapCoeffsToPolynomial f).coeff k = D (f.coeff k) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [mapCoeffsToPolynomial_monomial, coeff_monomial, Finsupp.single_apply]
    split_ifs <;> simp

end CommSemiring

section MvPolynomial

variable {R A σ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The `R`-derivation on `MvPolynomial σ A` obtained by applying `D : Derivation R A A`
coefficientwise. Defined, like `Derivation.mapCoeffsToPolynomial`, by transporting the scalar
extension of `D` to `MvPolynomial σ R`. -/
noncomputable def mapCoeffsToMvPolynomial (D : Derivation R A A) :
    Derivation R (MvPolynomial σ A) (MvPolynomial σ A) :=
  ((D.baseChange (MvPolynomial σ R)).restrictScalars R).conjAlgEquiv
    ((Algebra.TensorProduct.comm R (MvPolynomial σ R) A).trans
      ((MvPolynomial.algebraTensorAlgEquiv R A).restrictScalars R))

/-- Applying `D.mapCoeffsToMvPolynomial` to a monomial differentiates its coefficient. -/
@[simp]
theorem mapCoeffsToMvPolynomial_monomial (D : Derivation R A A) (s : σ →₀ ℕ) (a : A) :
    D.mapCoeffsToMvPolynomial (MvPolynomial.monomial s a) = MvPolynomial.monomial s (D a) := by
  simp [mapCoeffsToMvPolynomial, MvPolynomial.smul_monomial]

/-- Applying `D.mapCoeffsToMvPolynomial` to a constant polynomial `C a` gives `C (D a)`. -/
@[simp]
theorem mapCoeffsToMvPolynomial_C (D : Derivation R A A) (a : A) :
    D.mapCoeffsToMvPolynomial (MvPolynomial.C a : MvPolynomial σ A) = MvPolynomial.C (D a) :=
  D.mapCoeffsToMvPolynomial_monomial 0 a

/-- `D.mapCoeffsToMvPolynomial` kills the variables. -/
@[simp]
theorem mapCoeffsToMvPolynomial_X (D : Derivation R A A) (i : σ) :
    D.mapCoeffsToMvPolynomial (MvPolynomial.X i : MvPolynomial σ A) = 0 := by
  simp [MvPolynomial.X]

/-- Each coefficient of `D.mapCoeffsToMvPolynomial p` is `D` applied to the corresponding
coefficient of `p`. -/
@[simp]
theorem coeff_mapCoeffsToMvPolynomial (D : Derivation R A A) (p : MvPolynomial σ A)
    (s : σ →₀ ℕ) : (D.mapCoeffsToMvPolynomial p).coeff s = D (p.coeff s) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial t a =>
    simp only [mapCoeffsToMvPolynomial_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp

/-- Applying a derivation to the coefficients does not enlarge the support. -/
theorem support_mapCoeffsToMvPolynomial_subset (D : Derivation R A A) (p : MvPolynomial σ A) :
    (D.mapCoeffsToMvPolynomial p).support ⊆ p.support := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_mapCoeffsToMvPolynomial] at hs
  exact MvPolynomial.mem_support_iff.2 fun h ↦ hs (by rw [h, map_zero])

end MvPolynomial

section CommRing

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Over commutative rings, `D.mapCoeffsToPolynomial` agrees with Mathlib's coefficientwise
derivation `D.mapCoeffs` transported to `A[X]` via `PolynomialModule.equivPolynomialSelf`. -/
theorem mapCoeffsToPolynomial_eq_equivPolynomialSelf_compDer (D : Derivation R A A) :
    D.mapCoeffsToPolynomial =
      PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs := by
  ext f k
  simp [PolynomialModule.equivPolynomialSelf]

end CommRing

section ImplicitDeriv

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The extension of `D : Derivation R A A` to `A[X]` sending `X` to `v`: it applies `D` to the
coefficients and adds `v` times the derivative in `X`. This is the `R`-linear form of Mathlib's
`Differential.implicitDeriv`, which is only `ℤ`-linear and needs a `Differential A` instance. -/
noncomputable def implicitDeriv (D : Derivation R A A) (v : A[X]) : Derivation R A[X] A[X] :=
  D.mapCoeffsToPolynomial + v • (derivative' (R := A)).restrictScalars R

/-- `D.implicitDeriv v` is the coefficientwise derivative plus `v` times the derivative in `X`. -/
theorem implicitDeriv_apply (D : Derivation R A A) (v : A[X]) (p : A[X]) :
    D.implicitDeriv v p = D.mapCoeffsToPolynomial p + v * derivative p :=
  (rfl)

/-- `D.implicitDeriv v` extends `D`. -/
@[simp]
theorem implicitDeriv_C (D : Derivation R A A) (v : A[X]) (a : A) :
    D.implicitDeriv v (C a) = C (D a) := by
  simp [implicitDeriv_apply]

/-- `D.implicitDeriv v` sends `X` to `v`. -/
@[simp]
theorem implicitDeriv_X (D : Derivation R A A) (v : A[X]) : D.implicitDeriv v X = v := by
  simp [implicitDeriv_apply]

/-- When `X` is sent to a constant `u`, the derivative of the monomial `a Xⁿ` is
`D a Xⁿ + n u a Xⁿ⁻¹`. -/
theorem implicitDeriv_monomial (D : Derivation R A A) (u : A) (n : ℕ) (a : A) :
    D.implicitDeriv (C u) (monomial n a) = monomial n (D a) + monomial (n - 1) (u * (a * n)) := by
  simp [implicitDeriv_apply, derivative_monomial, C_mul_monomial]

/-- **The coefficient formula.** When `X` is sent to a constant `u`, the coefficient of `Xⁿ` in
`D.implicitDeriv (C u) p` is `D pₙ + (n + 1) u pₙ₊₁`. -/
@[simp]
theorem coeff_implicitDeriv (D : Derivation R A A) (u : A) (p : A[X]) (n : ℕ) :
    (D.implicitDeriv (C u) p).coeff n = D (p.coeff n) + u * (p.coeff (n + 1) * (n + 1)) := by
  simp [implicitDeriv_apply, coeff_derivative]

variable {D : Derivation R A A} {v : A[X]}

/-- **The chain rule for evaluating polynomials.** Let `ψ : A → B` be a ring homomorphism, `x : B`
and `E` a derivation of `B`. If `E (ψ a) = ψ (D a) J` for all `a`, and `E x = v (x) J`, then
evaluation at `x` along `ψ` carries the extension of `D` with `X ↦ v` to `E`, with the same factor
`J`. -/
theorem apply_eval₂_eq_mul {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    {E : Derivation S B B} {ψ : A →+* B} {x J : B} (hψ : ∀ a, E (ψ a) = ψ (D a) * J)
    (hx : E x = eval₂ ψ x v * J) (F : A[X]) :
    E (eval₂ ψ x F) = eval₂ ψ x (D.implicitDeriv v F) * J := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => rw [eval₂_add, map_add, hF, hG, map_add, eval₂_add, add_mul]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, leibniz, leibniz_pow, implicitDeriv_C, implicitDeriv_X,
      eval₂_mul, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, smul_eq_mul, nsmul_eq_mul,
      eval₂_natCast, hψ, hx]
    ring

/-- **Uniqueness of the extension**: a derivation of `A[X]` that extends `D` and sends `X` to `v`
is `D.implicitDeriv v`. -/
theorem eq_implicitDeriv {E : Derivation R A[X] A[X]} (hC : ∀ a, E (C a) = C (D a))
    (hX : E X = v) : E = D.implicitDeriv v := by
  ext1 F
  simpa using apply_eval₂_eq_mul (D := D) (v := v) (E := E) (ψ := C) (x := X) (J := 1)
    (by simp [hC]) (by simp [hX]) F

/-- A ring homomorphism that commutes with derivations also commutes, coefficientwise, with their
extensions to polynomials, when the prescribed derivatives of the variable correspond. -/
theorem implicitDeriv_map {S B : Type*} [CommSemiring S] [CommSemiring B] [Algebra S B]
    {E : Derivation S B B} {φ : A →+* B} (hφ : ∀ a, E (φ a) = φ (D a)) (F : A[X]) :
    E.implicitDeriv (v.map φ) (F.map φ) = (D.implicitDeriv v F).map φ := by
  have hmap (G : A[X]) : G.eval₂ ((C : B →+* B[X]).comp φ) X = G.map φ := by
    rw [← eval₂_map, eval₂_C_X]
  simpa only [hmap, mul_one] using apply_eval₂_eq_mul (D := D) (v := v)
    (E := E.implicitDeriv (v.map φ)) (ψ := (C : B →+* B[X]).comp φ) (x := X) (J := 1)
    (by simp [hφ]) (by simp [hmap]) F

/-- In a `Differential` ring, extending the derivation `Differential.deriv` to polynomials gives
Mathlib's `Differential.implicitDeriv`. -/
theorem implicitDeriv_deriv {A : Type*} [CommRing A] [Differential A] (v : A[X]) :
    (Differential.deriv (R := A)).implicitDeriv v = Differential.implicitDeriv v :=
  (eq_implicitDeriv (Differential.implicitDeriv_C v) (Differential.implicitDeriv_X v)).symm

end ImplicitDeriv

/-- **The derivative of a root of a polynomial.** Suppose that `a P + b P' = r` is constant and that
`φ` is compatible with the derivations `δ` of `A` and `D` of `B`. Then for every root `g` of `P` in
`B`, `r D(g)` is the value at `g` of the polynomial `-b P^δ`, where `P^δ` is `P` with its
coefficients differentiated. -/
theorem apply_mul_apply_eq_eval₂ {R S A B : Type*} [CommRing R] [CommSemiring S] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra S B] {δ : Derivation R A A} {D : Derivation S B B}
    {φ : A →+* B} {P a b : A[X]} {r : A} (hD : ∀ x, D (φ x) = φ (δ x))
    (h : a * P + b * derivative P = C r) {g : B} (hg : P.eval₂ φ g = 0) :
    φ r * D g = (-(b * PolynomialModule.equivPolynomial (δ.mapCoeffs P))).eval₂ φ g := by
  let _ := φ.toAlgebra
  have h₁ := (δ.restrictScalars ℤ).apply_aeval_eq' (D.restrictScalars ℤ) (Algebra.linearMap A B)
    (fun x ↦ by simp [RingHom.algebraMap_toAlgebra, hD]) g P
  have h₂ := congrArg (aeval g) h
  rw [← RingHom.algebraMap_toAlgebra φ, ← aeval_def] at hg
  have hδ : (δ.restrictScalars ℤ).mapCoeffs P = δ.mapCoeffs P := by ext; simp
  simp only [hg, map_zero, ← PolynomialModule.aeval_equivPolynomial, smul_eq_mul,
    restrictScalars_apply, hδ] at h₁
  simp only [map_add, map_mul, hg, mul_zero, zero_add, aeval_C] at h₂
  rw [← RingHom.algebraMap_toAlgebra φ, ← aeval_def, ← h₂, map_neg, map_mul]
  linear_combination -aeval g b * h₁

section ImplicitDerivConst

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {D : Derivation R A A}
  {u : A}

/-- **Descent from the top degree.** Let `X` be sent to a constant `u` that is not a derivative
modulo constants: `D a + b u = 0` with `D b = 0` forces `b = 0`. Over a semiring without additive
torsion, if `D.implicitDeriv (C u) p` has no terms of degree at least `m`, then neither has `p` in
degrees above `m`. If `pₖ₊₂ = 0` then `D pₖ₊₁ = 0`, and the coefficient
`D pₖ + (k + 1) pₖ₊₁ u = 0` of `Xᵏ` forces `(k + 1) pₖ₊₁ = 0`. -/
theorem coeff_succ_eq_zero_of_coeff_implicitDeriv_eq_zero [IsAddTorsionFree A]
    (hu : ∀ a b, D b = 0 → D a + b * u = 0 → b = 0) {p : A[X]} {m : ℕ}
    (h : ∀ n, m ≤ n → (D.implicitDeriv (C u) p).coeff n = 0) {k : ℕ} (hk : m ≤ k) :
    p.coeff (k + 1) = 0 := by
  have hc (n : ℕ) (hn : m ≤ n) : D (p.coeff n) + u * (p.coeff (n + 1) * (n + 1)) = 0 := by
    rw [← coeff_implicitDeriv, h n hn]
  refine Nat.decreasingInduction' (motive := fun i ↦ p.coeff (i + 1) = 0) (fun i _ hki h₂ ↦ ?_)
    (le_max_left k p.natDegree) (coeff_eq_zero_of_natDegree_lt (by omega))
  have hD : D (p.coeff (i + 1)) = 0 := by simpa [h₂] using hc (i + 1) (by omega)
  have hb : p.coeff (i + 1) * ((i : A) + 1) = 0 :=
    hu _ _ (by simp [Derivation.leibniz, hD]) (by rw [← hc i (hk.trans hki), mul_comm u])
  rwa [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, nsmul_eq_zero_iff_right i.succ_ne_zero] at hb

/-- **The primitives of a constant polynomial.** If `X` is sent to a constant `u` that is not a
derivative modulo constants, then over a semiring without additive torsion the polynomials with
derivative `C w` are the `f + c X` with `D c = 0` and `D f + c u = w`. -/
theorem implicitDeriv_eq_C_iff [IsAddTorsionFree A]
    (hu : ∀ a b, D b = 0 → D a + b * u = 0 → b = 0) {p : A[X]} {w : A} :
    D.implicitDeriv (C u) p = C w ↔
      ∃ f c, D c = 0 ∧ D f + c * u = w ∧ p = C f + C c * X := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp {k : ℕ} (hk : 1 ≤ k) : p.coeff (k + 1) = 0 :=
      coeff_succ_eq_zero_of_coeff_implicitDeriv_eq_zero hu
        (fun n hn ↦ by simp [h, coeff_C, show n ≠ 0 by omega]) hk
    refine ⟨p.coeff 0, p.coeff 1, ?_, ?_, ?_⟩
    · simpa [hp le_rfl] using congrArg (fun q : A[X] ↦ q.coeff 1) h
    · simpa [mul_comm u] using congrArg (fun q : A[X] ↦ q.coeff 0) h
    · rw [add_comm]
      refine eq_X_add_C_of_natDegree_le_one (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hN
      exact hp (Nat.le_add_right 1 k)
  · rintro ⟨f, c, hc, rfl, rfl⟩
    simp [hc]

/-- **The kernel.** If `X` is sent to a constant `u` that is not a derivative modulo constants,
then over a semiring without additive torsion the kernel of `D.implicitDeriv (C u)` consists of the
constant polynomials `C c` with `D c = 0`. -/
theorem implicitDeriv_eq_zero_iff [IsAddTorsionFree A]
    (hu : ∀ a b, D b = 0 → D a + b * u = 0 → b = 0) {p : A[X]} :
    D.implicitDeriv (C u) p = 0 ↔ ∃ c, D c = 0 ∧ p = C c := by
  rw [← C_0, implicitDeriv_eq_C_iff hu]
  constructor
  · rintro ⟨f, c, hc, hf, rfl⟩
    obtain rfl := hu f c hc hf
    exact ⟨f, by simpa using hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, 0, by simp, by simp [hc], by simp⟩

end ImplicitDerivConst

section ImplicitDerivRing

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {D : Derivation R A A} {u : A}

/-- If `X` is sent to a constant `u` that is not a derivative modulo constants, then over a ring
without additive torsion two polynomials have the same derivative exactly when they differ by a
constant polynomial `C c` with `D c = 0`. -/
theorem implicitDeriv_eq_implicitDeriv_iff [IsAddTorsionFree A]
    (hu : ∀ a b, D b = 0 → D a + b * u = 0 → b = 0) {p q : A[X]} :
    D.implicitDeriv (C u) p = D.implicitDeriv (C u) q ↔ ∃ c, D c = 0 ∧ p = q + C c := by
  rw [← sub_eq_zero, ← map_sub, implicitDeriv_eq_zero_iff hu]
  simp only [sub_eq_iff_eq_add']

variable [Module ℚ A]

/-- **Integration by parts in `X`.** If `D c = 0`, the derivative of `f Xⁿ + (c / (n + 1)) Xⁿ⁺¹` is
`(D f + c u) Xⁿ` plus the lower-degree term `n u f Xⁿ⁻¹`. -/
theorem implicitDeriv_monomial_add_monomial_succ (n : ℕ) (f : A) {c : A} (hc : D c = 0) :
    D.implicitDeriv (C u) (monomial n f + monomial (n + 1) (((n : ℚ) + 1)⁻¹ • c)) =
      monomial n (D f + c * u) + monomial (n - 1) (u * (f * n)) := by
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hcu : u * (((n : ℚ) + 1)⁻¹ • c * ((n + 1 : ℕ) : A)) = c * u := by
    rw [mul_comm u, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_succ,
      smul_inv_smul₀ hn]
  simp only [map_add, implicitDeriv_monomial, map_rat_smul D, hc, smul_zero, monomial_zero_right,
    zero_add, Nat.add_sub_cancel, hcu]
  abel

/-- **Every element has a primitive.** If `X` is sent to a constant `u` such that every element of
`A` is `D f + c u` with `D c = 0`, then over a `ℚ`-algebra `D.implicitDeriv (C u)` is surjective,
by integration by parts in `X`. -/
theorem implicitDeriv_surjective (hu : ∀ a, ∃ f c, D c = 0 ∧ a = D f + c * u) :
    Function.Surjective (D.implicitDeriv (C u)) := by
  -- Monomials `a Xⁿ` have primitives, by induction on `n` using integration by parts.
  have hmono (n : ℕ) : ∀ a : A, ∃ q, D.implicitDeriv (C u) q = monomial n a := by
    induction n with
    | zero =>
      intro a
      obtain ⟨f, c, hc, rfl⟩ := hu a
      exact ⟨_, (implicitDeriv_monomial_add_monomial_succ 0 f hc).trans (by simp)⟩
    | succ n ih =>
      intro a
      obtain ⟨f, c, hc, rfl⟩ := hu a
      obtain ⟨q, hq⟩ := ih (u * (f * ((n + 1 : ℕ) : A)))
      refine ⟨_ - q, (map_sub _ _ _).trans
        ((congrArg₂ (· - ·) (implicitDeriv_monomial_add_monomial_succ (n + 1) f hc) hq).trans ?_)⟩
      rw [Nat.add_sub_cancel, add_sub_cancel_right]
  intro w
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P + Q, map_add _ _ _⟩
  | monomial n a => exact hmono n a

end ImplicitDerivRing

end Derivation

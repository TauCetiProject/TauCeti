/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The truncated derivative `f ↦ f + ε f′`

For a commutative ring `K` and `n ≥ 0` write `B_n = K[t]/(t^{n+1})`. For `n ≥ 1` the map

`d_n : B_n → B_{n-1}[ε]/(ε²), f ↦ f + ε f′`

is a well-defined `K`-algebra homomorphism: the derivative of `t^{n+1}` is `(n + 1) t^n`, which
vanishes in `B_{n-1}`, and `f ↦ f + ε f′` is multiplicative by the Leibniz rule. It is evaluation
of polynomials at `t + ε`. These maps compare the deformation of a representation over `B_n` with
the first-order deformation obtained by differentiating in `t`, in the constancy criterion for
Artinian deformations (Landesman–Litt, Proposition 3.2.1).

The map is indexed here by `m = n - 1`, as `truncatedDerivative K m : B_{m+1} → B_m[ε]`. There is
no `d₀`: `f ↦ f + ε f′` is not well defined on `B₀ = K` (`not_exists_truncatedDerivative_zero`),
since `t = 0` there while `t′ = 1`.

## Main declarations

* `TauCeti.TruncatedPolynomial K n`: the truncated polynomial ring `K[t]/(t^{n+1})`.
* `TauCeti.TruncatedPolynomial.truncatedDerivative K m`: the `K`-algebra homomorphism
  `B_{m+1} → B_m[ε]`, `f ↦ f + ε f′`.

## Main results

* `TauCeti.TruncatedPolynomial.truncatedDerivative_mk`: `d(f) = f + ε f′` on classes of
  polynomials.
* `TauCeti.TruncatedPolynomial.truncatedDerivative_injective`: over a domain of characteristic
  zero, `d_n` is injective for every `n ≥ 1`.
* `TauCeti.TruncatedPolynomial.not_exists_truncatedDerivative_zero`: the formula does not define
  a map on `B₀`.
-/

public section

open Polynomial TrivSqZeroExt

namespace TauCeti

variable (K : Type*) [CommRing K]

/-- The truncated polynomial ring `B_n = K[t]/(t^{n+1})`. -/
abbrev TruncatedPolynomial (n : ℕ) : Type _ :=
  K[X] ⧸ Ideal.span {(X : K[X]) ^ (n + 1)}

namespace TruncatedPolynomial

variable {K}

/-- The class in `B_n` of a polynomial. -/
@[expose] noncomputable def mk (n : ℕ) : K[X] →ₐ[K] TruncatedPolynomial K n :=
  Ideal.Quotient.mkₐ K _

/-- Every element of `B_n` is the class of a polynomial. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk (K := K) n) :=
  Ideal.Quotient.mkₐ_surjective K _

/-- A polynomial vanishes in `B_n` exactly when `t^{n+1}` divides it. -/
theorem mk_eq_zero_iff {n : ℕ} {p : K[X]} : mk n p = 0 ↔ X ^ (n + 1) ∣ p := by
  rw [mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Evaluation at the class of `t` is the class map. -/
theorem aeval_mk_X (n : ℕ) (p : K[X]) : aeval (mk n X) p = mk n p := by
  rw [aeval_algHom_apply, aeval_X_left_apply]

variable (K) in
/-- **The truncated derivative** `d_{m+1} : B_{m+1} → B_m[ε]`, `f ↦ f + ε f′`, as evaluation at
`t + ε`. It is well defined because `(t + ε)^{m+2} = t^{m+2} + (m + 2) t^{m+1} ε` vanishes in
`B_m[ε]`. -/
noncomputable def truncatedDerivative (m : ℕ) :
    TruncatedPolynomial K (m + 1) →ₐ[K] DualNumber (TruncatedPolynomial K m) :=
  Ideal.Quotient.liftₐ _ (aeval (inl (mk m X) + DualNumber.eps)) fun a ha ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have hX : (inl (mk m X) : DualNumber (TruncatedPolynomial K m)) ^ (m + 1) = 0 := by
      rw [inl_pow, ← map_pow, (mk_eq_zero_iff).2 dvd_rfl, inl_zero]
    have hε : (DualNumber.eps : DualNumber (TruncatedPolynomial K m)) ^ 2 = 0 := by
      rw [sq, DualNumber.eps_mul_eps]
    have key := aeval_add_of_sq_eq_zero (X ^ (m + 1 + 1) : K[X])
      (inl (mk m X) : DualNumber (TruncatedPolynomial K m)) DualNumber.eps hε
    rw [map_mul, key, derivative_X_pow, map_mul, aeval_X_pow, aeval_X_pow, Nat.add_sub_cancel,
      pow_succ (inl (mk m X)) (m + 1), hX]
    simp

/-- **`d(f) = f + ε f′`.** -/
theorem truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    truncatedDerivative K m (mk (m + 1) p) = inl (mk m p) + inr (mk m (derivative p)) := by
  have hε : (DualNumber.eps : DualNumber (TruncatedPolynomial K m)) ^ 2 = 0 := by
    rw [sq, DualNumber.eps_mul_eps]
  have hinl (q : K[X]) :
      aeval (inl (mk m X) : DualNumber (TruncatedPolynomial K m)) q = inl (mk m q) := by
    have h := aeval_algHom_apply
      (inlAlgHom K (TruncatedPolynomial K m) (TruncatedPolynomial K m)) (mk m X) q
    rw [aeval_mk_X] at h
    exact h
  change aeval (inl (mk m X) + DualNumber.eps) p = _
  have key := aeval_add_of_sq_eq_zero p
    (inl (mk m X) : DualNumber (TruncatedPolynomial K m)) DualNumber.eps hε
  rw [key, hinl, hinl, DualNumber.eps, inl_mul_inr, smul_eq_mul,
    mul_one]

/-- The first component of `d(f)` is the class of `f` in `B_m`. -/
@[simp]
theorem fst_truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    (truncatedDerivative K m (mk (m + 1) p)).fst = mk m p := by
  simp [truncatedDerivative_mk]

/-- The `ε`-component of `d(f)` is the class of `f′` in `B_m`. -/
@[simp]
theorem snd_truncatedDerivative_mk (m : ℕ) (p : K[X]) :
    (truncatedDerivative K m (mk (m + 1) p)).snd = mk m (derivative p) := by
  simp [truncatedDerivative_mk]

/-- **`d₁(a + b t) = a + b ε`**, in `B₀[ε] = K[ε]`. -/
theorem truncatedDerivative_zero_mk_linear (a b : K) :
    truncatedDerivative K 0 (mk 1 (C a + C b * X)) =
      inl (mk 0 (C a + C b * X)) + inr (mk 0 (C b)) := by
  rw [truncatedDerivative_mk]
  simp

/-- **`d₂(a + b t + c t²) = a + b t + ε (b + 2 c t)`**, in `B₁[ε]`. -/
theorem truncatedDerivative_one_mk_quadratic (a b c : K) :
    truncatedDerivative K 1 (mk 2 (C a + C b * X + C c * X ^ 2)) =
      inl (mk 1 (C a + C b * X)) + inr (mk 1 (C b + C (2 * c) * X)) := by
  have hX2 : mk 1 (C c * X ^ 2 : K[X]) = 0 := mk_eq_zero_iff.2 (dvd_mul_left _ _)
  rw [truncatedDerivative_mk, map_add (mk 1), hX2, add_zero]
  have hd : derivative (C a + C b * X + C c * X ^ 2 : K[X]) = C b + C (2 * c) * X := by
    rw [derivative_add, derivative_add, derivative_C_mul_X, derivative_C,
      derivative_C_mul_X_pow, map_mul]
    norm_num
    ring
  rw [hd]

/-- **There is no `d₀`**: `f ↦ f + ε f′` is not well defined on `B₀ = K[t]/(t)`, since `t = 0`
there while `t′ = 1`. -/
theorem not_exists_truncatedDerivative_zero [Nontrivial K] :
    ¬ ∃ d : TruncatedPolynomial K 0 → DualNumber (TruncatedPolynomial K 0),
      ∀ p : K[X], d (mk 0 p) = inl (mk 0 p) + inr (mk 0 (derivative p)) := by
  rintro ⟨d, hd⟩
  have hX : mk 0 (X : K[X]) = 0 := mk_eq_zero_iff.2 (by rw [zero_add, pow_one])
  have h := (hd X).symm.trans ((congrArg d (hX.trans (map_zero (mk 0)).symm)).trans (hd 0))
  rw [hX, derivative_X, derivative_zero, map_zero, map_one, inl_zero, inr_zero, zero_add,
    add_zero, ← inr_zero] at h
  have h1 : mk 0 (1 : K[X]) = 0 := (map_one (mk 0)).trans (inr_injective h)
  rw [mk_eq_zero_iff, zero_add, pow_one, X_dvd_iff, AddMonoidAlgebra.coeff_one_zero] at h1
  exact one_ne_zero h1

section CharZero

variable [IsDomain K] [CharZero K]

/-- **`d_n` is injective for every `n ≥ 1`** over a domain of characteristic zero: if `f` and
`f′` vanish modulo `t^n`, then `f = t^n g` with `n g(0) = 0`, so `t^{n+1}` divides `f`. -/
theorem truncatedDerivative_injective (m : ℕ) :
    Function.Injective (truncatedDerivative K m) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨p, rfl⟩ := mk_surjective (m + 1) f
  have h1 : mk m p = 0 := by simpa using congrArg TrivSqZeroExt.fst hf
  have h2 : mk m (derivative p) = 0 := by simpa using congrArg TrivSqZeroExt.snd hf
  rw [mk_eq_zero_iff] at h1 h2 ⊢
  obtain ⟨q, rfl⟩ := h1
  rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel] at h2
  have h3 : X ^ m * X ∣ X ^ m * (C ((m + 1 : ℕ) : K) * q) := by
    rw [← pow_succ, ← mul_assoc, mul_comm (X ^ m)]
    exact (dvd_add_left (dvd_mul_right _ _)).1 h2
  have h4 : X ∣ C ((m + 1 : ℕ) : K) * q :=
    (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).1 h3
  rw [X_dvd_iff, coeff_C_mul, mul_eq_zero] at h4
  have hq : X ∣ q := X_dvd_iff.2 (h4.resolve_left (Nat.cast_ne_zero.2 m.succ_ne_zero))
  rw [pow_succ]
  exact mul_dvd_mul_left _ hq

end CharZero

end TruncatedPolynomial

end TauCeti

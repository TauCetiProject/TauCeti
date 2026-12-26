/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.RingTheory.HochschildHomology.HKR
import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.RingTheory.HochschildHomology.QuasiFree

/-!
# Hochschild homology of the polynomial algebra in one variable

Let `k` be a commutative ring. The map
`δ : k[X] → k[X] ⊗ k[X] ⊗ k[X]`, `Xⁿ ↦ ∑_{i < n} Xⁱ ⊗ X ⊗ Xⁿ⁻¹⁻ⁱ`, is a derivation lifting
`p ↦ p ⊗ 1 - 1 ⊗ p`, so `k[X]` is quasi-free and `HHₙ(k[X], M) = 0` for every bimodule `M` and
every `n ≥ 2` (`TauCeti.isZero_hochschildHomology_add_two`). Since `Ω[k[X]⁄k]` is free of rank one,
the forms `Ωⁿ` also vanish for `n ≥ 2`. The antisymmetrization map `εₙ : Ωⁿ → HHₙ(k[X], k[X])` is
bijective in degrees zero and one for every commutative algebra, hence it is bijective in every
degree for `k[X]`: this is the Hochschild–Kostant–Rosenberg theorem for `k[X]`, over an arbitrary
commutative ring `k`. So `HH_*(k[X], k[X])` is `k[X]` in degree zero, `k[X] dX` in degree one, and
zero in the other degrees.

## Main results

* `TauCeti.isZero_hochschildHomology_polynomial`: `HHₙ(k[X], M) = 0` for `n ≥ 2`.
* `KaehlerDifferential.subsingleton_exteriorPower_polynomial`: `Ωⁿ = 0` for `n ≥ 2`.
* `TauCeti.formsToHochschildCommHomology_polynomial_bijective`: `εₙ` is bijective for `k[X]`.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday, *Cyclic Homology*, §3.1 (tensor algebras; `k[X]` is the case of one generator).
-/

public section

open Polynomial
open scoped KaehlerDifferential TensorProduct

universe u

namespace TauCeti

variable {k : Type u} [CommRing k]

section Derivation

variable {A : Type u} [CommRing A] [Algebra k A] (x : A)

/-- The derivation `k[X] → A ⊗ A ⊗ A` over the evaluation at `x`, sending `Xⁿ` to
`∑_{i < n} xⁱ ⊗ x ⊗ xⁿ⁻¹⁻ⁱ`. It is used for `A = k[X]` and `x = X`. -/
private noncomputable def powDerivation : k[X] →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
  Polynomial.lsum fun n ↦ LinearMap.toSpanSingleton k _
    (∑ i ∈ Finset.range n, (x ^ i) ⊗ₜ (x ⊗ₜ (x ^ (n - 1 - i))))

private theorem powDerivation_X_pow (n : ℕ) : powDerivation (k := k) x (X ^ n) =
    ∑ i ∈ Finset.range n, (x ^ i) ⊗ₜ (x ⊗ₜ (x ^ (n - 1 - i))) := by
  rw [← monomial_one_right_eq_X_pow]
  simp [powDerivation, sum_monomial_index]

private theorem powDerivation_X_pow_succ (n : ℕ) : powDerivation (k := k) x (X ^ (n + 1)) =
    x ⊗ₜ (1 ⊗ₜ 1) * powDerivation (k := k) x (X ^ n) + 1 ⊗ₜ (x ⊗ₜ (x ^ n)) := by
  rw [powDerivation_X_pow, powDerivation_X_pow, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', Nat.sub_sub, add_comm]

private theorem powDerivation_X_pow_add (m n : ℕ) : powDerivation (k := k) x (X ^ (m + n)) =
    (x ^ m) ⊗ₜ (1 ⊗ₜ 1) * powDerivation (k := k) x (X ^ n) +
      powDerivation (k := k) x (X ^ m) * 1 ⊗ₜ (1 ⊗ₜ (x ^ n)) := by
  induction m with
  | zero =>
    rw [powDerivation_X_pow x 0]
    simp [← Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [add_right_comm, powDerivation_X_pow_succ, ih, powDerivation_X_pow_succ]
    simp [mul_add, add_mul, ← mul_assoc, add_assoc, pow_succ', pow_add]

/-- The Leibniz rule for `powDerivation`. -/
private theorem powDerivation_mul (p q : k[X]) : powDerivation x (p * q) =
    aeval x p ⊗ₜ (1 ⊗ₜ 1) * powDerivation x q +
      powDerivation x p * 1 ⊗ₜ (1 ⊗ₜ aeval x q) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [add_mul, map_add, hp, hp', TensorProduct.add_tmul]
    abel
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
      simp only [mul_add, map_add, hq, hq', TensorProduct.tmul_add]
      abel
    | monomial n b =>
      rw [← smul_X_eq_monomial, ← smul_X_eq_monomial, smul_mul_smul_comm, ← pow_add]
      simp only [map_smul, powDerivation_X_pow_add, map_pow, aeval_X,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_smul_comm, smul_add]

private theorem tensorMulDiff_tmul_mul (a : A) (w : A ⊗[k] (A ⊗[k] A)) :
    tensorMulDiff k A (a ⊗ₜ (1 ⊗ₜ 1) * w) = a ⊗ₜ 1 * tensorMulDiff k A w := by
  induction w with
  | add w w' h h' => simp only [mul_add, map_add, h, h']
  | tmul b w =>
    induction w with
    | add w w' h h' => simp only [TensorProduct.tmul_add, mul_add, map_add, h, h']
    | tmul c d => simp [mul_sub, mul_assoc]

/-- `powDerivation x p` lifts `p(x) ⊗ 1 - 1 ⊗ p(x)`. -/
private theorem tensorMulDiff_powDerivation (p : k[X]) :
    tensorMulDiff k A (powDerivation x p) = aeval x p ⊗ₜ 1 - 1 ⊗ₜ aeval x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | monomial n a =>
    rw [← smul_X_eq_monomial]
    simp only [map_smul, map_pow, aeval_X, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      ← smul_sub]
    congr 1
    induction n with
    | zero => rw [powDerivation_X_pow]; simp
    | succ n ih =>
      rw [powDerivation_X_pow_succ, map_add, tensorMulDiff_tmul_mul, ih]
      simp [mul_sub, pow_succ']

end Derivation

/-- **The Hochschild homology of `k[X]` vanishes above degree one**, for every bimodule of
coefficients. -/
theorem isZero_hochschildHomology_polynomial (M : Type u) [AddCommGroup M] [Module k M]
    [Module k[X] M] [IsScalarTower k k[X] M] [Module k[X]ᵐᵒᵖ M] [IsScalarTower k k[X]ᵐᵒᵖ M]
    [SMulCommClass k[X] k[X]ᵐᵒᵖ M] {n : ℕ} (hn : 2 ≤ n) :
    CategoryTheory.Limits.IsZero (hochschildHomology k k[X] M n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isZero_hochschildHomology_add_two (powDerivation X)
    (fun p ↦ by rw [tensorMulDiff_powDerivation, aeval_X_left_apply])
    (fun p q ↦ by rw [powDerivation_mul, aeval_X_left_apply, aeval_X_left_apply]) n

variable (k) in
/-- The differential forms of degree `n ≥ 2` on the affine line vanish. -/
theorem _root_.KaehlerDifferential.subsingleton_exteriorPower_polynomial {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (⋀[k[X]]^n Ω[k[X]⁄k]) :=
  have := Module.Invertible.congr (KaehlerDifferential.polynomialEquiv k).symm
  exteriorPower.subsingleton_of_invertible_of_one_lt hn

variable (k) in
/-- **The Hochschild–Kostant–Rosenberg theorem for `k[X]`**: the antisymmetrization map
`εₙ : Ωⁿ → HHₙ(k[X], k[X])` is bijective in every degree, over every commutative ring `k`. -/
theorem formsToHochschildCommHomology_polynomial_bijective (n : ℕ) :
    Function.Bijective (formsToHochschildCommHomology k k[X] n) := by
  obtain hn | hn := Nat.lt_or_ge n 2
  · exact formsToHochschildCommHomology_bijective_of_le_one (Nat.le_of_lt_succ hn)
  · have := KaehlerDifferential.subsingleton_exteriorPower_polynomial k hn
    have h : Subsingleton ((ModuleCat.restrictScalars (algebraMap k k[X])).obj
        (hochschildCommHomology k k[X] k[X] n)) :=
      ModuleCat.subsingleton_of_isZero <|
        (isZero_hochschildHomology_polynomial (k := k) k[X] hn).of_iso
          (hochschildCommHomologyRestrictScalarsIso k k[X] k[X] n)
    -- restriction of scalars to `k` does not change the underlying type
    have : Subsingleton (hochschildCommHomology k k[X] k[X] n) := h
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

end TauCeti

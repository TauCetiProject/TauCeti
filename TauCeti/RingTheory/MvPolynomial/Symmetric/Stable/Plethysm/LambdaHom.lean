/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Plethysm into a special λ-ring is a morphism of λ-rings

Let `Λ` be a special pre-λ structure on a commutative ring `B` and let `g ∈ B`. The plethysm
`f ↦ f[g]` is the ring homomorphism from the ring `Λ_ℤ` of symmetric functions over `ℤ` to `B`
sending each elementary symmetric function `eₙ` to `λⁿ g`. It commutes with the λ-operations
`TauCeti.PreLambdaStructure.symmetricFunction (binomial ℤ)` of `Λ_ℤ`, which are computed in finite
alphabets:

```text
(λⁿ f)[g] = λⁿ (f[g]).
```

The proof uses that both structures are special: the symmetric functions `f` satisfying this for
every `n` contain the integers and `eₘ = λᵐ e₁`, and are closed under sums and products, by the sum
law and by the product and iteration identities on both sides.

Consequently `Λ_ℤ` is the free special λ-ring on the single generator `e₁`: morphisms of pre-λ
structures from `Λ_ℤ` to a special λ-ring correspond to its elements, by evaluation at `e₁`. Any
element of `B` built from `g` by ring operations and iterated λ-operations is the plethysm with `g`
of the same expression in `e₁`, a symmetric function; that symmetric function is determined by its
specializations to finitely many variables, where `e₁` becomes a sum of independent line elements.
So an identity between two such expressions holds for every element of every special λ-ring once it
holds for all finite sums of independent line elements.

As an application, the Adams operations of a special λ-ring commute with its λ-operations,
`ψⁿ (λᵐ x) = λᵐ (ψⁿ x)` for `n ≥ 1`. In `Λ_ℤ` the Adams operation `ψⁿ` is the substitution
`xᵢ ↦ xᵢⁿ` in every finite alphabet, which commutes with the λ-operations, and the identity
transfers along the plethysm with `x`. So each `ψⁿ`, `n ≥ 1`, is an endomorphism of the special
λ-ring.

## Main definitions

* `TauCeti.SymmetricFunction.plethysmHom`: the plethysm `f ↦ f[g]` into a special λ-ring, as a
  morphism of pre-λ structures.
* `TauCeti.PreLambdaStructure.IsSpecial.symmetricFunctionHomEquiv`: morphisms from `Λ_ℤ` to a
  special λ-ring correspond to its elements, by evaluation at `e₁`.
* `TauCeti.PreLambdaStructure.IsSpecial.adamsHom`: an Adams operation `ψⁿ`, `n ≥ 1`, of a special
  λ-ring, as a morphism of pre-λ structures.

## Main results

* `TauCeti.SymmetricFunction.plethysm_lambda`: `(λⁿ f)[g] = λⁿ (f[g])` in a special λ-ring.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_lambda`: `ψⁿ (λᵐ x) = λᵐ (ψⁿ x)` for `n ≥ 1`.

## References

* C. A. Weibel, *The K-book*, §II.4, pp. 93–94.
* D. Knutson, *λ-rings and the representation theory of the symmetric group*, Chapter I.
-/

public noncomputable section

open DirectSum MvPolynomial

namespace TauCeti

open PreLambdaStructure

namespace SymmetricFunction

variable {B : Type*} [CommRing B] {Λ : PreLambdaStructure B}

/-- The plethysm commutes with the λ-operations on integers, since `1` is a line element of both
special structures. -/
private theorem plethysm_lambda_intCast (hΛ : Λ.IsSpecial) (g : B) (c : ℤ) (n : ℕ) :
    plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n c) =
      Λ.lambda n (plethysm ℤ Λ g c) := by
  rw [lambda_intCast_of_isLine_one isSpecial_symmetricFunction_binomial_int.isLine_one,
    map_intCast, map_intCast, lambda_intCast_of_isLine_one hΛ.isLine_one]

/-- If the plethysm commutes with every λ-operation on `f` and on `f'`, then it does on `f + f'`,
by the sum law. -/
private theorem plethysm_lambda_add {g : B} {f f' : SymmetricFunction ℤ}
    (hf : ∀ n, plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n f) =
      Λ.lambda n (plethysm ℤ Λ g f))
    (hf' : ∀ n, plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n f') =
      Λ.lambda n (plethysm ℤ Λ g f'))
    (n : ℕ) :
    plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n (f + f')) =
      Λ.lambda n (plethysm ℤ Λ g (f + f')) := by
  simp only [lambda_add, map_add, map_sum, map_mul, hf, hf']

/-- If the plethysm commutes with every λ-operation on `f` and on `f'`, then it does on `f * f'`,
by the product identity of the two special structures. -/
private theorem plethysm_lambda_mul (hΛ : Λ.IsSpecial) {g : B} {f f' : SymmetricFunction ℤ}
    (hf : ∀ n, plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n f) =
      Λ.lambda n (plethysm ℤ Λ g f))
    (hf' : ∀ n, plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n f') =
      Λ.lambda n (plethysm ℤ Λ g f'))
    (n : ℕ) :
    plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n (f * f')) =
      Λ.lambda n (plethysm ℤ Λ g (f * f')) := by
  rw [isSpecial_symmetricFunction_binomial_int.lambda_mul, map_mul, hΛ.lambda_mul]
  refine (comp_aeval_apply_int (plethysm ℤ Λ g : SymmetricFunction ℤ →+* B) _ _).trans ?_
  congr 1
  ext (r | r) <;> simp [hf, hf']

/-- The plethysm commutes with the λ-operations on `eₘ = λᵐ e₁`, by the iteration identity of the
two special structures. -/
private theorem plethysm_lambda_of_stableEsymm (hΛ : Λ.IsSpecial) (g : B) (m n : ℕ) :
    plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n (of _ m (stableEsymm ℤ m))) =
      Λ.lambda n (plethysm ℤ Λ g (of _ m (stableEsymm ℤ m))) := by
  rw [← symmetricFunction_lambda_of_stableEsymm_one isLine_binomial_one,
    isSpecial_symmetricFunction_binomial_int.lambda_lambda,
    symmetricFunction_lambda_of_stableEsymm_one isLine_binomial_one, plethysm_of_stableEsymm,
    hΛ.lambda_lambda]
  refine (comp_aeval_apply_int (plethysm ℤ Λ g : SymmetricFunction ℤ →+* B) _ _).trans ?_
  simp [Function.comp_def]

/-- **Plethysm into a special λ-ring commutes with the λ-operations**: `(λⁿ f)[g] = λⁿ (f[g])`
for the λ-operations `TauCeti.PreLambdaStructure.symmetricFunction` on the symmetric functions
over `ℤ`, with the binomial structure on the coefficients. -/
theorem plethysm_lambda (hΛ : Λ.IsSpecial) (g : B) (n : ℕ) (f : SymmetricFunction ℤ) :
    plethysm ℤ Λ g ((symmetricFunction (binomial ℤ)).lambda n f) =
      Λ.lambda n (plethysm ℤ Λ g f) := by
  -- `f` is a polynomial in the elementary symmetric functions
  obtain ⟨p, rfl⟩ := esymmAlgHom_surjective ℤ f
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes, eq_intCast]
    exact plethysm_lambda_intCast hΛ g c n
  | add p q hp hq =>
    rw [map_add]
    exact plethysm_lambda_add hp hq n
  | mul_X p r hp =>
    rw [map_mul, esymmAlgHom_X]
    exact plethysm_lambda_mul hΛ hp (plethysm_lambda_of_stableEsymm hΛ g _) n

/-- **The plethysm `f ↦ f[g]` into a special λ-ring**, as a morphism of pre-λ structures from the
symmetric functions over `ℤ`. It is the unique morphism sending `e₁` to `g`. -/
def plethysmHom (hΛ : Λ.IsSpecial) (g : B) :
    PreLambdaHom (symmetricFunction (binomial ℤ)) Λ where
  __ := (plethysm ℤ Λ g : SymmetricFunction ℤ →+* B)
  map_lambda' n f := plethysm_lambda hΛ g n f

@[simp]
theorem coe_plethysmHom (hΛ : Λ.IsSpecial) (g : B) : ⇑(plethysmHom hΛ g) = plethysm ℤ Λ g :=
  (rfl)

end SymmetricFunction

namespace PreLambdaStructure

open SymmetricFunction

variable {R : Type*} [CommRing R] {Λ : PreLambdaStructure R}

/-- **The symmetric functions are the free special λ-ring on one generator**: morphisms of pre-λ
structures from the symmetric functions over `ℤ` to a special λ-ring correspond to its elements, by
evaluation at `e₁`. The inverse sends `x` to the plethysm `f ↦ f[x]`. -/
def IsSpecial.symmetricFunctionHomEquiv (h : Λ.IsSpecial) :
    PreLambdaHom (symmetricFunction (binomial ℤ)) Λ ≃ R where
  toFun φ := φ (of _ 1 (stableEsymm ℤ 1))
  invFun x := plethysmHom h x
  left_inv φ := symmetricFunction_binomial_int_hom_ext <| by simp
  right_inv x := by simp

@[simp]
theorem IsSpecial.symmetricFunctionHomEquiv_apply (h : Λ.IsSpecial)
    (φ : PreLambdaHom (symmetricFunction (binomial ℤ)) Λ) :
    h.symmetricFunctionHomEquiv φ = φ (of _ 1 (stableEsymm ℤ 1)) :=
  (rfl)

@[simp]
theorem IsSpecial.symmetricFunctionHomEquiv_symm_apply (h : Λ.IsSpecial) (x : R) :
    h.symmetricFunctionHomEquiv.symm x = plethysmHom h x :=
  (rfl)

/-- **The Adams operations of a special λ-ring commute with the λ-operations**:
`ψⁿ (λᵐ x) = λᵐ (ψⁿ x)` for `n ≥ 1`. -/
theorem IsSpecial.adams_lambda (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) (m : ℕ) (x : R) :
    Λ.adams n (Λ.lambda m x) = Λ.lambda m (Λ.adams n x) := by
  have : NeZero n := ⟨hn⟩
  -- transfer the identity in the symmetric functions, where `ψⁿ` is a morphism, along `f ↦ f[x]`
  have hx : plethysmHom h x (of _ 1 (stableEsymm ℤ 1)) = x := by simp
  have hψ := congrArg (plethysmHom h x)
    ((symmetricFunctionAdams (binomial ℤ) n).map_lambda m (of _ 1 (stableEsymm ℤ 1)))
  rw [coe_symmetricFunctionAdams, ← symmetricFunction_binomial_int_adams_apply,
    ← symmetricFunction_binomial_int_adams_apply,
    PreLambdaHom.map_adams, PreLambdaHom.map_lambda, PreLambdaHom.map_lambda,
    PreLambdaHom.map_adams, hx] at hψ
  exact hψ

/-- **An Adams operation of a special λ-ring**, `ψⁿ` for `n ≥ 1`, as an endomorphism of pre-λ
structures. -/
def IsSpecial.adamsHom (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) : PreLambdaHom Λ Λ where
  __ := h.adamsRingHom hn
  map_lambda' m x := by simpa using h.adams_lambda hn m x

@[simp]
theorem IsSpecial.coe_adamsHom (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) :
    ⇑(h.adamsHom hn) = Λ.adams n :=
  h.coe_adamsRingHom hn

end PreLambdaStructure

end TauCeti

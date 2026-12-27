/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.JetAlgebra.Basic

/-!
# Base change and products of jet algebras and arc algebras

Jet schemes and arc spaces commute with base change and with fibre products: for `X = Spec A` and
`Y = Spec A'` over `Spec R` and an `R`-algebra `S`, `J_n(X ×_R Spec S / Spec S) = J_n(X) ×_R Spec S`
and `J_n(X ×_R Y) = J_n(X) ×_R J_n(Y)`, for every `n ∈ ℕ ∪ {∞}`. On coordinate rings:

* `S ⊗[R] HasseSchmidtAlgebra R A n ≃ₐ[S] HasseSchmidtAlgebra S (S ⊗[R] A) n`, with
  `s ⊗ a⁽ᵏ⁾ ↦ (s ⊗ a)⁽ᵏ⁾`;
* `HasseSchmidtAlgebra R (A ⊗[R] A') n ≃ₐ[R]
  HasseSchmidtAlgebra R A n ⊗[R] HasseSchmidtAlgebra R A' n`, with
  `(a ⊗ a')⁽ᵏ⁾ ↦ ∑_{i + j = k} a⁽ⁱ⁾ ⊗ a'⁽ʲ⁾` for `k ≤ n`.

Both follow from the universal property `TauCeti.HasseSchmidtAlgebra.homEquiv`: both sides of each
isomorphism classify the same Hasse–Schmidt derivations, by
`TauCeti.HasseSchmidtDerivation.liftBaseChangeEquiv` and
`TauCeti.HasseSchmidtDerivation.tensorProductEquiv`.

## Main definitions

* `TauCeti.HasseSchmidtAlgebra.baseChangeAlgEquiv`: base change of the algebra of Hasse–Schmidt
  derivations.
* `TauCeti.HasseSchmidtAlgebra.tensorAlgEquiv`: the algebra of Hasse–Schmidt derivations of a
  tensor product is the tensor product of the algebras of Hasse–Schmidt derivations.

## Main results

* `TauCeti.HasseSchmidtAlgebra.homEquiv_comp_baseChangeAlgEquiv_symm`,
  `TauCeti.HasseSchmidtAlgebra.homEquiv_comp_tensorAlgEquiv`: the two isomorphisms on points.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Lemmas 5.5 and 5.7.
-/

public section

noncomputable section

open Finset
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace TauCeti.HasseSchmidtAlgebra

open HasseSchmidtDerivation

variable {R : Type*} [CommRing R] {A A' : Type*} [CommSemiring A] [Algebra R A] [CommSemiring A']
  [Algebra R A'] {n : ℕ∞}

/-! ### Base change -/

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The `R`-algebra map `a⁽ᵏ⁾ ↦ (1 ⊗ a)⁽ᵏ⁾`, which classifies the universal Hasse–Schmidt derivation
of `S ⊗[R] A` restricted to `A`. -/
private def baseChangeAux :
    HasseSchmidtAlgebra R A n →ₐ[R] HasseSchmidtAlgebra S (S ⊗[R] A) n :=
  (homEquiv R A n _).symm ((liftBaseChangeEquiv S).symm (universalDerivation S (S ⊗[R] A) n))

private theorem baseChangeAux_jetCoord (a : A) (k : ℕ) :
    baseChangeAux S (jetCoord R n a k) = jetCoord S n (1 ⊗ₜ[R] a) k := by
  simp [baseChangeAux]

/-- **Base change of jet algebras and arc algebras** (Vojta, Lemma 5.5): for an `R`-algebra `S`,
`S ⊗[R] HasseSchmidtAlgebra R A n ≃ₐ[S] HasseSchmidtAlgebra S (S ⊗[R] A) n`, with
`s ⊗ a⁽ᵏ⁾ ↦ (s ⊗ a)⁽ᵏ⁾`. Geometrically, for `X = Spec A`, the jet scheme of the base change
`X ×_R Spec S` over `Spec S` is the base change `J_n(X) ×_R Spec S`. -/
def baseChangeAlgEquiv :
    S ⊗[R] HasseSchmidtAlgebra R A n ≃ₐ[S] HasseSchmidtAlgebra S (S ⊗[R] A) n :=
  AlgEquiv.ofAlgHom (AlgHom.liftEquiv R S _ _ (baseChangeAux S))
    ((homEquiv S (S ⊗[R] A) n _).symm
      ((includeRight.compHasseSchmidtDerivation (universalDerivation R A n)).liftBaseChange S))
    (by
      ext x k
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [jetCoord_add, map_add, hx, hy]
      | tmul s a =>
        simp [baseChangeAux_jetCoord, ← jetCoord_smul, TensorProduct.smul_tmul'])
    (by ext; simp [baseChangeAux_jetCoord])

@[simp]
theorem baseChangeAlgEquiv_tmul_jetCoord (s : S) (a : A) (k : ℕ) :
    baseChangeAlgEquiv S (s ⊗ₜ jetCoord R n a k) = jetCoord S n (s ⊗ₜ[R] a) k := by
  simp [baseChangeAlgEquiv, baseChangeAux_jetCoord, ← jetCoord_smul, TensorProduct.smul_tmul']

@[simp]
theorem baseChangeAlgEquiv_symm_jetCoord_tmul (s : S) (a : A) (k : ℕ) :
    (baseChangeAlgEquiv S).symm (jetCoord S n (s ⊗ₜ[R] a) k) = s ⊗ₜ jetCoord R n a k := by
  rw [AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_tmul_jetCoord]

/-- **Base change on points**: the Hasse–Schmidt derivation of `S ⊗[R] A` classified by an
`S`-algebra map `g` out of `S ⊗[R] HasseSchmidtAlgebra R A n` is the extension of scalars of the
Hasse–Schmidt derivation of `A` classified by the restriction of `g`. -/
theorem homEquiv_comp_baseChangeAlgEquiv_symm {T : Type*} [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (g : S ⊗[R] HasseSchmidtAlgebra R A n →ₐ[S] T) :
    homEquiv S (S ⊗[R] A) n T (g.comp (baseChangeAlgEquiv S).symm.toAlgHom) =
      (homEquiv R A n T ((g.restrictScalars R).comp includeRight)).liftBaseChange S := by
  apply (liftBaseChangeEquiv S).symm.injective
  ext
  simp

end BaseChange

/-! ### Products -/

section TensorProduct

/-- **Jet algebras and arc algebras of a tensor product** (Vojta, Lemma 5.7):
`HasseSchmidtAlgebra R (A ⊗[R] A') n ≃ₐ[R]
HasseSchmidtAlgebra R A n ⊗[R] HasseSchmidtAlgebra R A' n`, with
`(a ⊗ a')⁽ᵏ⁾ ↦ ∑_{i + j = k} a⁽ⁱ⁾ ⊗ a'⁽ʲ⁾` for `k ≤ n`. Geometrically,
`J_n(Spec A ×_R Spec A') = J_n(Spec A) ×_R J_n(Spec A')`. -/
def tensorAlgEquiv : HasseSchmidtAlgebra R (A ⊗[R] A') n ≃ₐ[R]
    HasseSchmidtAlgebra R A n ⊗[R] HasseSchmidtAlgebra R A' n :=
  AlgEquiv.ofAlgHom
    ((homEquiv R _ n _).symm
      (productMap (includeLeft.compHasseSchmidtDerivation (universalDerivation R A n))
        (includeRight.compHasseSchmidtDerivation (universalDerivation R A' n))))
    (Algebra.TensorProduct.productMap (map includeLeft) (map includeRight))
    (by ext <;> simp)
    (by
      ext x k
      rcases lt_or_ge n k with hk | hk
      · simp [jetCoord_eq_zero_of_lt hk]
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [jetCoord_add, map_add, hx, hy]
      | tmul a a' =>
        -- `a ⊗ a' = (a ⊗ 1) * (1 ⊗ a')`, and both sides are given by the Leibniz rule.
        conv_rhs => rw [← mul_one a, ← one_mul a', ← Algebra.TensorProduct.tmul_mul_tmul,
          jetCoord_mul hk]
        simp [productMap_apply_tmul _ _ hk])

@[simp]
theorem tensorAlgEquiv_jetCoord_tmul {k : ℕ} (hk : (k : ℕ∞) ≤ n) (a : A) (a' : A') :
    tensorAlgEquiv (jetCoord R n (a ⊗ₜ[R] a') k) =
      ∑ p ∈ antidiagonal k, jetCoord R n a p.1 ⊗ₜ jetCoord R n a' p.2 := by
  simp [tensorAlgEquiv, productMap_apply_tmul _ _ hk]

@[simp]
theorem tensorAlgEquiv_map_includeLeft (x : HasseSchmidtAlgebra R A n) :
    tensorAlgEquiv (map (includeLeft : A →ₐ[R] A ⊗[R] A') x) = x ⊗ₜ 1 := by
  rw [← AlgEquiv.eq_symm_apply]
  simp [tensorAlgEquiv]

@[simp]
theorem tensorAlgEquiv_map_includeRight (x : HasseSchmidtAlgebra R A' n) :
    tensorAlgEquiv (map (includeRight : A' →ₐ[R] A ⊗[R] A') x) = 1 ⊗ₜ x := by
  rw [← AlgEquiv.eq_symm_apply]
  simp [tensorAlgEquiv]

@[simp high]
theorem tensorAlgEquiv_jetCoord_tmul_one (a : A) (k : ℕ) :
    tensorAlgEquiv (jetCoord R n (a ⊗ₜ[R] (1 : A')) k) = jetCoord R n a k ⊗ₜ 1 := by
  simpa using tensorAlgEquiv_map_includeLeft (A' := A') (jetCoord R n a k)

@[simp high]
theorem tensorAlgEquiv_jetCoord_one_tmul (a' : A') (k : ℕ) :
    tensorAlgEquiv (jetCoord R n ((1 : A) ⊗ₜ[R] a') k) = 1 ⊗ₜ jetCoord R n a' k := by
  simpa using tensorAlgEquiv_map_includeRight (A := A) (jetCoord R n a' k)

@[simp]
theorem tensorAlgEquiv_symm_tmul (x : HasseSchmidtAlgebra R A n) (x' : HasseSchmidtAlgebra R A' n) :
    tensorAlgEquiv.symm (x ⊗ₜ x') =
      map (includeLeft : A →ₐ[R] A ⊗[R] A') x * map (includeRight : A' →ₐ[R] A ⊗[R] A') x' :=
  (rfl)

/-- **Products on points**: the Hasse–Schmidt derivation of `A ⊗[R] A'` classified by `g`
composed with `TauCeti.HasseSchmidtAlgebra.tensorAlgEquiv` is the product of the Hasse–Schmidt
derivations of `A` and `A'` classified by the restrictions of `g` to the two factors. -/
theorem homEquiv_comp_tensorAlgEquiv {T : Type*} [CommRing T] [Algebra R T]
    (g : HasseSchmidtAlgebra R A n ⊗[R] HasseSchmidtAlgebra R A' n →ₐ[R] T) :
    homEquiv R (A ⊗[R] A') n T (g.comp tensorAlgEquiv.toAlgHom) =
      productMap (homEquiv R A n T (g.comp includeLeft))
        (homEquiv R A' n T (g.comp includeRight)) := by
  apply tensorProductEquiv.injective
  ext <;> simp

end TensorProduct

end TauCeti.HasseSchmidtAlgebra

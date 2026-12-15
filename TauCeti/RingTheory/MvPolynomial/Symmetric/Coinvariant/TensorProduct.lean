/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Splitting the coinvariant algebra into two blocks of variables

Divide the variables `x₀, …, xₙ₊ₘ₋₁` into the first `n` and the last `m`. A symmetric polynomial
in all `n + m` variables is a polynomial in the symmetric polynomials of the two blocks, since
`e_r(x) = ∑_(i + j = r) eᵢ(x₀, …, xₙ₋₁) eⱼ(xₙ, …, xₙ₊ₘ₋₁)`. Hence
the coinvariant algebra of `n + m` variables maps onto the tensor product of the coinvariant
algebras of the two blocks, sending the first `n` variables to the left factor and the last `m`
to the right factor (`TauCeti.PolynomialCoinvariant.toTensorProduct`). This holds over every
commutative ring.

The map `toTensorProduct` realizes, as a quotient of the restriction of the coinvariant module of
the nilHecke algebra `NHₙ₊ₘ` to `NHₙ ⊗ NHₘ`, the outer tensor product of the two smaller
coinvariant modules.

## Main results

* `TauCeti.PolynomialCoinvariant.toTensorProduct`: the algebra map from the coinvariants of
  `n + m` variables to the tensor product of those of `n` and `m` variables.
* `TauCeti.PolynomialCoinvariant.toTensorProduct_surjective`: it is surjective.
* `TauCeti.PolynomialCoinvariant.induction_on_mk_rename_castAdd_mul`: the coinvariants of
  `n + m` variables are sums of products of a class in the first block and one in the last.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for the coinvariant module and its parabolic restrictions.
-/

public section

noncomputable section

namespace TauCeti

namespace PolynomialCoinvariant

open MvPolynomial
open scoped TensorProduct

variable (R : Type*) [CommRing R] (n m : ℕ)

/-- The images in the tensor product of the coinvariant algebras of `n` and `m` variables of the
`n + m` variables: the first `n` in the left factor and the last `m` in the right factor. -/
abbrev tensorProductVariables :
    Fin (n + m) → PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) :=
  Fin.append (fun i ↦ mk R (Fin n) (X i) ⊗ₜ 1) (fun j ↦ 1 ⊗ₜ mk R (Fin m) (X j))

variable {R n m}

/-- The positive elementary symmetric polynomials of all `n + m` variables vanish in the tensor
product of the coinvariant algebras of the two blocks. -/
private theorem aeval_tensorProductVariables_esymm (r : ℕ) :
    aeval (tensorProductVariables R n m) (esymm (Fin (n + m)) R (r + 1)) = 0 := by
  refine aeval_append_esymm_succ_eq_zero (fun k ↦ ?_) (fun k ↦ ?_) r
  · have h : (aeval fun i ↦ mk R (Fin n) (X i) ⊗ₜ[R] (1 : PolynomialCoinvariant R (Fin m))) =
        (Algebra.TensorProduct.includeLeft : PolynomialCoinvariant R (Fin n) →ₐ[R] _).comp
          (mk R (Fin n)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    simp [h, mk_of_isSymmetric (esymm_isSymmetric _ _ _), constantCoeff_esymm]
  · have h : (aeval fun j ↦ (1 : PolynomialCoinvariant R (Fin n)) ⊗ₜ[R] mk R (Fin m) (X j)) =
        (Algebra.TensorProduct.includeRight : PolynomialCoinvariant R (Fin m) →ₐ[R] _).comp
          (mk R (Fin m)) :=
      MvPolynomial.algHom_ext fun j ↦ by simp
    simp [h, mk_of_isSymmetric (esymm_isSymmetric _ _ _), constantCoeff_esymm]

variable (R n m)

/-- **Splitting the coinvariant algebra into two blocks.** The algebra map from the coinvariants
of `n + m` variables to the tensor product of the coinvariants of the first `n` and of the last
`m` variables. -/
def toTensorProduct : PolynomialCoinvariant R (Fin (n + m)) →ₐ[R]
    PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m) :=
  Ideal.Quotient.liftₐ _ (aeval (tensorProductVariables R n m))
    (fun _ hp ↦ RingHom.mem_ker.mp ((symmetricAugmentationIdeal_le_ker_iff).mpr
      aeval_tensorProductVariables_esymm hp))

variable {R n m}

/-- The block splitting evaluates a polynomial representative at the variables of the two
blocks. -/
@[simp]
theorem toTensorProduct_mk (p : MvPolynomial (Fin (n + m)) R) :
    toTensorProduct R n m (mk R (Fin (n + m)) p) = aeval (tensorProductVariables R n m) p := by
  rw [mk_def, toTensorProduct, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- A polynomial in the first `n` variables goes to the left tensor factor. -/
-- Simplify this composite before the general representative rule expands it.
@[simp 1100]
theorem toTensorProduct_mk_rename_castAdd (p : MvPolynomial (Fin n) R) :
    toTensorProduct R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p)) =
      mk R (Fin n) p ⊗ₜ 1 := by
  have h : ((toTensorProduct R n m).comp ((mk R (Fin (n + m))).comp (rename (Fin.castAdd m)))) =
      Algebra.TensorProduct.includeLeft.comp (mk R (Fin n)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  simpa using AlgHom.congr_fun h p

/-- A polynomial in the last `m` variables goes to the right tensor factor. -/
-- Simplify this composite before the general representative rule expands it.
@[simp 1100]
theorem toTensorProduct_mk_rename_natAdd (p : MvPolynomial (Fin m) R) :
    toTensorProduct R n m (mk R (Fin (n + m)) (rename (Fin.natAdd n) p)) =
      1 ⊗ₜ mk R (Fin m) p := by
  have h : ((toTensorProduct R n m).comp ((mk R (Fin (n + m))).comp (rename (Fin.natAdd n)))) =
      Algebra.TensorProduct.includeRight.comp (mk R (Fin m)) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  simpa using AlgHom.congr_fun h p

/-- A product of a class in the first block and a class in the last block splits as the pure
tensor of the two classes. -/
theorem toTensorProduct_mk_rename_castAdd_mul (p₁ : MvPolynomial (Fin n) R)
    (p₂ : MvPolynomial (Fin m) R) :
    toTensorProduct R n m (mk R (Fin (n + m)) (rename (Fin.castAdd m) p₁) *
        mk R (Fin (n + m)) (rename (Fin.natAdd n) p₂)) =
      mk R (Fin n) p₁ ⊗ₜ mk R (Fin m) p₂ := by
  rw [map_mul, toTensorProduct_mk_rename_castAdd, toTensorProduct_mk_rename_natAdd,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **The block splitting is surjective.** -/
theorem toTensorProduct_surjective : Function.Surjective (toTensorProduct R n m) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨p₁, rfl⟩ := mk_surjective a
    obtain ⟨p₂, rfl⟩ := mk_surjective b
    exact ⟨_, toTensorProduct_mk_rename_castAdd_mul p₁ p₂⟩
  | add s t hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, map_add _ a b⟩

/-- **Coinvariants of two blocks of variables.** To prove a property of every class of the
coinvariant algebra of `n + m` variables that is stable under addition, it suffices to prove it
for the products of a class of a polynomial in the first `n` variables and a class of a
polynomial in the last `m` variables. -/
@[elab_as_elim]
theorem induction_on_mk_rename_castAdd_mul {motive : PolynomialCoinvariant R (Fin (n + m)) → Prop}
    (q : PolynomialCoinvariant R (Fin (n + m)))
    (mul : ∀ (p₁ : MvPolynomial (Fin n) R) (p₂ : MvPolynomial (Fin m) R),
      motive (mk R (Fin (n + m)) (rename (Fin.castAdd m) p₁) *
        mk R (Fin (n + m)) (rename (Fin.natAdd n) p₂)))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive q := by
  -- Split a representative through `R[X ⊕ Y] ≃ R[X] ⊗ R[Y]` (`MvPolynomial.tensorEquivSum`).
  let ψ : MvPolynomial (Fin n) R ⊗[R] MvPolynomial (Fin m) R →ₐ[R]
      PolynomialCoinvariant R (Fin (n + m)) :=
    (mk R _).comp ((tensorEquivSum R (Fin n) (Fin m) R).trans
      (renameEquiv R finSumFinEquiv)).toAlgHom
  have hψ : ψ = Algebra.TensorProduct.lift ((mk R _).comp (rename (Fin.castAdd m)))
      ((mk R _).comp (rename (Fin.natAdd n))) fun _ _ ↦ Commute.all _ _ :=
    Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun i ↦ by simp [ψ])
      (MvPolynomial.algHom_ext fun j ↦ by simp [ψ])
  obtain ⟨t, rfl⟩ := mk_surjective.comp
    ((tensorEquivSum R (Fin n) (Fin m) R).trans (renameEquiv R finSumFinEquiv)).surjective q
  change motive (ψ t)
  rw [hψ]
  induction t using TensorProduct.inductionOn with
  | tmul p₁ p₂ => exact mul p₁ p₂
  | add s t hs ht => simpa only [map_add] using add _ _ hs ht

end PolynomialCoinvariant

end TauCeti

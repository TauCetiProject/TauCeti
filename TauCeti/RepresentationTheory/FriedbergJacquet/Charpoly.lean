/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Separable.Expand
public import TauCeti.LinearAlgebra.Charpoly.CyclicBlock
public import TauCeti.RepresentationTheory.FriedbergJacquet.SymmetricRepresentation

import TauCeti.LinearAlgebra.Charpoly.Inverse

/-!
# The characteristic polynomial of the off-diagonal block

Let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional signed hermitian spaces of the same sign over a
field `K` with involution, and let `X : W₂ → W₁`. Its off-diagonal block
`δ(X) = [[0, X], [-X^τ, 0]]` in the infinitesimal symmetric space of the unitary Friedberg–Jacquet
pair `(U(W₁ ⊥ W₂), U(W₁) × U(W₂))` squares to the block-diagonal endomorphism `diag(r₁(X), r₂(X))`
built from the signed contractions `r₁(X) = -X X^τ` and `r₂(X) = -X^τ X`
(`TauCeti.FriedbergJacquet.offDiagonalBlock_sq`). Its characteristic polynomial is that of the
contraction with `T ^ 2` substituted for `T`:

  `charpoly δ(X) (T) = charpoly r₁(X) (T ^ 2)`

when `W₁` and `W₂` have the same dimension (`TauCeti.FriedbergJacquet.charpoly_offDiagonalBlock`),
and up to a power of `T` in general.

This is how regular semisimplicity of `δ(X)` is read off the contraction. Away from
characteristic `2`, `δ(X)` has a separable characteristic polynomial exactly when `r₁(X)` has one
and is invertible (`TauCeti.FriedbergJacquet.separable_charpoly_offDiagonalBlock_iff`): an
eigenvalue `0` of `r₁(X)` becomes a repeated eigenvalue `0` of `δ(X)`. In particular a Hom map whose
off-diagonal block has a separable characteristic polynomial is invertible, in every
characteristic (`TauCeti.FriedbergJacquet.bijective_of_separable_charpoly_offDiagonalBlock`).

For instance, for the standard rank-two hermitian spaces and `X = diag(1, 0)`, the contraction
`r₁(X) = diag(-1, 0)` has the separable characteristic polynomial `T (T + 1)`, but `δ(X)` has
characteristic polynomial `T ^ 2 (T ^ 2 + 1)`, with the double root `0`.

## Main results

* `TauCeti.FriedbergJacquet.offDiagonalBlock_sq`: `δ(X) ^ 2 = diag(r₁(X), r₂(X))`.
* `TauCeti.FriedbergJacquet.X_pow_finrank_mul_charpoly_offDiagonalBlock`: the characteristic
  polynomial of `δ(X)` in terms of that of `r₁(X)`, for arbitrary dimensions.
* `TauCeti.FriedbergJacquet.charpoly_offDiagonalBlock`: the equal-dimension form
  `charpoly δ(X) = charpoly r₁(X) (T ^ 2)`.
* `TauCeti.FriedbergJacquet.separable_charpoly_offDiagonalBlock_iff`: `δ(X)` has a separable
  characteristic polynomial exactly when `r₁(X)` does and is invertible.
* `TauCeti.FriedbergJacquet.bijective_of_separable_charpoly_offDiagonalBlock`: then `X` is
  invertible.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1 (the discussion before
  Proposition 2.1, and Lemma 2.4).
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] {σ : K →+* K} {ε : ℤˣ}
  (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)
  [FiniteDimensional K V₂]

/-- The off-diagonal block squares to the block-diagonal endomorphism of the two contractions:
`δ(X) ^ 2 = diag(r₁(X), r₂(X))`. -/
theorem offDiagonalBlock_sq (X : V₂ →ₗ[K] V₁) :
    offDiagonalBlock H₁ H₂ X ^ 2 =
      (leftContraction H₁ H₂ X).prodMap (rightContraction H₁ H₂ X) := by
  ext v <;> simp [sq]

variable [FiniteDimensional K V₁]

/-- The characteristic polynomial of the off-diagonal block `δ(X)` is that of the contraction
`r₁(X) = -X X^τ` with `T ^ 2` substituted for `T`, up to powers of `T` accounting for the
dimensions: `T ^ dim W₁ * charpoly δ(X) (T) = T ^ dim W₂ * charpoly r₁(X) (T ^ 2)`. -/
theorem X_pow_finrank_mul_charpoly_offDiagonalBlock (X : V₂ →ₗ[K] V₁) :
    Polynomial.X ^ finrank K V₁ * (offDiagonalBlock H₁ H₂ X).charpoly =
      Polynomial.X ^ finrank K V₂ * Polynomial.expand K 2 (leftContraction H₁ H₂ X).charpoly := by
  have hδ : offDiagonalBlock H₁ H₂ X = (X ∘ₗ LinearMap.snd K V₁ V₂).prod
      ((-signedHermitianHomAdjoint H₂ H₁ X) ∘ₗ LinearMap.fst K V₁ V₂) :=
    LinearMap.ext fun v ↦ by simp
  rw [hδ, leftContraction_def, ← LinearMap.comp_neg]
  exact LinearMap.X_pow_finrank_mul_charpoly_prod_comp_snd_comp_fst _ _

/-- When `W₁` and `W₂` have the same dimension, the characteristic polynomial of the off-diagonal
block `δ(X)` is that of the contraction `r₁(X) = -X X^τ` with `T ^ 2` substituted for `T`:
`charpoly δ(X) (T) = charpoly r₁(X) (T ^ 2)`. -/
theorem charpoly_offDiagonalBlock (h : finrank K V₁ = finrank K V₂) (X : V₂ →ₗ[K] V₁) :
    (offDiagonalBlock H₁ H₂ X).charpoly =
      Polynomial.expand K 2 (leftContraction H₁ H₂ X).charpoly := by
  have := X_pow_finrank_mul_charpoly_offDiagonalBlock H₁ H₂ X
  rw [h] at this
  exact (Polynomial.isRegular_X_pow _).left.eq_iff.mp this

/-- **Regular semisimplicity through contraction.** Away from characteristic `2` and when `W₁` and
`W₂` have the same dimension, the off-diagonal block `δ(X)` has a separable characteristic
polynomial exactly when the contraction `r₁(X) = -X X^τ` has a separable characteristic polynomial
and is invertible. -/
theorem separable_charpoly_offDiagonalBlock_iff (h2 : (2 : K) ≠ 0)
    (h : finrank K V₁ = finrank K V₂) (X : V₂ →ₗ[K] V₁) :
    (offDiagonalBlock H₁ H₂ X).charpoly.Separable ↔
      (leftContraction H₁ H₂ X).charpoly.Separable ∧ IsUnit (leftContraction H₁ H₂ X) := by
  rw [charpoly_offDiagonalBlock H₁ H₂ h, Polynomial.separable_expand_iff one_lt_two
    (by exact_mod_cast h2), LinearMap.isUnit_iff_isUnit_det,
    ← LinearMap.isUnit_coeff_zero_charpoly_iff, isUnit_iff_ne_zero]

/-- When `W₁` and `W₂` have the same dimension, a Hom map `X : W₂ → W₁` whose off-diagonal block
`δ(X)` has a separable characteristic polynomial is invertible. -/
theorem bijective_of_separable_charpoly_offDiagonalBlock (h : finrank K V₁ = finrank K V₂)
    {X : V₂ →ₗ[K] V₁} (hX : (offDiagonalBlock H₁ H₂ X).charpoly.Separable) :
    Function.Bijective X := by
  rw [charpoly_offDiagonalBlock H₁ H₂ h] at hX
  -- the contraction `r₁(X) = -X X^τ` is invertible, so `X` is surjective
  have hr : IsUnit (leftContraction H₁ H₂ X) := by
    rw [LinearMap.isUnit_iff_isUnit_det, ← LinearMap.isUnit_coeff_zero_charpoly_iff,
      isUnit_iff_ne_zero]
    exact hX.coeff_zero_ne_zero_of_expand one_lt_two
  have hsurj : Function.Surjective X := fun v ↦ by
    obtain ⟨w, hw⟩ := (Module.End.isUnit_iff _).mp hr |>.2 v
    exact ⟨-signedHermitianHomAdjoint H₂ H₁ X w, by simpa using hw⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.symm).mpr hsurj, hsurj⟩

end TauCeti.FriedbergJacquet

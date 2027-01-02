/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Shalika.Functional
public import TauCeti.RepresentationTheory.Coinduced.Range
public import TauCeti.RepresentationTheory.Coinduced.CharacterTwist

/-!
# Realization of Shalika models by matrix coefficients

For the Shalika subgroup `S` of `G = GL₂ₙ(R)`, consider functions satisfying
`W(sg) = η(det a) ψ(tr X) W(g)` for `s = u(X) diag(a, a)`. Right translation on these
functions is Mathlib's `Representation.coind` of the Shalika character.

A Shalika functional `ℓ` gives the intertwiner `ℓ.coindLift` sending
`v ↦ (g ↦ ℓ(ρ(g)v))` into this ambient representation. Its image `ℓ.coindLift.range` is
the Shalika model attached to the chosen functional.
For irreducible `ρ` and nonzero `ℓ`, `ℓ.coindLiftRangeEquiv`
identifies `ρ` with this image. When `ρ` is smooth, the image lies in smooth induction and
consists of locally constant functions.

The coefficient map is Frobenius reciprocity `Representation.coindLiftEquiv` for the
Shalika character. Its inverse recovers the functional by evaluation at the identity.

For smooth irreducible representations of a separable group over an uncountable
algebraically closed field, `Projectivization.coindLiftRange_bijective_of_isSmooth`
identifies the lines of functionals with the copies of the representation in this function
space. Thus uniqueness of the embedded model amounts to multiplicity at most one for the
functionals. The parametrization does not assert this multiplicity bound.

The isomorphism `ShalikaFunctional.modelCharTwistEquiv` sends `W(g)` to `μ(det g) W(g)`
and replaces `η` by `η μ²`. At `diag(g, 1)` the determinant simplifies to `det g`, giving
the character factor in the local Friedberg–Jacquet integral.

## References

* H. Grobner and A. Raghuram, *On the arithmetic of Shalika models and the critical values of
  L-functions for GL(2n)*, Amer. J. Math. 136 (2014), 675–728, §§3.1, 3.3, 3.8.
-/

public noncomputable section

open Matrix Representation

namespace TauCeti

variable {n R k V : Type*} [Fintype n] [DecidableEq n] [CommRing R]

section Semiring

variable [CommSemiring k] [AddCommMonoid V] [Module k V]
  {ρ : Representation k (GL (n ⊕ n) R) V} {η : Rˣ →* kˣ} {ψ : AddChar R kˣ}

/-- Right translation on all functions transforming on the left by the Shalika character.
Its smooth vectors give the ambient smooth induction over a nonarchimedean local field. -/
abbrev shalikaCoind (n : Type*) [Fintype n] [DecidableEq n] (η : Rˣ →* kˣ) (ψ : AddChar R kˣ) :=
  coind (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ))

section

variable (W : coindV (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ)))

/-- Left translation by a Shalika element multiplies values by its character. -/
theorem shalikaCoind_apply_mul_left (s : shalikaSubgroup n R) (g : GL (n ⊕ n) R) :
    W.val (s.val * g) = (shalikaCharacter n η ψ s : k) * W.val g :=
  (mem_coindV.mp W.property s g).trans (ofLinearCharacter_apply _ _ _)

/-- The upper unipotent block acts through the additive character of the trace. -/
@[simp]
theorem shalikaCoind_apply_upperBlockGL_mul (X : Matrix n n R) (g : GL (n ⊕ n) R) :
    W.val (upperBlockGL X * g) = (ψ (trace X) : k) * W.val g := by
  simpa using shalikaCoind_apply_mul_left W
    ⟨upperBlockGL X, upperBlockGL_mem_shalikaSubgroup X⟩ g

/-- The doubled diagonal block acts through the multiplicative character of the determinant. -/
@[simp]
theorem shalikaCoind_apply_fromBlocksGL_mul (a : GL n R) (g : GL (n ⊕ n) R) :
    W.val (fromBlocksGL (a, a) * g) = (η (GeneralLinearGroup.det a) : k) * W.val g := by
  simpa using shalikaCoind_apply_mul_left W
    ⟨fromBlocksGL (a, a), fromBlocksGL_mem_shalikaSubgroup a⟩ g

/-- Central translation acts through the power of the multiplicative character given by
the block size. -/
@[simp]
theorem shalikaCoind_apply_scalar_mul (z : Rˣ) (g : GL (n ⊕ n) R) :
    W.val (GeneralLinearGroup.scalar (n ⊕ n) z * g) = (η z : k) ^ Fintype.card n * W.val g := by
  simpa using shalikaCoind_apply_mul_left W
    ⟨GeneralLinearGroup.scalar (n ⊕ n) z, scalar_mem_shalikaSubgroup z⟩ g

/-- A function belongs to the Shalika space exactly when it satisfies the two translation
laws for upper unipotent and doubled diagonal blocks. -/
theorem mem_shalikaCoind_iff {F : GL (n ⊕ n) R → k} :
    F ∈ coindV (shalikaSubgroup n R).subtype (ofLinearCharacter (shalikaCharacter n η ψ)) ↔
      (∀ (X : Matrix n n R) g, F (upperBlockGL X * g) = (ψ (trace X) : k) * F g) ∧
      (∀ (a : GL n R) g,
        F (fromBlocksGL (a, a) * g) = (η (GeneralLinearGroup.det a) : k) * F g) := by
  constructor
  · intro h
    exact ⟨shalikaCoind_apply_upperBlockGL_mul ⟨F, h⟩, shalikaCoind_apply_fromBlocksGL_mul ⟨F, h⟩⟩
  · rintro ⟨hu, hd⟩
    refine mem_coindV.mpr fun s g ↦ ?_
    obtain ⟨x, rfl⟩ := (shalikaEquiv n R).surjective s
    simp [shalikaHom_apply, mul_assoc, hu, hd, mul_left_comm]

end

/-! ### Determinant twists -/

section

variable (μ : Rˣ →* kˣ)

/-- Multiplication by `μ ∘ det` intertwines twisted right translation on all Shalika functions
with right translation for the character `η μ²`. -/
def shalikaCoindCharTwistEquiv :
    (charTwist (μ.comp GeneralLinearGroup.det) (shalikaCoind n η ψ)).Equiv
      (shalikaCoind n (η * μ ^ 2) ψ) :=
  ((ofLinearCharacter (shalikaCharacter n η ψ)).charTwistCoindEquiv
    (shalikaSubgroup n R).subtype (μ.comp GeneralLinearGroup.det)).trans
      (.mk (LinearEquiv.ofEq _ _ (by
        congr 1
        ext s
        simp [shalikaCharacter_mul_pow_two, mul_comm])) fun g ↦ by
          ext W x
          simp [shalikaCoind])

/-- Pointwise formula for twisting the ambient function space. -/
@[simp]
theorem shalikaCoindCharTwistEquiv_apply (W : coindV (shalikaSubgroup n R).subtype
    (ofLinearCharacter (shalikaCharacter n η ψ))) (g : GL (n ⊕ n) R) :
    (shalikaCoindCharTwistEquiv μ W).val g = (μ (GeneralLinearGroup.det g) : k) * W.val g := by
  simp [shalikaCoindCharTwistEquiv]

/-- The inverse removes the determinant character pointwise. -/
@[simp]
theorem shalikaCoindCharTwistEquiv_symm_apply
    (W : coindV (shalikaSubgroup n R).subtype
      (ofLinearCharacter (shalikaCharacter n (η * μ ^ 2) ψ))) (g : GL (n ⊕ n) R) :
    ((shalikaCoindCharTwistEquiv (η := η) μ).symm W).val g =
      (↑(μ (GeneralLinearGroup.det g))⁻¹ : k) * W.val g := by
  rw [Units.eq_inv_mul_iff_mul_eq, ← shalikaCoindCharTwistEquiv_apply,
    Representation.Equiv.apply_symm_apply]

end

namespace ShalikaFunctional

variable (ℓ : ShalikaFunctional ρ η ψ) (μ : Rˣ →* kˣ)

/-- Twisting a coefficient gives the coefficient of the same vector for the twisted
functional, with new multiplicative character `η μ²`. -/
@[simp]
theorem shalikaCoindCharTwistEquiv_coindLift (v : V) :
    shalikaCoindCharTwistEquiv μ (ℓ.coindLift v) =
      (charTwistLinearEquiv μ ℓ).coindLift v := by
  ext g
  simp

/-- The image of the entire model under pointwise twisting is the model of the twist. -/
@[simp]
theorem map_range_coindLift_shalikaCoindCharTwistEquiv :
    (LinearMap.range ℓ.coindLift.toLinearMap).map
        (shalikaCoindCharTwistEquiv μ).toIntertwiningMap.toLinearMap =
      LinearMap.range (charTwistLinearEquiv μ ℓ).coindLift.toLinearMap := by
  rw [← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext fun v ↦ ℓ.shalikaCoindCharTwistEquiv_coindLift μ v

/-- The twist of the right translation action on the model is equivalent to the right
translation action on the model attached to the twisted functional. -/
def modelCharTwistEquiv :
    (charTwist (μ.comp GeneralLinearGroup.det) ℓ.coindLift.range.toRepresentation).Equiv
      (charTwistLinearEquiv μ ℓ).coindLift.range.toRepresentation :=
  (charTwistToRepresentationEquiv (μ.comp GeneralLinearGroup.det) ℓ.coindLift.range).trans <|
    (shalikaCoindCharTwistEquiv μ).ofSubrepresentations _
      (charTwistLinearEquiv μ ℓ).coindLift.range (by simp)

/-- The model isomorphism multiplies each value by the determinant character. -/
@[simp]
theorem modelCharTwistEquiv_apply (W : ℓ.coindLift.range.toSubmodule) (g : GL (n ⊕ n) R) :
    (ℓ.modelCharTwistEquiv μ W).val.val g = (μ (GeneralLinearGroup.det g) : k) * W.val.val g := by
  simp [modelCharTwistEquiv]

/-- The inverse model isomorphism divides out the determinant character. -/
@[simp]
theorem modelCharTwistEquiv_symm_apply (W : (charTwistLinearEquiv μ ℓ).coindLift.range.toSubmodule)
    (g : GL (n ⊕ n) R) :
    ((ℓ.modelCharTwistEquiv μ).symm W).val.val g =
      (↑(μ (GeneralLinearGroup.det g))⁻¹ : k) * W.val.val g := by
  rw [Units.eq_inv_mul_iff_mul_eq, ← modelCharTwistEquiv_apply,
    Representation.Equiv.apply_symm_apply]

end ShalikaFunctional

end Semiring

end TauCeti

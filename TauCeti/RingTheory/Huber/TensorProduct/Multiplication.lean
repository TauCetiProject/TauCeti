/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.QuotientMapping
public import TauCeti.RingTheory.Huber.TensorProduct.Pair

/-!
# The multiplication morphism of a completed tensor square of Huber pairs

Let `A → B` be an adic homomorphism into a complete Hausdorff Huber ring and `(B, B⁺)` a Huber
pair. The multiplication map `B ⊗̂_A B → B`, `b ⊗ b' ↦ b * b'`
(`TauCeti.Huber.CompletedTensor.mulRingHom`), is a morphism of Huber pairs
`(B, B⁺) ⊗̂_A (B, B⁺) → (B, B⁺)`: it is the morphism induced by the universal property from two
copies of the identity. Both coprojections are right inverse to it, so it is a quotient mapping
of Huber pairs, with closed kernel because `B` is Hausdorff.

Since `Spa` turns `(B, B⁺) ⊗̂_A (B, B⁺)` into the fibre product of `Spa(B, B⁺)` with itself over
`Spa(A, A⁺)`, the multiplication morphism is the ring-level form of the diagonal; its being a
quotient mapping with closed kernel is what makes the affinoid diagonal a closed immersion.

## Main definitions

* `TauCeti.Huber.Pair.completedTensor.mul`: the multiplication morphism
  `(B, B⁺) ⊗̂_A (B, B⁺) → (B, B⁺)`.

## Main results

* `TauCeti.Huber.Pair.completedTensor.mul_comp_inl`,
  `TauCeti.Huber.Pair.completedTensor.mul_comp_inr`: both coprojections are right inverse to the
  multiplication morphism.
* `TauCeti.Huber.Pair.completedTensor.isQuotientMapping_mul`: the multiplication morphism is a
  quotient mapping of Huber pairs.
* `TauCeti.Huber.Pair.completedTensor.isClosed_ker_mul`: its kernel is closed.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.2 and (1.4.1).
* B. Zavyalov, *Quotients of admissible formal schemes and adic spaces by finite groups*,
  arXiv:2102.02762v2,
  Appendix B.7, Lemma B.7.3 and its proof (the diagonal is `Spa` of the multiplication map).
-/

public section

namespace TauCeti.Huber.Pair.completedTensor

variable (A : Type*) {B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B]
  [T0Space B] [IsHuberRing B] [Algebra A B] [IsAdicHom (algebraMap A B)] (T : Pair B)

/-- **The multiplication morphism** `(B, B⁺) ⊗̂_A (B, B⁺) → (B, B⁺)` of Huber pairs, for a
complete Hausdorff Huber ring `B` over `A`: the morphism induced by two copies of the identity,
sending `b ⊗ b'` to `b * b'`. -/
noncomputable def mul : Hom (T.completedTensor A T) T :=
  lift (Hom.id T) (Hom.id T) rfl

/-- The underlying ring homomorphism of the multiplication morphism is the multiplication map
`B ⊗̂_A B → B`. -/
@[simp]
theorem toRingHom_mul : (mul A T).toRingHom = CompletedTensor.mulRingHom A B :=
  CompletedTensor.hom_ext (mul A T).continuous_toRingHom (CompletedTensor.continuous_mulRingHom A B)
    (by ext; simp [mul]) (by ext; simp [mul])

/-- The left coprojection is a right inverse of the multiplication morphism. -/
@[simp]
theorem mul_comp_inl : (mul A T).comp (inl A T T) = Hom.id T :=
  lift_comp_inl _ _ _

/-- The right coprojection is a right inverse of the multiplication morphism. -/
@[simp]
theorem mul_comp_inr : (mul A T).comp (inr A T T) = Hom.id T :=
  lift_comp_inr _ _ _

/-- **The multiplication morphism is a quotient mapping of Huber pairs**: the ring map
`B ⊗̂_A B → B` is an open surjection, and `B⁺` is the image of the plus ring of the completed
tensor square. -/
theorem isQuotientMapping_mul : (mul A T).IsQuotientMapping :=
  Hom.isQuotientMapping_of_comp_eq_id (mul_comp_inl A T)

/-- The kernel of the multiplication morphism is closed, since `B` is Hausdorff. -/
theorem isClosed_ker_mul :
    IsClosed (RingHom.ker (mul A T).toRingHom : Set (CompletedTensor A B B)) :=
  RingHom.ker_eq (mul A T).toRingHom ▸ isClosed_singleton.preimage (mul A T).continuous_toRingHom

end TauCeti.Huber.Pair.completedTensor

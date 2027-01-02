/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.RingTheory.TensorProduct.Twist

import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Base change of an algebra along a ring homomorphism

For a ring homomorphism `f : A →+* B` and an `A`-algebra `S`, the extension of scalars
`TauCeti.TensorAlong f S = B ⊗[A, f] S` is a `B`-algebra through its left factor, commutative when
`S` is. Ring homomorphisms from it to a commutative semiring are pairs of ring homomorphisms out of
`B` and `S` that agree on `A` (`TauCeti.TensorAlong.liftRingHom`,
`TauCeti.TensorAlong.ringHom_ext`), so for commutative `S` it is the pushout of `f` and `A → S`.
The `B`-algebra homomorphisms out of it are determined on `S`
(`TauCeti.TensorAlong.algHom_ext`). As for modules, the `A`-algebra structure `f.toAlgebra` on `B`
is not installed as an instance, so that `B = A` with `f` an endomorphism is allowed. In that case,
for commutative `S`, `B ⊗[A, f] S` is the twist `TauCeti.AlgebraTwist f S`
(`TauCeti.TensorAlong.algebraTwistEquiv`).

If `S` is commutative and formally étale, étale or weakly étale over `A`, then so is `B ⊗[A, f] S`
over `B`. If `f` is faithfully flat, then so is `S → B ⊗[A, f] S`
(`TauCeti.TensorAlong.faithfullyFlat_includeRightRingHom`).

## Main definitions

* `TauCeti.TensorAlong.instSemiring`, `TauCeti.TensorAlong.instCommSemiring`,
  `TauCeti.TensorAlong.instCommRing`, `TauCeti.TensorAlong.instAlgebra`: the `B`-algebra
  `B ⊗[A, f] S`.
* `TauCeti.TensorAlong.includeRightRingHom`: the ring homomorphism `s ↦ 1 ⊗ s`.
* `TauCeti.TensorAlong.liftRingHom`: the ring homomorphism out of `B ⊗[A, f] S` given by compatible
  ring homomorphisms out of `B` and `S`.
* `TauCeti.TensorAlong.algebraTwistEquiv`: the comparison with the twist along an endomorphism.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.TensorAlong

section Semiring

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B)
  (S : Type*) [Semiring S] [Algebra A S]

/-- The extension of scalars of an algebra is a semiring, with
`(b ⊗ s) * (b' ⊗ s') = (b * b') ⊗ (s * s')`. -/
instance instSemiring : Semiring (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : Semiring (B ⊗[A] S))

/-- The extension of scalars of a commutative algebra is a commutative semiring. -/
instance instCommSemiring (S : Type*) [CommSemiring S] [Algebra A S] :
    CommSemiring (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : CommSemiring (B ⊗[A] S))

/-- `B ⊗[A, f] S` is a `B`-algebra through its left factor. -/
instance instAlgebra : Algebra B (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : Algebra B (B ⊗[A] S))

variable {f S}

@[simp]
theorem tmul_mul_tmul (b b' : B) (s s' : S) :
    (tmul b s * tmul b' s' : TensorAlong f S) = tmul (b * b') (s * s') := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; Algebra.TensorProduct.tmul_mul_tmul b b' s s'

@[simp]
theorem tmul_pow (b : B) (s : S) (n : ℕ) :
    (tmul b s ^ n : TensorAlong f S) = tmul (b ^ n) (s ^ n) := by
  simp only [tmul_def]
  exact letI := f.toAlgebra; Algebra.TensorProduct.tmul_pow b s n

theorem one_def : (1 : TensorAlong f S) = tmul 1 1 := by
  rw [tmul_def]
  exact letI := f.toAlgebra; Algebra.TensorProduct.one_def

@[simp]
theorem algebraMap_apply (b : B) : algebraMap B (TensorAlong f S) b = tmul b 1 := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_tmul', smul_eq_mul, mul_one]

variable (f S) in
/-- The ring homomorphism `s ↦ 1 ⊗ s` from `S` to `B ⊗[A, f] S`. As an `f`-semilinear map it is
`TauCeti.TensorAlong.includeRight`. -/
def includeRightRingHom : S →+* TensorAlong f S where
  __ := includeRight f S
  map_one' := by simp [one_def]
  map_mul' s s' := by simp
  map_zero' := by simp

@[simp]
theorem includeRightRingHom_apply (s : S) : includeRightRingHom f S s = tmul 1 s :=
  includeRight_apply s

/-- Scalars of `A` pass from the right factor to the left one through `f`. -/
theorem one_tmul_algebraMap (a : A) :
    (tmul 1 (algebraMap A S a) : TensorAlong f S) = tmul (f a) 1 := by
  rw [Algebra.algebraMap_eq_smul_one, tmul_smul, mul_one]

/-- The square formed by `f`, `A → S` and the two maps to `B ⊗[A, f] S` commutes, in terms of the
ring homomorphisms. -/
theorem includeRightRingHom_algebraMap (a : A) :
    includeRightRingHom f S (algebraMap A S a) = algebraMap B (TensorAlong f S) (f a) := by
  rw [includeRightRingHom_apply, one_tmul_algebraMap, algebraMap_apply]

variable {C : Type*}

/-- Ring homomorphisms out of `B ⊗[A, f] S` agree once they agree on `B` and on `S`. -/
@[ext high]
theorem ringHom_ext [Semiring C] {φ ψ : TensorAlong f S →+* C}
    (hB : φ.comp (algebraMap B _) = ψ.comp (algebraMap B _))
    (hS : φ.comp (includeRightRingHom f S) = ψ.comp (includeRightRingHom f S)) : φ = ψ := by
  let := f.toAlgebra
  -- By definition, the algebra map of `B ⊗[A] S` is `includeLeftRingHom`.
  refine Algebra.TensorProduct.ringHom_ext hB (RingHom.ext fun s ↦ ?_)
  simpa [tmul_def] using congr($hS s)

/-- `B`-algebra homomorphisms out of `B ⊗[A, f] S` agree once they agree on the tensors `1 ⊗ s`. -/
@[ext high]
theorem algHom_ext [Semiring C] [Algebra B C] {φ ψ : TensorAlong f S →ₐ[B] C}
    (h : ∀ s : S, φ (tmul 1 s) = ψ (tmul 1 s)) : φ = ψ :=
  AlgHom.toLinearMap_injective (TensorAlong.ext h)

end Semiring

section Lift

variable {A B : Type*} [CommSemiring A] [CommSemiring B] {f : A →+* B}
  {S : Type*} [Semiring S] [Algebra A S]
  {C : Type*} [CommSemiring C] (g : B →+* C) (h : S →+* C)
  (H : ∀ a, h (algebraMap A S a) = g (f a))

/-- **The universal property of `B ⊗[A, f] S`.** Ring homomorphisms `g` on `B` and `h` on `S` that
agree on `A`, in the sense that `h a = g (f a)`, induce the ring homomorphism `b ⊗ s ↦ g b * h s` on
`B ⊗[A, f] S`. -/
def liftRingHom : TensorAlong f S →+* C :=
  letI := f.toAlgebra
  Algebra.TensorProduct.liftRingHom g h (RingHom.ext fun a ↦ (H a).symm)

@[simp]
theorem liftRingHom_tmul (b : B) (s : S) : liftRingHom g h H (tmul b s) = g b * h s := by
  rw [tmul_def]
  exact letI := f.toAlgebra; Algebra.TensorProduct.liftRingHom_tmul g h _ b s

@[simp]
theorem liftRingHom_comp_algebraMap : (liftRingHom g h H).comp (algebraMap B _) = g := by
  ext; simp

@[simp]
theorem liftRingHom_comp_includeRightRingHom :
    (liftRingHom g h H).comp (includeRightRingHom f S) = h := by
  ext; simp

variable (f) in
/-- If the structure map `A → S` is bijective, so is that of the base change `B ⊗[A, f] S`. -/
theorem algebraMap_bijective (hS : Function.Bijective (algebraMap A S)) :
    Function.Bijective (algebraMap B (TensorAlong f S)) :=
  letI := f.toAlgebra
  -- By definition, the algebra map of `B ⊗[A, f] S` is `includeLeft`.
  Algebra.TensorProduct.includeLeft_bijective (S := B) hS

end Lift

section Twist

variable {A : Type*} [CommSemiring A] {S : Type*} [CommSemiring S] [Algebra A S]

/-- The twist of an algebra along an endomorphism `φ` of its scalars is its base change along `φ`,
the two tautological maps agreeing. On the underlying modules this is
`TauCeti.AlgebraTwist.moduleTwistEquiv`, by
`TauCeti.TensorAlong.algebraTwistEquiv_toLinearEquiv`. -/
def algebraTwistEquiv (φ : A →+* A) (S : Type*) [CommSemiring S] [Algebra A S] :
    AlgebraTwist φ S ≃ₐ[A] TensorAlong φ S :=
  AlgEquiv.ofAlgHom
    (AlgebraTwist.lift φ S (includeRightRingHom φ S) fun a ↦ by simp [one_tmul_algebraMap])
    { liftRingHom (algebraMap A _) (AlgebraTwist.mk φ S) fun a ↦ by simp with
      commutes' := fun a ↦ by simp }
    (AlgHom.toRingHom_injective <| ringHom_ext (by ext; simp) (by ext; simp))
    (AlgebraTwist.algHom_ext φ S fun s ↦ by simp)

@[simp]
theorem algebraTwistEquiv_mk (φ : A →+* A) (s : S) :
    algebraTwistEquiv φ S (AlgebraTwist.mk φ S s) = tmul 1 s := by
  simp [algebraTwistEquiv]

@[simp]
theorem algebraTwistEquiv_symm_tmul (φ : A →+* A) (a : A) (s : S) :
    (algebraTwistEquiv φ S).symm (tmul a s) = a • AlgebraTwist.mk φ S s := by
  rw [AlgEquiv.symm_apply_eq, map_smul, algebraTwistEquiv_mk, smul_tmul', smul_eq_mul, mul_one]

variable (S) in
/-- On the underlying modules, `algebraTwistEquiv` is the comparison
`TauCeti.AlgebraTwist.moduleTwistEquiv` of the twist with the extension of scalars. -/
@[simp]
theorem algebraTwistEquiv_toLinearEquiv (φ : A →+* A) :
    (algebraTwistEquiv φ S).toLinearEquiv = AlgebraTwist.moduleTwistEquiv φ S := by
  apply LinearEquiv.symm_bijective.injective
  ext x
  induction x using inductionOn with
  | tmul a s => simp [← AlgEquiv.toLinearEquiv_symm]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Twist

section Ring

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
  (S : Type*) [CommRing S] [Algebra A S]

/-- The extension of scalars of a commutative algebra over a ring is a commutative ring. -/
instance instCommRing : CommRing (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : CommRing (B ⊗[A] S))

/-- Formally étale algebras are stable under base change along a ring homomorphism. -/
instance instFormallyEtale [Algebra.FormallyEtale A S] :
    Algebra.FormallyEtale B (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : Algebra.FormallyEtale B (B ⊗[A] S))

/-- Étale algebras are stable under base change along a ring homomorphism. -/
instance instEtale [Algebra.Etale A S] : Algebra.Etale B (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : Algebra.Etale B (B ⊗[A] S))

/-- Weakly étale algebras are stable under base change along a ring homomorphism. -/
instance instWeaklyEtale [Algebra.WeaklyEtale A S] : Algebra.WeaklyEtale B (TensorAlong f S) :=
  letI := f.toAlgebra
  (inferInstance : Algebra.WeaklyEtale B (B ⊗[A] S))

variable {f} in
/-- Faithfully flat ring homomorphisms are stable under base change: if `f : A →+* B` is faithfully
flat, then so is the map `s ↦ 1 ⊗ s` from `S` to `B ⊗[A, f] S`. -/
theorem faithfullyFlat_includeRightRingHom (hf : f.FaithfullyFlat) :
    (includeRightRingHom f S).FaithfullyFlat := by
  let := f.toAlgebra
  have : Module.FaithfullyFlat A B :=
    RingHom.faithfullyFlat_algebraMap_iff.1 (by rwa [RingHom.algebraMap_toAlgebra])
  -- By definition, `B ⊗[A, f] S` is `B ⊗[A] S`. As an algebra through the right factor, it is
  -- isomorphic to `S ⊗[A] B`.
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := B) (B := S)
  have h : (algebraMap S (B ⊗[A] S)).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2
    (.of_linearEquiv S (S ⊗[A] B) (Algebra.TensorProduct.commRight A S B).symm.toLinearEquiv)
  have key : algebraMap S (B ⊗[A] S) = includeRightRingHom f S := RingHom.ext fun s ↦ by
    rw [includeRightRingHom_apply, tmul_def, Algebra.TensorProduct.right_algebraMap_apply]
  rwa [key] at h

end Ring

end TauCeti.TensorAlong

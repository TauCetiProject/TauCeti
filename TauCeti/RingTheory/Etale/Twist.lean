/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.TensorProduct.Twist

import TauCeti.RingTheory.RingHom.Etale

/-!
# Twists of étale algebras

The twist `A^(φ)` of a `k`-algebra `A` along a ring endomorphism `φ` of `k`
(`TauCeti.AlgebraTwist`) is a base change of `A`. So it is formally étale, or étale, over `k` when
`A` is.
-/

public section

open TensorProduct

namespace TauCeti.AlgebraTwist

variable {k : Type*} [CommRing k] (φ : k →+* k) (A : Type*) [CommRing A] [Algebra k A]

/-- The structure map of the twist is that of the base change `Coeff φ ⊗[k] A`, up to the
isomorphisms `Coeff.ringEquiv` and `tensorEquiv`. -/
private theorem algebraMap_eq_comp :
    algebraMap k (AlgebraTwist φ A) =
      ((tensorEquiv φ A : Coeff φ ⊗[k] A →+* AlgebraTwist φ A).comp
        (algebraMap (Coeff φ) (Coeff φ ⊗[k] A))).comp (Coeff.ringEquiv φ : k →+* Coeff φ) :=
  RingHom.ext fun μ ↦ by simp [Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def]

/-- An isomorphism of rings is étale. -/
private theorem etale_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (e : R →+* S).Etale :=
  .of_bijective e.bijective

/-- The twist of a formally étale algebra is formally étale. -/
instance [Algebra.FormallyEtale k A] : Algebra.FormallyEtale k (AlgebraTwist φ A) := by
  have h : (algebraMap (Coeff φ) (Coeff φ ⊗[k] A)).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr inferInstance
  rw [← RingHom.formallyEtale_algebraMap, algebraMap_eq_comp]
  exact .comp (etale_ringEquiv (Coeff.ringEquiv φ)).formallyEtale
    (h.comp (etale_ringEquiv (tensorEquiv φ A)).formallyEtale)

/-- The twist of an étale algebra is étale. -/
instance [Algebra.Etale k A] : Algebra.Etale k (AlgebraTwist φ A) := by
  have h : (algebraMap (Coeff φ) (Coeff φ ⊗[k] A)).Etale :=
    RingHom.etale_algebraMap.mpr inferInstance
  rw [← RingHom.etale_algebraMap, algebraMap_eq_comp]
  exact ((etale_ringEquiv (tensorEquiv φ A)).comp h).comp (etale_ringEquiv (Coeff.ringEquiv φ))

end TauCeti.AlgebraTwist

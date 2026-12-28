/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.RingTheory.Invariant.BaseChange

/-!
# Galois groups under faithfully flat base change

Faithfully flat base change preserves finitely generated Galois groups of rings. The action
on the second tensor factor remains faithful, and `TauCeti.Algebra.IsInvariant.baseChange`
identifies its fixed elements with the scalars. This allows one to extend the base of
a ramified Galois extension of rings without assuming that the action defines an étale torsor.
-/

public section

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

variable (G R B S : Type*) [Group G] [Monoid.FG G] [CommRing R] [Ring B] [Algebra R B]
  [CommRing S] [Algebra R S] [MulSemiringAction G B]

attribute [local instance] IsGaloisGroup.commutes in
/-- For the action through the second factor, faithfully flat extension of scalars preserves
a finitely generated Galois group in the sense of `IsGaloisGroup`. -/
theorem TauCeti.IsGaloisGroup.baseChange [Module.FaithfullyFlat R S] [h : IsGaloisGroup G R B] :
    IsGaloisGroup G S (S ⊗[R] B) := by
  have := h.isInvariant
  have := h.faithful
  let ι : B →[G] (S ⊗[R] B) :=
    { toFun := TensorProduct.mk R S B 1
      map_smul' := fun _ _ ↦ by simp }
  refine ⟨FaithfulSMul.of_injective ι ?_, inferInstance,
    TauCeti.Algebra.IsInvariant.baseChange G R B S⟩
  exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S) B

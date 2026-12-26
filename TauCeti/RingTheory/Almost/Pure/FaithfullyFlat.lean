/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.Flat
public import TauCeti.RingTheory.Almost.Pure.Basic

/-!
# Almost faithfully flat algebras are almost pure

Let `(V, m)` be a basic setup and `A` a `V`-algebra, not necessarily commutative, whose
almostification is a faithfully flat almost module. Then the structure map `V → A` is almost pure.
This is the almost form of the purity of faithfully flat ring maps. For an algebra over a
`V`-algebra `R`, the result applies to the setup `S.baseChange R`.

## Main results

* `TauCeti.Almost.Module.FaithfullyFlat.isAlmostPure_linearMap`: the structure map of an almost
  faithfully flat algebra is almost pure.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.4.
* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.4.
-/

public section

open TensorProduct

universe u

namespace TauCeti.Almost.Module

variable {V : Type u} [CommRing V] {S : BasicSetup V} {A : Type u} [Ring A] [Algebra V A]

/-- **An almost faithfully flat algebra is almost pure.** If the almostification of the `V`-algebra
`A` is faithfully flat, then the structure map `V → A` is almost pure. -/
theorem FaithfullyFlat.isAlmostPure_linearMap
    [FaithfullyFlat ((toAlmost S).obj (ModuleCat.of V A))] :
    S.IsAlmostPure (Algebra.linearMap V A) := by
  rw [BasicSetup.isAlmostPure_iff]
  intro P _ _
  obtain ⟨hflat, hzero⟩ := (faithfullyFlat_toAlmost_obj_iff (S := S) (ModuleCat.of V A)).mp ‹_›
  let K := LinearMap.ker ((Algebra.linearMap V A).lTensor P)
  have hK := (flat_toAlmost_obj_iff _).mp hflat (ModuleCat.ofHom K.subtype) K.injective_subtype
  -- The map `A ⊗ K → A ⊗ (P ⊗ V)` is zero, because `p ⊗ 1 = 0` in `P ⊗ A` for `p ∈ K`.
  have hmap : K.subtype.lTensor A = 0 := by
    refine TensorProduct.ext' fun a k ↦ (LinearEquiv.lTensor A (TensorProduct.rid V P)).injective ?_
    have hrid : (Algebra.linearMap V A).lTensor P =
        (TensorProduct.mk V P A).flip 1 ∘ₗ (TensorProduct.rid V P).toLinearMap := by
      ext; simp
    have hk : TensorProduct.rid V P k ⊗ₜ[V] (1 : A) = 0 := by
      simpa [hrid] using LinearMap.mem_ker.mp k.property
    simpa using congrArg
      ((LinearMap.mulLeft V a).rTensor P ∘ₗ (TensorProduct.comm V P A).toLinearMap) hk
  rw [ModuleCat.hom_ofHom, hmap, LinearMap.ker_zero, Submodule.topEquiv.isAlmostZero_iff S] at hK
  -- The tensor product of `ModuleCat V` is by definition the module `A ⊗[V] K`.
  have hzeroK : S.IsAlmostZero (A ⊗[V] K) → S.IsAlmostZero K := hzero (ModuleCat.of V K)
  exact hzeroK hK

end TauCeti.Almost.Module

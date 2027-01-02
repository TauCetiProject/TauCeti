/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Separation.Hausdorff
public import TauCeti.Algebra.OreExtension.Derivation

/-!
# Continuous derivations

For a topological `A`-algebra `B` and a topological `B`-module `M` with continuous addition and
continuous scalar multiplication by constants of `B`, the continuous `A`-derivations `B → M`
form a `B`-submodule `TauCeti.continuousDerivationSubmodule A B M` of `Derivation A B M`.
Continuous derivations can be composed with a continuous algebra map `B → C`.
The differential operators `∑ aᵢ Dⁱ` of a continuous derivation `D` of `A` act continuously on `A`.

## Main definitions

* `TauCeti.continuousDerivationSubmodule`: the `B`-submodule of continuous `A`-derivations
  `B → M`.
* `TauCeti.continuousDerivationSubmodule.compAlgebraMap`: the composition of continuous derivations
  of a `B`-algebra `C` with a continuous map `B → C`.

## Main results

* `Derivation.ext_of_dense_adjoin`: continuous derivations into a Hausdorff module which agree on
  topological generators are equal.
* `Derivation.OperatorRing.continuousConstSMul`: the differential operators of a continuous
  derivation are continuous.
-/

public section

/-- Continuous derivations with values in a Hausdorff module which agree on a set of topological
generators are equal. -/
theorem Derivation.ext_of_dense_adjoin {R A M : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [TopologicalSpace A] [AddCommMonoid M] [Module R M] [Module A M]
    [TopologicalSpace M] [T2Space M] {s : Set A} (hs : Dense (Algebra.adjoin R s : Set A))
    {D₁ D₂ : Derivation R A M} (h₁ : Continuous D₁) (h₂ : Continuous D₂) (h : Set.EqOn D₁ D₂ s) :
    D₁ = D₂ :=
  DFunLike.coe_injective (h₁.ext_on hs h₂ (Derivation.eqOn_adjoin h))

/-- **The differential operators `∑ aᵢ Dⁱ` of a continuous derivation `D` act continuously.** The
multiplication of `A` need only be continuous in each variable. -/
theorem Derivation.OperatorRing.continuousConstSMul {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] [TopologicalSpace A] [ContinuousAdd A]
    [SeparatelyContinuousMul A] {D : Derivation R A A} (hD : Continuous D) :
    ContinuousConstSMul D.OperatorRing A where
  continuous_const_smul P := by
    simp only [smul_eq_sum]
    exact continuous_finsetSum _ fun i _ ↦ (hD.iterate i).const_mul _

namespace TauCeti

variable (A B M : Type*) [CommSemiring A] [CommSemiring B] [Algebra A B]
  [TopologicalSpace B] [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
  [Module A M] [Module B M] [IsScalarTower A B M] [ContinuousConstSMul B M]

/-- The `B`-submodule of continuous `A`-derivations `B → M`. -/
def continuousDerivationSubmodule : Submodule B (Derivation A B M) where
  carrier := {δ | Continuous δ}
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := continuous_zero
  smul_mem' _ _ h := h.const_smul _

variable {A B M}

/-- An `A`-derivation belongs to `TauCeti.continuousDerivationSubmodule A B M` iff it is
continuous. -/
@[simp] theorem mem_continuousDerivationSubmodule {δ : Derivation A B M} :
    δ ∈ continuousDerivationSubmodule A B M ↔ Continuous δ :=
  Iff.rfl

namespace continuousDerivationSubmodule

variable {C : Type*} [CommSemiring C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [TopologicalSpace C] [Module C M] [IsScalarTower A C M] [IsScalarTower B C M]
  [ContinuousConstSMul C M]

variable (A M) in
/-- The composition of continuous `A`-derivations `C → M` with a continuous algebra map `B → C`, the
restriction of Mathlib's `Derivation.compAlgebraMapL`. -/
def compAlgebraMap (h : Continuous (algebraMap B C)) :
    continuousDerivationSubmodule A C M →ₗ[B] continuousDerivationSubmodule A B M :=
  ((Derivation.compAlgebraMapL A B C M ∘ₗ Submodule.subtype _).restrictScalars B).codRestrict _
    fun D ↦ mem_continuousDerivationSubmodule.2 <|
      ((mem_continuousDerivationSubmodule.1 D.property).comp h).congr fun b ↦ by simp

/-- The composition of `D` with the algebra map sends `b` to the value of `D` at the image of
`b`. -/
@[simp]
theorem compAlgebraMap_apply (h : Continuous (algebraMap B C))
    (D : continuousDerivationSubmodule A C M) (b : B) :
    (compAlgebraMap A M h D).val b = D.val (algebraMap B C b) := by
  rw [compAlgebraMap, LinearMap.codRestrict_apply]
  simp

/-- The composition of continuous derivations with a surjective algebra map is injective. -/
theorem compAlgebraMap_injective (h : Continuous (algebraMap B C))
    (hsurj : Function.Surjective (algebraMap B C)) :
    Function.Injective (compAlgebraMap A M h) := by
  intro D E hDE
  refine Subtype.ext (Derivation.ext (hsurj.forall.2 fun b ↦ ?_))
  rw [← compAlgebraMap_apply h, hDE, compAlgebraMap_apply]

end continuousDerivationSubmodule

end TauCeti

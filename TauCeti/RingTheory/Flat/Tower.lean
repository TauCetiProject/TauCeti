/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Detecting flatness and exactness in a tower

Let `S` be an `R`-algebra (where `R` is a commutative semiring and `S` a commutative ring) and `M`
a faithfully flat `S`-module. Then `S` is flat over `R` if and only if `M` is flat over `R`. In
particular, flatness of a composite `R → S → T` descends to `R → S` when `S → T` is faithfully
flat.

In the same situation, a sequence of `R`-modules becomes exact after tensoring with `M` over `R`
if and only if it becomes exact after tensoring with `S`. For instance, exactness after completing
a Dedekind domain at a prime is exactness after localizing there.

This is useful when the larger ring is a completion whose flatness over the original
base can be proved using an explicit presentation. The descent requires neither
Noetherianity nor finiteness.

## Main results

* `Module.Flat.of_faithfullyFlat_of_flat`: if a faithfully flat `S`-module `M` is flat over `R`,
  then `S` is flat over `R`.
* `Module.Flat.iff_of_faithfullyFlat`: `S` is flat over `R` if and only if `M` is flat over `R`.
* `Module.FaithfullyFlat.lTensor_exact_iff_lTensor_exact`: a sequence of `R`-modules is exact
  after tensoring with `M` over `R` if and only if it is exact after tensoring with `S`.

## References

* Stacks Project, Lemma 10.39.10, Tag 039V.
-/

public section

open TensorProduct

namespace Module.Flat

variable (R S M : Type*) [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- If a faithfully flat `S`-module is flat over `R`, then `S` is flat over `R`.
For an algebra `M`, this descends flatness from the composite `R → S → M`. -/
theorem of_faithfullyFlat_of_flat [FaithfullyFlat S M] [Flat R M] : Flat R S := by
  rw [iff_lTensor_injectiveₛ]
  intro P _ _ N
  rw [← LinearMap.baseChange_eq_lTensor, ← FaithfullyFlat.lTensor_injective_iff_injective S M,
    LinearMap.injective_lTensor_baseChange_iff]
  exact lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective

/-- Flatness over `R` can be tested on any faithfully flat `S`-module. -/
theorem iff_of_faithfullyFlat [FaithfullyFlat S M] : Flat R S ↔ Flat R M :=
  ⟨fun _ ↦ .trans R S M, fun _ ↦ .of_faithfullyFlat_of_flat R S M⟩

end Module.Flat

namespace Module.FaithfullyFlat

variable {R S M : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Let `M` be a faithfully flat `S`-module over an `R`-algebra `S`. A sequence of `R`-modules is
exact after tensoring with `M` over `R` if and only if it is exact after tensoring with `S`. -/
theorem lTensor_exact_iff_lTensor_exact [FaithfullyFlat S M]
    {N₁ N₂ N₃ : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    [AddCommMonoid N₃] [Module R N₃] (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (f.lTensor M) (g.lTensor M) ↔ Function.Exact (f.lTensor S) (g.lTensor S) := by
  rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := S) f,
    ← AlgebraTensorModule.coe_lTensor (A := S) (M := S) g, ← lTensor_exact_iff_exact S M]
  simp_rw [← AlgebraTensorModule.coe_lTensor (A := S) (M := M)]
  exact Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := AlgebraTensorModule.cancelBaseChange R S S M N₁)
    (e₂ := AlgebraTensorModule.cancelBaseChange R S S M N₂)
    (e₃ := AlgebraTensorModule.cancelBaseChange R S S M N₃)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) f)
    (AlgebraTensorModule.lTensor_comp_cancelBaseChange R S S (M := M) g)

end Module.FaithfullyFlat

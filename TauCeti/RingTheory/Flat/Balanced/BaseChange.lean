/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Flat.Balanced.Basic
import TauCeti.LinearAlgebra.TensorProduct.Balanced.CancelBaseChange
import TauCeti.LinearAlgebra.TensorProduct.Balanced.ChangeBase

/-!
# Extension of scalars of a flat module to a noncommutative algebra

Let `A` be an algebra, not necessarily commutative, over a commutative ring `k`, and let `X` be a
flat `k`-module. Then `A ⊗[k] X` is a flat left `A`-module
(`TauCeti.Module.BalancedFlat.tensorProduct`): for a right `A`-module `M` there is an isomorphism
`M ⊗_A (A ⊗[k] X) ≅ M ⊗[k] X`, natural in `M`
(`TauCeti.BalancedTensorProduct.cancelBaseChange`), so `- ⊗_A (A ⊗[k] X)` preserves injections.

For commutative `A` this is Mathlib's `Module.Flat.baseChange`.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §4A.
-/

public section

namespace TauCeti.Module.BalancedFlat

open BalancedTensorProduct
open scoped TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (X : Type*) [AddCommGroup X] [Module k X]

/-- The isomorphism `M ⊗_A (A ⊗[k] X) ≃ M ⊗[k] X`, sending `m ⊗ (a ⊗ x)` to `m a ⊗ x`, on the
balanced tensor product formed over `ℤ`. -/
private noncomputable def cancelEquiv (M : Type*) [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k Aᵐᵒᵖ M] : BalancedTensorProduct ℤ A M (A ⊗[k] X) ≃+ M ⊗[k] X :=
  ((changeBaseLinearEquiv ℤ k (A := A) (M := M) (N := A ⊗[k] X)).toAddEquiv.trans
    (RestrictScalars.addEquiv ℤ k _)).trans (cancelBaseChange k A M X).toAddEquiv

/-- `cancelEquiv` is natural in the right module. -/
private theorem cancelEquiv_rTensor {M N : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k Aᵐᵒᵖ M] [AddCommGroup N] [Module k N] [Module Aᵐᵒᵖ N] [IsScalarTower k Aᵐᵒᵖ N]
    (f : M →ₗ[Aᵐᵒᵖ] N) (z : BalancedTensorProduct ℤ A M (A ⊗[k] X)) :
    cancelEquiv X N (rTensor ℤ (A ⊗[k] X) f z) =
      (f.restrictScalars k).rTensor X (cancelEquiv X M z) := by
  induction z using induction_on with
  | ht m y =>
    induction y using TensorProduct.inductionOn with
    | tmul a x => simp [cancelEquiv]
    | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | ha z z' hz hz' => simp only [map_add, hz, hz']

/-- **Extension of scalars preserves flatness.** For a flat module `X` over a commutative ring `k`
and a `k`-algebra `A`, not necessarily commutative, the left `A`-module `A ⊗[k] X` is flat. -/
instance tensorProduct [Module.Flat k X] : BalancedFlat A (A ⊗[k] X) where
  injective_rTensor_subtype I _ := by
    have h := Module.Flat.rTensor_preserves_injective_linearMap (M := X)
      (I.subtype.restrictScalars k) I.injective_subtype
    refine fun z z' hz ↦ (cancelEquiv X I).injective (h ?_)
    rw [← cancelEquiv_rTensor, ← cancelEquiv_rTensor, hz]

end TauCeti.Module.BalancedFlat

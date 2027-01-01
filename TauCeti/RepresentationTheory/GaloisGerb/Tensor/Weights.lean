/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Dual
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Product
public import Mathlib.Data.Multiset.Bind
import TauCeti.Algebra.BigOperators.Multiset.Count
import TauCeti.Algebra.Module.GradedModule.FormalCharacter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tensor product weights of gerb representations

The multiset of weights records the grading even when the band points do not
separate characters. Tensor products add weights with multiplicity.
We use the product of formal characters
to sum over the finite support of the first factor, even for infinite weight groups.

In particular, the zero weight of a representation tensored with its dual counts
pairs of equal weights. Its multiplicity is the sum of the squares of the weight
multiplicities, hence at least the dimension of the representation.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2, for the gerb setting.
* `TauCeti.InternalGrading.formalCharacter_tensorProduct` for graded tensor products.
-/

public section

open Module TauCeti

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}
    (V : GerbRep S ρ) (W : GerbRep S ρ)

/-- The multiplicity of a tensor weight is the convolution of the multiplicities
over the weights of the first representation. -/
theorem count_weights_tensorProduct (z : X) :
    (V.tensorProduct W).weights.count z =
      ∑ x ∈ V.weights.toFinset, V.weights.count x * W.weights.count (-x + z) := by
  have hs : V.grading.formalCharacter.coeff.support = V.weights.toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, InternalGrading.formalCharacter_coeff]
  have hch : (V.tensorProduct W).grading.formalCharacter =
      V.grading.formalCharacter * W.grading.formalCharacter := by
    rw [tensorProduct_grading]
    -- Unfolding tensorProduct and EquivariantModuleCat.of identifies the carrier and its
    -- instances with those of SemilinearTensor, which rw cannot match directly.
    exact (InternalGrading.formalCharacter_map _ _).trans
      (V.grading.formalCharacter_tensorProduct W.grading)
  have h := congrArg (fun c : AddMonoidAlgebra ℤ X ↦ c.coeff z) hch
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, hs] at h
  simp only [InternalGrading.formalCharacter_coeff] at h
  simp only [count_weights]
  exact_mod_cast h

/-- Each ordered pair of weights contributes its sum to the tensor product. -/
theorem weights_tensorProduct :
    (V.tensorProduct W).weights = (V.weights ×ˢ W.weights).map fun p ↦ p.1 + p.2 := by
  apply Multiset.ext.mpr
  intro z
  rw [count_weights_tensorProduct, Multiset.count_map_product_add, Finset.sum_multiset_map_count]
  simp only [smul_eq_mul]

/-- The zero weight in a tensor product with the dual counts pairs of equal weights. -/
theorem count_zero_weights_tensorProduct_dual :
    (V.tensorProduct V.dual).weights.count 0 =
      ∑ x ∈ V.weights.toFinset, V.weights.count x ^ 2 := by
  rw [count_weights_tensorProduct, weights_dual]
  simp only [add_zero, Multiset.count_map_eq_count' _ _ neg_injective, sq]

/-- Weight zero occurs in the tensor product of a representation with its dual at least
as many times as the dimension of the representation. -/
theorem finrank_le_count_zero_weights_tensorProduct_dual :
    finrank K V.toEquivariant ≤ (V.tensorProduct V.dual).weights.count 0 := by
  rw [count_zero_weights_tensorProduct_dual, ← card_weights, ← Multiset.toFinset_sum_count_eq]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.le_self_pow (by decide) _

end GroupExtension.GerbRep

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import TauCeti.RingTheory.CyclicCohomology.Cochain

/-!
# Signed insertion into a normalized Hochschild chain

The signed insertion of a fixed element into the noninitial slots anticommutes with the
normalized Hochschild boundary for commutative multiplication. This identity supplies the
Leibniz descent of homological antisymmetrization to exterior powers of Kähler differentials.
-/

public section

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Insertion

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

private def signedTailInsertionMultilinear (n : ℕ) (x : A) :
    (Fin (n + 1) → A) →ₘₗ[R] normalizedHochschildChains R A (n + 1) :=
  ∑ p : Fin (n + 1), (-1 : ℤ) ^ p.val • ((tensor R A (n + 1)).curryMid p.succ) x

private theorem signedTailInsertionMultilinear_apply (n : ℕ) (x : A) (a : Fin (n + 1) → A) :
    signedTailInsertionMultilinear R A n x a =
      ∑ p : Fin (n + 1), (-1 : ℤ) ^ p.val • tensor R A (n + 1) (p.succ.insertNth x a) := by
  simp only [signedTailInsertionMultilinear, sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact congrFun (map_zsmul (FunLike.coeAddMonoidHom _ :
    ((Fin (n + 1) → A) →ₘₗ[R] normalizedHochschildChains R A (n + 1)) →+
      ((Fin (n + 1) → A) → normalizedHochschildChains R A (n + 1)))
        ((-1 : ℤ) ^ p.val) (((tensor R A (n + 1)).curryMid p.succ) x)) a

private theorem signedTailInsertionMultilinear_normalized (n : ℕ) (x : A) :
    signedTailInsertionMultilinear R A n x ∈
      normalizedHochschildCochains R A (normalizedHochschildChains R A (n + 1)) n := by
  rw [mem_normalizedHochschildCochains_iff]
  intro a i hi hai
  rw [signedTailInsertionMultilinear_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [tensor_eq_zero R A _ (p.succ.succAbove i) (Fin.succAbove_ne_zero _ hi)
    (by rw [Fin.insertNth_apply_succAbove, hai]), zsmul_zero]

/-- Signed sum of insertions into the noninitial slots of the normalized chain. -/
def signedTailInsertion (n : ℕ) (x : A) :
    normalizedHochschildChains R A n →ₗ[R] normalizedHochschildChains R A (n + 1) :=
  lift ⟨signedTailInsertionMultilinear R A n x, signedTailInsertionMultilinear_normalized R A n x⟩

/-- Signed tail insertion evaluates on a tensor by summing over all noninitial positions. -/
@[simp]
theorem signedTailInsertion_tensor (n : ℕ) (x : A) (a : Fin (n + 1) → A) :
    signedTailInsertion R A n x (tensor R A n a) =
      ∑ p : Fin (n + 1), (-1 : ℤ) ^ p.val • tensor R A (n + 1) (p.succ.insertNth x a) := by
  rw [signedTailInsertion, lift_tensor]
  exact signedTailInsertionMultilinear_apply R A n x a

end Insertion

section Boundary

variable (R A : Type*) [CommRing R] [NonAssocCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Inserting a fixed tail entry with alternating signs anticommutes with the Hochschild
boundary. -/
theorem b_comp_signedTailInsertion (n : ℕ) (x : A) :
    b R A (n + 1) ∘ₗ signedTailInsertion R A (n + 1) x =
      -(signedTailInsertion R A n x ∘ₗ b R A n) := by
  apply hom_ext
  intro a
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, signedTailInsertion_tensor, b_tensor,
    map_sum, map_zsmul] using
      sum_sum_neg_one_pow_zsmul_hochschildFace_insertNth (tensor R A (n + 1)) x a

end Boundary

end TauCeti.normalizedHochschildChains

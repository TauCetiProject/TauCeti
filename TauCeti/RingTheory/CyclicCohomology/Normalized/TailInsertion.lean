/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Sum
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
  exact congrFun (map_zsmul (FunLike.coeAddMonoidHom _ _ _ :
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

section FaceSums

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

variable [CommMagma A] in
private theorem signedFaceSum_neighbour_cancel (n : ℕ) (x : A) (a : Fin (n + 2) → A) :
    (∑ p : Fin (n + 2), ((tensor R A (n + 1))
      (hochschildFace p.castSucc (p.succ.insertNth x a)) -
        (tensor R A (n + 1)) (hochschildFace p.succ (p.succ.insertNth x a)))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  symm
  refine Fintype.sum_equiv (finRotate (n + 2)) _ _ ?_
  intro p
  cases p using Fin.lastCases with
  | last =>
    rw [finRotate_last, Fin.castSucc_zero]
    have h : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.succ_last _
    nth_rewrite 1 [h]
    rw [hochschildFace_insertNth_wrap]
  | cast p =>
    rw [Fin.finRotate_castSucc, ← Fin.succ_castSucc, hochschildFace_insertNth_neighbour]

variable [Mul A] in
private theorem signedFaceSum_disjoint (n : ℕ) (x : A) (a : Fin (n + 2) → A) :
    (∑ p : Fin (n + 2), ∑ j : Fin (n + 2), if p = j then 0 else
      (-1 : ℤ) ^ (p.val + (p.succ.succAbove j).val) •
        tensor R A (n + 1) (hochschildFace (p.succ.succAbove j) (p.succ.insertNth x a))) =
      -∑ j : Fin (n + 2), ∑ q : Fin (n + 1), (-1 : ℤ) ^ j.val • (-1 : ℤ) ^ q.val •
        tensor R A (n + 1) (q.succ.insertNth x (hochschildFace j a)) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_succAbove _ j]
  simp only [ite_true, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ite_eq_right (Fin.succAbove_ne j q), hochschildFace_insertNth_disjoint]
  have hsign : (j.succAbove q).val + ((j.succAbove q).succ.succAbove j).val =
      j.val + q.val + 1 := by
    simp only [Fin.val_succAbove, Fin.val_succ]
    split_ifs <;> omega
  rw [hsign, pow_succ, pow_add, mul_neg, mul_one, neg_zsmul, mul_zsmul]

end FaceSums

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
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, signedTailInsertion_tensor, b_tensor,
    map_sum, map_zsmul]
  simp_rw [← Finset.sum_zsmul, ← mul_zsmul, ← pow_add, Fin.sum_zsmul_neg_one_pow_add_split_adjacent]
  rw [Finset.sum_add_distrib, signedFaceSum_neighbour_cancel, zero_add, signedFaceSum_disjoint]
  simp only [pow_add, mul_zsmul]

end Boundary

end TauCeti.normalizedHochschildChains

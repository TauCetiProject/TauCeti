/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Signed insertion into a normalized Hochschild chain

Insert a fixed algebra element in each noninitial position, with alternating signs.
The map preserves normalization because no existing noninitial slot becomes initial.
Adjacent faces cancel in pairs. The other faces commute with insertion after shifting
the appropriate index, with a change of sign.
-/

public section

noncomputable section

namespace TauCeti.normalizedHochschildChains

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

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


private def insertNat {X : Type*} (p : ℕ) (x : X) (f : ℕ → X) (k : ℕ) : X :=
  if k < p then f k else if k = p then x else f (k - 1)

private theorem insertNth_values {X : Type*} {n : ℕ} (p k : Fin (n + 1)) (x : X)
    (f : ℕ → X) :
    p.insertNth (α := fun _ ↦ X) x (fun i ↦ f i.val) k = insertNat p.val x f k.val := by
  rcases lt_trichotomy k p with h | rfl | h
  · have hk : k.val < p.val := h
    rw [Fin.insertNth_apply_below h, insertNat, ite_eq_left hk]
    simp
  · rw [Fin.insertNth_apply_same, insertNat, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  · have hk : p.val < k.val := h
    rw [Fin.insertNth_apply_above h, insertNat, ite_eq_right hk.not_gt, ite_eq_right hk.ne']
    simp

private def faceNat {X : Type*} [Mul X] (last j : ℕ) (f : ℕ → X) (k : ℕ) : X :=
  if j = last then (if k = 0 then f last * f 0 else f k)
  else if k < j then f k else if k = j then f k * f (k + 1) else f (k + 1)

private theorem hochschildFace_values {X : Type*} [Mul X] {n : ℕ}
    (j : Fin (n + 2)) (k : Fin (n + 1)) (f : ℕ → X) :
    hochschildFace j (fun i ↦ f i.val) k = faceNat (n + 1) j.val f k.val := by
  cases j using Fin.lastCases with
  | last =>
    rw [hochschildFace_last, faceNat, Fin.val_last, ite_eq_left rfl]
    cases k using Fin.cases with
    | zero => simp only [Fin.cons_zero, Fin.val_zero, ite_true]
    | succ i => simp only [Fin.cons_succ, Fin.val_succ, Fin.val_castSucc, Nat.add_one_ne_zero,
        ite_false]
  | cast j =>
    rw [hochschildFace_castSucc, faceNat, Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt j.isLt)]
    rcases lt_trichotomy k j with h | rfl | h
    · have hk : k.val < j.val := h
      rw [Fin.contractNth_apply_of_lt _ _ _ _ hk, ite_eq_left hk, Fin.val_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        Fin.val_castSucc, Fin.val_succ]
    · have hk : j.val < k.val := h
      rw [Fin.contractNth_apply_of_gt _ _ _ _ hk, ite_eq_right hk.not_gt, ite_eq_right hk.ne',
        Fin.val_succ]

private theorem faceNat_insert_before {X : Type*} [Mul X] (f : ℕ → X) (x : X)
    {N j q k : ℕ} (hq : q < j) :
    faceNat (N + 1) (j + 1) (insertNat (q + 1) x f) k =
      insertNat (q + 1) x (faceNat N j f) k := by
  simp only [faceNat, insertNat]
  split_ifs <;> first | omega | rfl | (congr 2; omega)

private theorem faceNat_insert_after {X : Type*} [Mul X] (f : ℕ → X) (x : X)
    {N j q k : ℕ} (hq : j ≤ q) (hqN : q < N) :
    faceNat (N + 1) j (insertNat (q + 2) x f) k =
      insertNat (q + 1) x (faceNat N j f) k := by
  simp only [faceNat, insertNat]
  split_ifs <;> first | omega | rfl | (congr 2; omega)

private theorem faceNat_insert_neighbour {X : Type*} [CommMagma X] (f : ℕ → X) (x : X)
    {N p k : ℕ} (hp : p < N) :
    faceNat (N + 1) (p + 1) (insertNat (p + 1) x f) k =
      faceNat (N + 1) (p + 1) (insertNat (p + 2) x f) k := by
  simp only [faceNat, insertNat]
  split_ifs <;> first | omega | rfl | simp [mul_comm]


private theorem faceNat_insert_wrap {X : Type*} [CommMagma X] (f : ℕ → X) (x : X)
    {N k : ℕ} (hkN : k ≤ N) :
    faceNat (N + 1) (N + 1) (insertNat (N + 1) x f) k =
      faceNat (N + 1) 0 (insertNat 1 x f) k := by
  by_cases hk : k = 0
  · subst k
    simp [faceNat, insertNat, mul_comm]
  · have h₁ : k < N + 1 := by omega
    have h₂ : ¬ k + 1 < 1 := by omega
    simp [faceNat, insertNat, hk, h₁, h₂]


private theorem succAbove_values {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h, Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h), ite_eq_right h, Fin.val_succ]

private theorem face_insertNth_disjoint {X : Type*} [Mul X] {n : ℕ}
    (j : Fin (n + 2)) (q : Fin (n + 1)) (x : X) (a : Fin (n + 2) → X) :
    let p := j.succAbove q
    hochschildFace (p.succ.succAbove j) (p.succ.insertNth x a) =
      q.succ.insertNth x (hochschildFace j a) := by
  dsimp only
  obtain ⟨f, rfl⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  simp only [Function.comp_def]
  have hface : hochschildFace j (fun i ↦ f i.val) =
      fun k ↦ faceNat (n + 1) j.val f k.val :=
    funext fun k ↦ hochschildFace_values j k f
  rw [hface]
  have hins : (j.succAbove q).succ.insertNth x (fun i ↦ f i.val) =
      fun k ↦ insertNat (j.succAbove q).succ.val x f k.val :=
    funext fun k ↦ insertNth_values _ k x f
  rw [hins]
  funext k
  rw [hochschildFace_values, insertNth_values]
  simp only [succAbove_values, Fin.val_succ]
  by_cases h : q.val < j.val
  · simp only [ite_eq_left h, ite_eq_right (show ¬ j.val < q.val + 1 by omega)]
    exact faceNat_insert_before f x h
  · simp only [ite_eq_right h, ite_eq_left (show j.val < q.val + 1 + 1 by omega)]
    exact faceNat_insert_after f x (Nat.le_of_not_gt h) q.isLt

private theorem face_insertNth_neighbour {X : Type*} [CommMagma X] {n : ℕ}
    (p : Fin (n + 1)) (x : X) (a : Fin (n + 2) → X) :
    hochschildFace p.castSucc.succ (p.castSucc.succ.insertNth x a) =
      hochschildFace p.castSucc.succ (p.succ.succ.insertNth x a) := by
  obtain ⟨f, rfl⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  simp only [Function.comp_def]
  have hins (i : Fin (n + 3)) : i.insertNth x (fun j ↦ f j.val) =
      fun k ↦ insertNat i.val x f k.val := funext fun k ↦ insertNth_values _ k x f
  simp only [hins]
  funext k
  simp only [hochschildFace_values, Fin.val_castSucc, Fin.val_succ]
  exact faceNat_insert_neighbour f x p.isLt

private theorem face_insertNth_wrap {X : Type*} [CommMagma X] {n : ℕ}
    (x : X) (a : Fin (n + 2) → X) :
    hochschildFace (Fin.last (n + 2)) ((Fin.last (n + 1)).succ.insertNth x a) =
      hochschildFace 0 ((0 : Fin (n + 2)).succ.insertNth x a) := by
  obtain ⟨f, rfl⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ x) a
  simp only [Function.comp_def]
  have hins (i : Fin (n + 3)) : i.insertNth x (fun j ↦ f j.val) =
      fun k ↦ insertNat i.val x f k.val := funext fun k ↦ insertNth_values _ k x f
  simp only [hins]
  funext k
  simp only [hochschildFace_values, Fin.val_last, Fin.val_succ, Fin.val_zero, zero_add]
  exact faceNat_insert_wrap f x (Nat.le_of_lt_succ k.isLt)


private theorem signedFaceSum_split {M : Type*} [AddCommGroup M] {n : ℕ}
    (p : Fin (n + 2)) (f : Fin (n + 3) → M) :
    (∑ i : Fin (n + 3), (-1 : ℤ) ^ (p.val + i.val) • f i) =
      f p.castSucc - f p.succ +
        ∑ j : Fin (n + 2), if p = j then 0 else
          (-1 : ℤ) ^ (p.val + (p.succ.succAbove j).val) • f (p.succ.succAbove j) := by
  let d (i : Fin (n + 3)) : M := (-1 : ℤ) ^ (p.val + i.val) • f i
  have h₀ : (-1 : ℤ) ^ (p.val + p.val) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  have h₁ : (-1 : ℤ) ^ (p.val + (p.val + 1)) = -1 := by
    rw [← Nat.add_assoc, pow_succ, h₀, one_mul]
  have hsum :
      (∑ j : Fin (n + 2), if p = j then 0 else d (p.succ.succAbove j)) =
        ∑ q : Fin (n + 1), d (p.succ.succAbove (p.succAbove q)) := by
    rw [Fin.sum_univ_succAbove _ p]
    refine Eq.trans ?_ (zero_add _)
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun q _ ↦ ite_eq_right (Fin.succAbove_ne p q).symm
  -- Isolate the two adjacent multiplication faces, then reinsert a zero in their complement.
  change (∑ i, d i) = f p.castSucc - f p.succ +
    ∑ j : Fin (n + 2), if p = j then 0 else d (p.succ.succAbove j)
  rw [hsum, Fin.sum_univ_succAbove d p.succ,
    Fin.sum_univ_succAbove (fun j ↦ d (p.succ.succAbove j)) p,
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := p))]
  dsimp only [d]
  simp only [Fin.val_succ, Fin.val_castSucc, h₀, h₁, one_zsmul, neg_one_zsmul]
  abel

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
    rw [face_insertNth_wrap]
  | cast p =>
    rw [Fin.finRotate_castSucc, ← Fin.succ_castSucc, face_insertNth_neighbour]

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
  rw [ite_eq_right (Fin.succAbove_ne j q), face_insertNth_disjoint]
  have hsign : (j.succAbove q).val + ((j.succAbove q).succ.succAbove j).val =
      j.val + q.val + 1 := by
    simp only [succAbove_values, Fin.val_succ]
    split_ifs <;> omega
  rw [hsign, pow_succ, pow_add, mul_neg, mul_one, neg_zsmul, mul_zsmul]

/-- Inserting a fixed tail entry with alternating signs anticommutes with the Hochschild
boundary. -/
theorem b_comp_signedTailInsertion (n : ℕ) (x : A) :
    b R A (n + 1) ∘ₗ signedTailInsertion R A (n + 1) x =
      -(signedTailInsertion R A n x ∘ₗ b R A n) := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, signedTailInsertion_tensor, b_tensor,
    map_sum, map_zsmul]
  simp_rw [← Finset.sum_zsmul, ← mul_zsmul, ← pow_add, signedFaceSum_split]
  rw [Finset.sum_add_distrib, signedFaceSum_neighbour_cancel, zero_add, signedFaceSum_disjoint]
  simp only [pow_add, mul_zsmul]

/-- For a commutative algebra, the boundary into degree zero vanishes. -/
theorem b_zero_eq_zero : b R A 0 = 0 := by
  apply hom_ext
  intro a
  rw [LinearMap.zero_apply, b_tensor, Fin.sum_univ_two]
  have h : hochschildFace 0 a = hochschildFace 1 a := by
    have hlast : (1 : Fin 2) = Fin.last 1 := rfl
    rw [hlast, hochschildFace_last, ← Fin.castSucc_zero, hochschildFace_castSucc,
      Fin.castSucc_zero]
    funext j
    rw [Fin.fin_one_eq_zero j]
    have hz : ((0 : Fin 1) : ℕ) = ((0 : Fin 2) : ℕ) := rfl
    rw [Fin.contractNth_apply_of_eq _ _ _ _ hz, Fin.cons_zero]
    exact mul_comm _ _
  simp only [h, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    add_neg_cancel]

end TauCeti.normalizedHochschildChains

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.AlternatingEvaluation

/-!
# Alternating evaluation of two blocks of arguments

Expanding the alternating sum by the subset of indices in the second
block gives the signed shuffle formula. Both blocks can have degree zero.
-/

public section

namespace TauCeti

open Finset TauCeti.ExteriorAlgebra

variable {ι G M : Type*} [LinearOrder ι] [AddCommGroup M]

private theorem sum_erase_powerset (J : Finset ι) (f : ι → Finset ι → M) :
    (∑ i ∈ J, ∑ T ∈ (J.erase i).powerset, f i T) =
      ∑ T ∈ J.powerset, ∑ i ∈ J \ T, f i T := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨i, T⟩
    simp only [mem_sigma, mem_powerset, mem_sdiff]
    exact fun h ↦ ⟨h.2.trans (erase_subset ..), h.1, fun hi ↦ notMem_erase _ _ (h.2 hi)⟩
  · rintro ⟨T, i⟩
    simp only [mem_sigma, mem_powerset, mem_sdiff]
    exact fun h ↦ ⟨h.2.1, fun j hj ↦ mem_erase.mpr
      ⟨fun e ↦ h.2.2 (e ▸ hj), h.1 hj⟩⟩

private theorem sign_split {J T : Finset ι} (h : T ⊆ J) {i : ι} (hi : i ∈ J \ T) :
    basisEraseSign i J * (∏ j ∈ (J.erase i) \ T, basisEraseSign j T) =
      (∏ j ∈ J \ T, basisEraseSign j T) * basisEraseSign i (J \ T) := by
  have he : J.erase i \ T = (J \ T).erase i := by ext; simp; tauto
  have e : basisEraseSign i J = basisEraseSign i (J \ T) * basisEraseSign i T := by
    simp only [basisEraseSign_eq_neg_one_pow_card_filter_lt, ← pow_add]
    conv_lhs => rw [← sdiff_union_of_subset h, filter_union,
      card_union_of_disjoint (sdiff_disjoint.mono (filter_subset _ _) (filter_subset _ _))]
  rw [he, e, ← mul_prod_erase _ _ hi]
  ac_rfl

private theorem alternatingEval_blocks (g : ι → G) (m n : ℕ)
    (f : (Fin m → G) → (Fin n → G) → M) (J : Finset ι) :
    alternatingEval g (n + m) (fun t ↦ f (fun i ↦ t ⟨i, by omega⟩)
      (fun i ↦ t ⟨m + i.val, by omega⟩)) J =
    ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
      alternatingEval g m (fun a ↦ alternatingEval g n (f a) T) (J \ T) := by
  induction m generalizing J with
  | zero =>
    rw [sum_eq_single J]
    · simp only [sdiff_self, bot_eq_empty, prod_empty, one_smul, alternatingEval_zero, ↓reduceIte]
      congr 1
      funext t
      congr 1
      · exact Subsingleton.elim ..
      · funext i
        simp
    · intro T hT he
      have h : J \ T ≠ ∅ := fun e ↦ he (Subset.antisymm (mem_powerset.mp hT)
        (sdiff_eq_empty_iff_subset.mp e))
      simp [h]
    · simp
  | succ m ih =>
    erw [alternatingEval_succ g (n := n + m)]
    have cons (x : G) (t : Fin (n + m) → G) :
        f (fun i ↦ (Fin.cons x t : Fin (n + m + 1) → G) ⟨i, by omega⟩)
          (fun i ↦ (Fin.cons x t : Fin (n + m + 1) → G) ⟨m + 1 + i.val, by omega⟩) =
        f (Fin.cons x (fun i : Fin m ↦ t ⟨i, by omega⟩))
          (fun i ↦ t ⟨m + i.val, by omega⟩) := by
      congr 1
      · funext i
        exact Fin.cases (by simp) (fun j ↦ by
          rw [Fin.cons_succ]
          change (Fin.cons x t : Fin (n + m + 1) → G) (⟨j, by omega⟩ : Fin (n + m)).succ = _
          rw [Fin.cons_succ]) i
      · funext i
        rw [show (⟨m + 1 + i.val, by omega⟩ : Fin (n + m + 1)) =
          (⟨m + i.val, by omega⟩ : Fin (n + m)).succ from Fin.ext (by simp; omega)]
        rw [Fin.cons_succ]
    have step (i : ι) := ih (fun a ↦ f (Fin.cons (g i) a)) (J.erase i)
    simp only [cons, step, smul_sum]
    rw [sum_erase_powerset]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [alternatingEval_succ, smul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [smul_smul, smul_smul, sign_split (mem_powerset.mp hT) hi,
      show J.erase i \ T = (J \ T).erase i by ext; simp; tauto]

theorem alternatingEval_split (g : ι → G) {m n : ℕ}
    (f : (Fin m → G) → (Fin n → G) → M) (J : Finset ι) :
    alternatingEval g (m + n) (fun t ↦ f (t ∘ Fin.castAdd n) (t ∘ Fin.natAdd m)) J =
    ∑ T ∈ J.powerset, (∏ j ∈ J \ T, basisEraseSign j T) •
      alternatingEval g m (fun a ↦ alternatingEval g n (f a) T) (J \ T) := by
  refine Eq.trans ?_ (alternatingEval_blocks g m n f J)
  change alternatingEval g (m + n) (fun t ↦ f (fun i ↦ t ⟨i, by omega⟩)
    (fun i ↦ t ⟨m + i.val, by omega⟩)) J = _
  exact congrArg (fun l : {l : ℕ // l = m + n} ↦ alternatingEval g l.val
    (fun t ↦ f (fun i ↦ t ⟨i, by omega⟩) (fun i ↦ t ⟨m + i.val, by omega⟩)) J)
    (Subsingleton.elim ⟨m + n, rfl⟩ ⟨n + m, Nat.add_comm ..⟩)

end TauCeti

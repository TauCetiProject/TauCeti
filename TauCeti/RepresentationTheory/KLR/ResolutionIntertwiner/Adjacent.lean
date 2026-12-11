/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Crossing compatibility of resolution intertwiners

The universal three-strand identity `ψ₁ g₂ g₁ = g₂ g₁ ψ₂` moves a crossing past two
consecutive resolution intertwiners. Its images under algebra homomorphisms give the local
crossing compatibility needed for the reverse map in the cyclotomic resolution. The result
holds over every commutative coefficient ring and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Lemma 4.12 and Proposition 4.13.
-/

public section
noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

private theorem pair_component (a b c : I) :
    resolutionIntertwiner P 1 * resolutionIntertwiner P 0 * e ![a, b, c] =
      (if a = b then
        (y 2 - y 0) *
            (if a = c then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) -
          (y 2 - y 0) ^ 2 *
            (if a = c then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) * psi 0
      else (if a = c then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) * psi 0) *
        e (P := P) ![a, b, c] := by
  have hs0 : strand (n := 3) 0 = 0 := by ext; simp
  have hs1 : strand (n := 3) 1 = 1 := by ext; simp
  have ht0 : strandSucc (n := 3) 0 = 1 := by ext; simp
  have ht1 : strandSucc (n := 3) 1 = 2 := by ext; simp
  have hp : psi (P := P) (n := 3) 0 * e ![a, b, c] = e ![b, a, c] * psi 0 := by
    rw [psi_mul_e]
    congr 2
    ext t
    fin_cases t <;> simp [Equiv.swap_apply_def]
  have hg : resolutionIntertwiner P 1 * (psi 0 * e ![a, b, c]) =
      (if a = c then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) *
        (psi 0 * e ![a, b, c]) := by
    rw [hp, ← mul_assoc, resolutionIntertwiner_mul_e]
    by_cases hac : a = c
    · simp only [hs1, ht1, hac, reflection_def, Nat.succ_eq_add_one, Nat.reduceAdd,
        Fin.val_one, Fin.reduceFinMk, Matrix.cons_val, ↓reduceIte]
      noncomm_ring
    · simp [hs1, ht1, hac, mul_assoc]
  have hy0 (z : QuiverHeckeAlgebra P 3) :
      resolutionIntertwiner P 1 * (y 0 * z) = y 0 * (resolutionIntertwiner P 1 * z) := by
    rw [← mul_assoc, resolutionIntertwiner_mul_y, mul_assoc]
    simp [hs1, ht1, Equiv.swap_apply_def]
  have hy1 (z : QuiverHeckeAlgebra P 3) :
      resolutionIntertwiner P 1 * (y 1 * z) = y 2 * (resolutionIntertwiner P 1 * z) := by
    rw [← mul_assoc, resolutionIntertwiner_mul_y, mul_assoc]
    simp [hs1, ht1]
  rw [mul_assoc, resolutionIntertwiner_mul_e]
  simp only [hs0, ht0]
  simp only [Matrix.cons_val]
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte, reflection_def]
    simp only [Fin.val_zero, Nat.reduceAdd, Fin.reduceFinMk, one_mul,
      mul_add, add_mul, mul_sub, sub_mul, pow_two, mul_assoc, hy0, hy1, hg]
    have he := resolutionIntertwiner_mul_e (P := P) (n := 3) 1 ![a, a, c]
    simp only [hs1, ht1, Matrix.cons_val] at he
    rw [he]
    split_ifs
    all_goals
      try simp only [reflection_def, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk]
      noncomm_ring
  · simp only [hab, ↓reduceIte, hg]
    simp only [mul_assoc]

-- These local rewrites move dots to the left and colour projectors to the right.
-- Keeping this repeated normalization together avoids duplicating the three-strand calculation.
local macro "normalize_resolution_dots" p:term : tactic => `(tactic| (
  have hs (r : Fin 2) : sameColorIdempotent (n := 3) $p r =
      diagonal (fun i => if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) := by
    simp [sameColorIdempotent_def, diagonal_def, ite_smul]
  have h00 (z : QuiverHeckeAlgebra $p 3) :
      psi 0 * (y 0 * z) = y 1 * (psi 0 * z) - sameColorIdempotent $p 0 * z := by
    apply eq_sub_of_add_eq
    simpa [add_mul, mul_assoc] using
      (congrArg (fun t => t * z) (y_succ_mul_psi (P := $p) (n := 3) 0)).symm
  have h01 (z : QuiverHeckeAlgebra $p 3) :
      psi 0 * (y 1 * z) = y 0 * (psi 0 * z) + sameColorIdempotent $p 0 * z := by
    apply eq_add_of_sub_eq
    simpa [sub_mul, mul_assoc] using
      (congrArg (fun t => t * z) (y_mul_psi_eq_sub (P := $p) (n := 3) 0)).symm
  have h02 (z : QuiverHeckeAlgebra $p 3) :
      psi 0 * (y 2 * z) = y 2 * (psi 0 * z) := by
    rw [← mul_assoc, (commute_psi_y (P := $p) 0 2 (by decide) (by decide)).eq, mul_assoc]
  simp [sub_mul, mul_sub, add_mul, mul_add, pow_two, mul_assoc,
    h00, h01, h02, hs, diagonal_mul_y_assoc, diagonal_mul_psi_assoc, diagonal_mul_e,
    Function.comp_apply, Equiv.swap_apply_def]
  noncomm_ring [(commute_y (P := $p) (n := 3) 1 0).left_comm,
    (commute_y (P := $p) (n := 3) 2 0).left_comm,
    (commute_y (P := $p) (n := 3) 2 1).left_comm]))

private theorem braid_numerator (a b : I) :
    (y (P := P) (n := 3) 2 - y 0) *
        orderedProdEval ![y 0, y 2, y 1] (P.braidPolynomial a b) =
      orderedProdEval ![y 2, y 1] (P.Q a b) -
        orderedProdEval ![y 0, y 1] (P.Q a b) := by
  let x : Fin 3 → QuiverHeckeAlgebra P 3 := ![y 0, y 2, y 1]
  have hc : ∀ r s, Commute (x r) (x s) := by
    intro r s
    fin_cases r <;> fin_cases s <;> exact commute_y _ _
  let f := MvPolynomial.aevalOfCommute (R := k) x hc
  have he (p : MvPolynomial (Fin 3) k) :
      f p = orderedProdEval x p :=
    (orderedProdEval_eq_aevalOfCommute x hc p).symm
  have hr (σ : Fin 2 → Fin 3) (q : MvPolynomial (Fin 2) k) :
      f (MvPolynomial.rename σ q) = orderedProdEval (x ∘ σ) q := by
    rw [he, orderedProdEval_rename_of_pairwise_commute
      (fun r s _ => hc r s)]
  have hd := congrArg f (P.sub_mul_braidPolynomial a b)
  have hx0 : x ∘ ![0, 2] = ![y 0, y 1] := by ext r; fin_cases r <;> rfl
  have hx1 : x ∘ ![1, 2] = ![y 2, y 1] := by ext r; fin_cases r <;> rfl
  rw [map_mul, map_sub, map_sub, hr, hr, he (P.braidPolynomial a b), hx0, hx1] at hd
  simpa only [f, MvPolynomial.aevalOfCommute_X, x, Matrix.cons_val] using hd

private theorem adjacent_same (a : I) :
    psi (P := P) (n := 3) 0 *
        (((y 2 - y 0) * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) -
          (y 2 - y 0) ^ 2 * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0) * e ![a, a, a]) =
      ((y 2 - y 0) * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) -
        (y 2 - y 0) ^ 2 * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0) *
          (psi 1 * e ![a, a, a]) := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![a, a, a]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk,
    Matrix.cons_val, ↓reduceIte, Parameters.braidPolynomial_self,
    map_zero, zero_mul] at hb
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, a, a])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, a, a])) :=
    (sub_eq_zero.mp (by simpa only [sub_mul, mul_assoc] using hb)).symm
  have hq (r : Fin 2) : psi (P := P) (n := 3) r * (psi r * e ![a, a, a]) = 0 := by
    apply (mul_assoc _ _ _).symm.trans
    apply psi_mul_self_mul_e_of_eq
    fin_cases r <;> simp
  normalize_resolution_dots P
  noncomm_ring [hb', hq]

private theorem adjacent_left_equal (a c : I) (hac : a ≠ c) :
    psi (P := P) (n := 3) 0 *
        (((y 2 - y 0) * psi 1 - (y 2 - y 0) ^ 2 * psi 1 * psi 0) * e ![a, a, c]) =
      (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0 * (psi 1 * e ![a, a, c]) := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![a, a, c]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk,
    Matrix.cons_val, hac, ↓reduceIte] at hb
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, a, c])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, a, c])) :=
    (sub_eq_zero.mp (by simpa only [sub_mul, mul_assoc] using hb)).symm
  normalize_resolution_dots P
  simp only [hac, ↓reduceIte, zero_smul, add_zero]
  noncomm_ring [hb']

private theorem adjacent_outside_equal (a b : I) (hab : a ≠ b) :
    psi (P := P) (n := 3) 0 *
        ((y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0 * e ![a, b, a]) =
      ((y 2 - y 0) * psi 1 - (y 2 - y 0) ^ 2 * psi 1 * psi 0) *
        (psi 1 * e ![a, b, a]) := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![a, b, a]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk,
    Matrix.cons_val, ↓reduceIte] at hb
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, b, a])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, b, a])) -
        orderedProdEval ![y 0, y 2, y 1] (P.braidPolynomial a b) * e ![a, b, a] := by
    apply eq_sub_of_add_eq
    exact (sub_eq_iff_eq_add'.mp (by simpa only [sub_mul, mul_assoc] using hb)).symm
  have hq0 : psi (P := P) (n := 3) 0 * (psi 0 * e ![a, b, a]) =
      orderedProdEval ![y 0, y 1] (P.Q a b) * e ![a, b, a] := by
    simpa [mul_assoc] using psi_mul_self_mul_e (P := P) (n := 3) 0 ![a, b, a]
  have hq1 : psi (P := P) (n := 3) 1 * (psi 1 * e ![a, b, a]) =
      orderedProdEval ![y 2, y 1] (P.Q a b) * e ![a, b, a] := by
    rw [← mul_assoc, psi_mul_self_mul_e]
    simp only [Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val]
    rw [← P.rename_swap_Q a b]
    have hc : Pairwise fun r s : Fin 2 =>
        Commute (![y (P := P) (n := 3) 1, y 2] r) (![y 1, y 2] s) := by
      intro r s _
      fin_cases r <;> fin_cases s <;> exact commute_y _ _
    rw [orderedProdEval_rename_of_pairwise_commute hc]
    have hv : ![y (P := P) (n := 3) 1, y 2] ∘ Equiv.swap (0 : Fin 2) 1 =
        ![y 2, y 1] := by
      ext r
      fin_cases r <;> simp
    rw [hv]
  have hd := congrArg (fun z => z * e ![a, b, a]) (braid_numerator (P := P) a b)
  normalize_resolution_dots P
  simp only [Ne.symm hab, ↓reduceIte, zero_smul]
  noncomm_ring [hb', hq0, hq1]
  have hdd := congrArg (fun z => (y 2 - y 0) * z) hd
  linear_combination (norm := noncomm_ring [(commute_y (P := P) (n := 3) 2 0).left_comm]) hdd

/-- A crossing moves past the two consecutive resolution intertwiners on three strands. -/
theorem psi_mul_resolutionIntertwiner_pair_three :
    psi (P := P) (n := 3) 0 * resolutionIntertwiner P 1 * resolutionIntertwiner P 0 =
      resolutionIntertwiner P 1 * resolutionIntertwiner P 0 * psi 1 := by
  apply eq_of_forall_mul_e_eq
  intro i
  have hi : i = ![i 0, i 1, i 2] := by ext t; fin_cases t <;> rfl
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, i = ![a, b, c] := ⟨_, _, _, hi⟩
  have hp : psi (P := P) (n := 3) 1 * e ![a, b, c] = e ![a, c, b] * psi 1 := by
    rw [psi_mul_e]
    congr 2
    ext t
    fin_cases t <;> simp [Equiv.swap_apply_def]
  rw [mul_assoc _ (psi _), hp, ← mul_assoc, pair_component]
  rw [mul_assoc (psi 0), mul_assoc (psi 0), pair_component]
  rw [mul_assoc _ (e _), ← hp]
  by_cases hab : a = b
  · subst b
    by_cases hac : a = c
    · subst c
      simp only [↓reduceIte]
      exact adjacent_same a
    · simp only [hac, ↓reduceIte]
      exact adjacent_left_equal a c hac
  · by_cases hac : a = c
    · subst c
      simp only [hab, ↓reduceIte]
      exact adjacent_outside_equal a b hab
    · simp only [hab, hac, ↓reduceIte]
      have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![a, b, c]
      simp only [Matrix.cons_val, Fin.val_zero, Fin.val_one, Nat.reduceAdd,
        Fin.reduceFinMk, hac, ↓reduceIte] at hb
      exact (sub_eq_zero.mp (by simpa only [sub_mul, mul_assoc] using hb)).symm

end TauCeti.KLR.QuiverHeckeAlgebra

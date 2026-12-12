/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Locality
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.VecNotation

/-!
# Crossing compatibility of resolution intertwiners

The universal three-strand identity `ψ₁ g₂ g₁ = g₂ g₁ ψ₂` moves a crossing past two
consecutive resolution intertwiners. Its images under algebra homomorphisms give the local
crossing compatibility needed for the reverse map in the cyclotomic resolution. The identity
is also available at every consecutive triple of strands. All results hold over every
commutative coefficient ring and for all parameters.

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

/-- On a sequence, the resolution intertwiner acts as its colour-dependent factor. -/
private theorem resolutionIntertwiner_mul_e_eq_factor {n : ℕ} (r : Fin (n - 1)) (i : Fin n → I) :
    resolutionIntertwiner P r * e i =
      (if i (strand r) = i (strandSucc r) then
          (y (strandSucc r) - y (strand r)) - (y (strandSucc r) - y (strand r)) ^ 2 * psi r
        else psi r) * e i := by
  rw [resolutionIntertwiner_mul_e]
  split_ifs
  · rw [reflection_def]
    simp only [mk_eq_strand, mk_eq_strandSucc]
    noncomm_ring
  · rfl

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
  have hg (j : Fin 3 → I) : resolutionIntertwiner P 1 * e j =
      (if j 1 = j 2 then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) * e j := by
    rw [resolutionIntertwiner_mul_e_eq_factor, hs1, ht1]
  have hp : psi (P := P) (n := 3) 0 * e ![a, b, c] = e ![b, a, c] * psi 0 := by
    rw [psi_mul_e]
    congr 2
    exact Matrix.cons_cons_comp_swap_zero_one a b ![c]
  have hgp : resolutionIntertwiner P 1 * (psi 0 * e ![a, b, c]) =
      (if a = c then (y 2 - y 1) - (y 2 - y 1) ^ 2 * psi 1 else psi 1) *
        (psi 0 * e ![a, b, c]) := by
    rw [hp, ← mul_assoc, hg]
    simp only [Matrix.cons_val, mul_assoc]
    congr 1
  have hy0 (z : QuiverHeckeAlgebra P 3) :
      resolutionIntertwiner P 1 * (y 0 * z) = y 0 * (resolutionIntertwiner P 1 * z) := by
    rw [← mul_assoc, resolutionIntertwiner_mul_y, mul_assoc]
    simp [hs1, ht1, Equiv.swap_apply_def]
  have hy1 (z : QuiverHeckeAlgebra P 3) :
      resolutionIntertwiner P 1 * (y 1 * z) = y 2 * (resolutionIntertwiner P 1 * z) := by
    rw [← mul_assoc, resolutionIntertwiner_mul_y, mul_assoc]
    simp [hs1, ht1]
  rw [mul_assoc, resolutionIntertwiner_mul_e_eq_factor, hs0, ht0]
  simp only [Matrix.cons_val]
  by_cases hab : a = b
  · subst b
    simp only [↓reduceIte, mul_sub, sub_mul, pow_two, mul_assoc, hy0, hy1, hgp, hg,
      Matrix.cons_val]
  · simp only [hab, ↓reduceIte, mul_assoc, hgp]

private theorem sameColorIdempotent_three_eq_diagonal (r : Fin 2) :
    sameColorIdempotent (n := 3) P r =
    diagonal (fun i => if i ⟨r, by omega⟩ = i ⟨r + 1, by omega⟩ then 1 else 0) := by
  simp [sameColorIdempotent_def, diagonal_def, ite_smul]

private theorem psi_zero_mul_y_zero_assoc (z : QuiverHeckeAlgebra P 3) :
    psi 0 * (y 0 * z) = y 1 * (psi 0 * z) - sameColorIdempotent P 0 * z := by
  apply eq_sub_of_add_eq
  simpa [add_mul, mul_assoc] using
    (congrArg (fun t => t * z) (y_succ_mul_psi (P := P) (n := 3) 0)).symm

private theorem psi_zero_mul_y_one_assoc (z : QuiverHeckeAlgebra P 3) :
    psi 0 * (y 1 * z) = y 0 * (psi 0 * z) + sameColorIdempotent P 0 * z := by
  apply eq_add_of_sub_eq
  simpa [sub_mul, mul_assoc] using
    (congrArg (fun t => t * z) (y_mul_psi_eq_sub (P := P) (n := 3) 0)).symm

private theorem psi_zero_mul_y_two_assoc (z : QuiverHeckeAlgebra P 3) :
    psi 0 * (y 2 * z) = y 2 * (psi 0 * z) := by
  rw [← mul_assoc, (commute_psi_y (P := P) 0 2 (by decide) (by decide)).eq, mul_assoc]

-- These rewrites move dots to the left and colour projectors to the right.
local macro "normalize_resolution_dots" p:term : tactic => `(tactic| (
  simp [sub_mul, mul_sub, add_mul, mul_add, pow_two, mul_assoc,
    psi_zero_mul_y_zero_assoc, psi_zero_mul_y_one_assoc, psi_zero_mul_y_two_assoc,
    sameColorIdempotent_three_eq_diagonal, diagonal_mul_y_assoc, diagonal_mul_psi_assoc,
    diagonal_mul_e,
    Function.comp_apply, Equiv.swap_apply_def]
  noncomm_ring [(commute_y (P := $p) (n := 3) 1 0).left_comm,
    (commute_y (P := $p) (n := 3) 2 0).left_comm,
    (commute_y (P := $p) (n := 3) 2 1).left_comm]))

/-- The three-strand braid relation, solved for the word `ψ₀ψ₁ψ₀` acting on a sequence. -/
private theorem psi_braid_three (a b c : I) :
    psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, b, c])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, b, c])) -
        if a = c then orderedProdEval ![y 0, y 2, y 1] (P.braidPolynomial a b) * e ![a, b, c]
        else 0 := by
  have hb := psi_braid (P := P) (n := 3) (r := 0) (s := 1) rfl ![a, b, c]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val] at hb
  by_cases hac : a = c <;> simp only [hac, ↓reduceIte] at hb ⊢ <;>
    linear_combination (norm := noncomm_ring) -hb

private theorem adjacent_same (a : I) :
    psi (P := P) (n := 3) 0 *
        (((y 2 - y 0) * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) -
          (y 2 - y 0) ^ 2 * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0) * e ![a, a, a]) =
      ((y 2 - y 0) * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) -
        (y 2 - y 0) ^ 2 * (y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0) *
          (psi 1 * e ![a, a, a]) := by
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, a, a])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, a, a])) := by
    simpa only [↓reduceIte, Parameters.braidPolynomial_self, map_zero, zero_mul, sub_zero]
      using psi_braid_three (P := P) a a a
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
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, a, c])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, a, c])) := by
    simpa only [hac, ↓reduceIte, sub_zero] using psi_braid_three (P := P) a a c
  normalize_resolution_dots P
  simp only [hac, ↓reduceIte, zero_smul, add_zero]
  noncomm_ring [hb']

private theorem adjacent_outside_equal (a b : I) (hab : a ≠ b) :
    psi (P := P) (n := 3) 0 *
        ((y 2 - y 1 - (y 2 - y 1) ^ 2 * psi 1) * psi 0 * e ![a, b, a]) =
      ((y 2 - y 0) * psi 1 - (y 2 - y 0) ^ 2 * psi 1 * psi 0) *
        (psi 1 * e ![a, b, a]) := by
  have hb' : psi (P := P) (n := 3) 0 * (psi 1 * (psi 0 * e ![a, b, a])) =
      psi 1 * (psi 0 * (psi 1 * e ![a, b, a])) -
        orderedProdEval ![y 0, y 2, y 1] (P.braidPolynomial a b) * e ![a, b, a] := by
    simpa only [↓reduceIte] using psi_braid_three (P := P) a b a
  have hq0 : psi (P := P) (n := 3) 0 * (psi 0 * e ![a, b, a]) =
      orderedProdEval ![y 0, y 1] (P.Q a b) * e ![a, b, a] := by
    simpa [mul_assoc] using psi_mul_self_mul_e (P := P) (n := 3) 0 ![a, b, a]
  have hq1 : psi (P := P) (n := 3) 1 * (psi 1 * e ![a, b, a]) =
      orderedProdEval ![y 2, y 1] (P.Q a b) * e ![a, b, a] := by
    rw [← mul_assoc, psi_mul_self_mul_e]
    simp only [Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk, Matrix.cons_val]
    rw [← P.rename_swap_Q a b, ← Matrix.comp_vec2, orderedProdEval_rename_of_pairwise_commute
      (x := y ∘ ![1, 2]) (fun _ _ _ => commute_y _ _), Function.comp_assoc,
      Matrix.cons_cons_comp_swap_zero_one, Matrix.comp_vec2]
  -- The remaining identity is the braid-defect cancellation, multiplied by the dot difference.
  suffices hc :
      (y 2 - y 0) * (((y 2 - y 0) *
        orderedProdEval ![y 0, y 2, y 1] (P.braidPolynomial a b)) * e ![a, b, a]) =
      (y 2 - y 0) * ((orderedProdEval ![y 2, y 1] (P.Q a b) -
        orderedProdEval ![y 0, y 1] (P.Q a b)) * e ![a, b, a]) by
    normalize_resolution_dots P
    simp only [Ne.symm hab, ↓reduceIte, zero_smul]
    noncomm_ring [hb', hq0, hq1]
    linear_combination
      (norm := noncomm_ring [(commute_y (P := P) (n := 3) 2 0).left_comm]) hc
  exact congrArg (fun z => (y 2 - y 0) * (z * e ![a, b, a]))
    (sub_mul_orderedProdEval_braidPolynomial (P := P) (n := 3) 0 2 1 a b)

/-- A crossing moves past the two consecutive resolution intertwiners on three strands. -/
theorem psi_mul_resolutionIntertwiner_mul_resolutionIntertwiner_three :
    psi (P := P) (n := 3) 0 * resolutionIntertwiner P 1 * resolutionIntertwiner P 0 =
      resolutionIntertwiner P 1 * resolutionIntertwiner P 0 * psi 1 := by
  apply eq_of_forall_mul_e_eq
  intro i
  have hi : i = ![i 0, i 1, i 2] := (FinVec.etaExpand_eq i).symm
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, i = ![a, b, c] := ⟨_, _, _, hi⟩
  have hp : psi (P := P) (n := 3) 1 * e ![a, b, c] = e ![a, c, b] * psi 1 := by
    rw [psi_mul_e]
    congr 2
    simpa only [Matrix.cons_cons_comp_swap_zero_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.val_one, Nat.reduceAdd, Fin.reduceFinMk] using
      (Matrix.cons_swap a ![b, c] (0 : Fin 2) 1).symm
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
      simpa only [hac, ↓reduceIte, sub_zero, mul_assoc] using psi_braid_three (P := P) a b c

variable {n : ℕ}

/-- The three-strand crossing identity placed at any consecutive triple of strands. -/
theorem psi_mul_resolutionIntertwiner_mul_resolutionIntertwiner (r : ℕ) (h : r + 2 < n) :
    psi (P := P) (n := n) ⟨r, by omega⟩ * resolutionIntertwiner P ⟨r + 1, by omega⟩ *
        resolutionIntertwiner P ⟨r, by omega⟩ =
      resolutionIntertwiner P ⟨r + 1, by omega⟩ * resolutionIntertwiner P ⟨r, by omega⟩ *
        psi ⟨r + 1, by omega⟩ := by
  have he := congrArg (blockMap P r 3 n (by omega))
    (psi_mul_resolutionIntertwiner_mul_resolutionIntertwiner_three (P := P))
  simpa using he

end TauCeti.KLR.QuiverHeckeAlgebra

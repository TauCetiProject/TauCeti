/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Character
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Enumerative.Partition.Small
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.RimHook
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# The Specht characters at a transposition

**Frobenius's formula** computes the value of the character `χ^λ` of the Specht module `S^λ` at a
transposition `τ` of `Sₙ` from the contents `j - i` of the cells `(i, j)` of the Young diagram of
`λ`:

`n (n - 1) · χ^λ(τ) = 2 · (∑_{(i, j) ∈ λ} (j - i)) · χ^λ(1)`

(`TauCeti.mul_spechtChar_swap`).  For the shapes `(n)` and `(1ⁿ)` the contents are
`0, 1, …, n - 1` and their negatives, matching the values `1` and `-1` of the trivial and the sign
characters.  Through the central characters, the formula says that the sum of the `n (n - 1) / 2`
transpositions in the group algebra acts on `S^λ` by the content sum of `λ`.  The ratios
`χ^λ(τ) / χ^λ(1)` determine the Fourier coefficients of the random transposition measure on
`Sₙ`, whose convergence to the uniform law Diaconis and Shahshahani analysed with this formula.

## The route

The proof is by induction on `n ≥ 2`.  For `n = 2` the shapes are `(2)` and `(1, 1)`, whose
characters are the trivial and the sign characters.  For `n ≥ 3` a transposition fixes a point, so
its cycle type has a part `1`, and the Murnaghan–Nakayama rule with that part
(`TauCeti.spechtChar_eq_sum_rimHook`), whose rim hooks are the corners `c` of `λ`
(`YoungDiagram.sum_isRimHook_ofPartition_eq_sum_corners`), gives
`χ^λ(τ) = ∑_c χ^{λ ∖ c}(τ')` for a transposition `τ'` of `Sₙ₋₁`.  Removing a corner lowers the
content sum by the content of the corner, so the induction hypothesis turns the right side into
`2 / ((n - 1) (n - 2))` times `C(λ) ∑_c f^{λ ∖ c} - ∑_c content(c) f^{λ ∖ c}`, where `C(λ)` is the
content sum and `f^λ = χ^λ(1)` the number of standard tableaux.  The first sum is `f^λ`
(`TauCeti.standardCount_eq_sum_corners`) and the second is `2 C(λ) f^λ / n`
(`TauCeti.card_mul_sum_cellContent_mul_standardCount_erase`, a consequence of the hook-length
formula), which leaves `2 C(λ) f^λ / (n (n - 1))`.

## Main results

* `TauCeti.mul_spechtChar_swap`: **Frobenius's formula** for the Specht characters at a
  transposition.
* `TauCeti.sum_sum_spechtChar_swap`: Frobenius's formula summed over all pairs of positions, valid
  for every `n`.

## References

* G. Frobenius, *Über die Charaktere der symmetrischen Gruppe*, Sitzungsber. Preuss. Akad. Wiss.
  Berlin (1900), 516–534.
* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346, Section 9.2.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I,
  Section 7, Example 7.
-/

public section

namespace TauCeti

open Equiv Finset YoungDiagram

/-- Frobenius's formula in `S₂`, where the shapes `(2)` and `(1, 1)` carry the trivial and the sign
characters, of contents `0, 1` and `0, -1`. -/
private theorem mul_spechtChar_swap_two (μ : Nat.Partition 2) {i j : Fin 2} (hij : i ≠ j) :
    (2 : ℤ) * (2 - 1) * spechtChar μ (swap i j)
      = 2 * (∑ c ∈ (ofPartition μ).cells, cellContent c) * standardCount (ofPartition μ) := by
  have hcol : (ofPartition μ).colLen 0 ≤ 2 := by
    rw [colLen_zero_ofPartition, ← Multiset.length_sort (· ≥ ·)]
    rcases Nat.Partition.sort_parts_two μ with h | h <;> simp [h]
  rw [sum_cells_eq_sum_range _ hcol cellContent, ← finrank_spechtModule (R := ℚ)]
  rcases Nat.Partition.sort_parts_two μ with h | h
  · have hC : ∑ i ∈ range 2, ∑ j ∈ range ((ofPartition μ).rowLen i), cellContent (i, j) = 1 := by
      simp [Finset.sum_range_succ, rowLen_ofPartition, h]
    obtain rfl : μ = Nat.Partition.indiscrete 2 := Nat.Partition.ext (by
      rw [Nat.Partition.indiscrete_parts two_ne_zero, ← Multiset.sort_eq μ.parts (· ≥ ·), h,
        Multiset.coe_singleton])
    rw [hC]
    simp [finrank_spechtModule_indiscrete]
  · have hC : ∑ i ∈ range 2, ∑ j ∈ range ((ofPartition μ).rowLen i), cellContent (i, j) = -1 := by
      simp [Finset.sum_range_succ, rowLen_ofPartition, h]
    obtain rfl : μ = Nat.Partition.ones 2 := Nat.Partition.ext (by
      rw [Nat.Partition.ones_parts, ← Multiset.sort_eq μ.parts (· ≥ ·), h,
        ← Multiset.coe_replicate, List.replicate_succ, List.replicate_one])
    rw [hC]
    simp [finrank_spechtModule_ones, Perm.sign_swap hij]

/-- The induction step of Frobenius's formula, from `Sₘ` to `Sₘ₊₁` for `m ≥ 2`. -/
private theorem mul_spechtChar_swap_succ {m : ℕ} (hm : 2 ≤ m)
    (ih : ∀ (μ : m.Partition) (i j : Fin m), i ≠ j →
      (m : ℤ) * (m - 1) * spechtChar μ (swap i j)
        = 2 * (∑ c ∈ (ofPartition μ).cells, cellContent c) * standardCount (ofPartition μ))
    (μ : (m + 1).Partition) {i j : Fin (m + 1)} (hij : i ≠ j) :
    ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) - 1) * spechtChar μ (swap i j)
      = 2 * (∑ c ∈ (ofPartition μ).cells, cellContent c) * standardCount (ofPartition μ) := by
  set D := ofPartition μ with hDdef
  set C := ∑ c ∈ D.cells, cellContent c with hCdef
  have hD : D.card = m + 1 := card_ofPartition μ
  -- a transposition of `Sₘ`, whose cycle type is that of `swap i j` with one fixed point fewer
  set a₀ : Fin m := ⟨0, by omega⟩
  set a₁ : Fin m := ⟨1, by omega⟩
  have h01 : a₀ ≠ a₁ := by simp [a₀, a₁]
  have hparts : (swap i j).partition.parts = 1 ::ₘ (swap a₀ a₁).partition.parts := by
    rw [Perm.parts_partition_swap hij, Perm.parts_partition_swap h01, Fintype.card_fin,
      Fintype.card_fin, show m + 1 - 2 = (m - 2) + 1 by omega, Multiset.replicate_succ,
      Multiset.cons_swap]
  -- the Murnaghan–Nakayama rule with the part `1`, as a sum over the corners of `D`
  let g : YoungDiagram → ℤ := fun Y => if h : Y.card = m then
    (-1) ^ D.rimHookHeight Y * spechtChar (Y.toPartition h) (swap a₀ a₁) else 0
  have hMN : spechtChar μ (swap i j) = ∑ c ∈ D.corners, g (D.erase c) := by
    rw [spechtChar_eq_sum_rimHook μ _ _ hparts, ← sum_isRimHook_ofPartition_eq_sum_corners hD g]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [g, toPartition_ofPartition, hDdef]
  -- each corner contributes through the induction hypothesis
  have hcorner : ∀ c ∈ D.corners, (m : ℤ) * (m - 1) * g (D.erase c)
      = 2 * (C - cellContent c) * standardCount (D.erase c) := by
    intro c hc
    have hcc : IsCorner D c := mem_corners.mp hc
    have hcard : (D.erase c).card = m := by have := hcc.card_erase; omega
    have hih := ih ((D.erase c).toPartition hcard) _ _ h01
    rw [ofPartition_toPartition] at hih
    simp only [g, hcard, ↓reduceDIte, hcc.rimHookHeight_erase, pow_zero, one_mul, hih, hCdef,
      hcc.cells_erase, Finset.sum_erase_eq_sub hcc.mem]
  have hsum : (m : ℤ) * (m - 1) * spechtChar μ (swap i j)
      = 2 * C * ∑ c ∈ D.corners, (standardCount (D.erase c) : ℤ)
        - 2 * ∑ c ∈ D.corners, cellContent c * standardCount (D.erase c) := by
    rw [hMN, Finset.mul_sum, Finset.sum_congr rfl hcorner, Finset.mul_sum (s := D.corners),
      Finset.mul_sum (s := D.corners), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  -- the corner recursion for `f^D`, and the contents of the erased corners
  have hf : (standardCount D : ℤ) = ∑ c ∈ D.corners, (standardCount (D.erase c) : ℤ) := by
    rw [standardCount_eq_sum_corners (by omega : 0 < D.card), Nat.cast_sum]
  have hcont := card_mul_sum_cellContent_mul_standardCount_erase D
  rw [hD] at hcont
  refine mul_left_cancel₀ (by omega : (m : ℤ) - 1 ≠ 0) ?_
  push_cast at hcont ⊢
  linear_combination ((m : ℤ) + 1) * hsum - 2 * hcont - 2 * C * ((m : ℤ) + 1) * hf

/-- **Frobenius's formula for the Specht characters at a transposition.**  For a partition `μ` of
`n` and a transposition `(i j)` of `Sₙ`,

`n (n - 1) · χ^μ((i j)) = 2 · (∑_{(r, c) ∈ μ} (c - r)) · χ^μ(1)`,

the sum running over the cells of the Young diagram of `μ`, with `c - r` the content of the cell
in row `r` and column `c` (`YoungDiagram.cellContent`).  The degree `χ^μ(1)` is the number of
standard Young tableaux of shape `μ`. -/
theorem mul_spechtChar_swap {n : ℕ} (μ : n.Partition) {i j : Fin n} (hij : i ≠ j) :
    (n : ℤ) * (n - 1) * spechtChar μ (swap i j)
      = 2 * (∑ c ∈ (ofPartition μ).cells, cellContent c) * spechtChar μ 1 := by
  rw [spechtChar_one, finrank_spechtModule]
  have hn : 2 ≤ n := by
    have := Fin.val_ne_of_ne hij
    omega
  induction n, hn using Nat.le_induction with
  | base => exact_mod_cast mul_spechtChar_swap_two μ hij
  | succ m hm ih => exact mul_spechtChar_swap_succ hm (fun ν _ _ h => ih ν h) μ hij


/-- **Frobenius's formula summed over all pairs of positions.** The sum of the values of a Specht
character at the transpositions `(a b)` over all pairs `(a, b)`, where `(a b)` is the identity when
`a = b`, is `(n + 2 C(μ)) χ^μ(1)`, with `C(μ)` the content sum of the Young diagram of `μ`. Unlike
`TauCeti.mul_spechtChar_swap` this holds for every `n`. -/
theorem sum_sum_spechtChar_swap {n : ℕ} (μ : n.Partition) :
    ∑ a : Fin n, ∑ b : Fin n, spechtChar μ (swap a b) =
      (n + 2 * ∑ c ∈ (ofPartition μ).cells, cellContent c) * spechtChar μ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · -- With at most one card every transposition is the identity, and the only possible cell of
    -- the Young diagram is `(0, 0)`, of content `0`.
    have hC : ∑ c ∈ (ofPartition μ).cells, cellContent c = 0 := by
      have hcard : (ofPartition μ).card ≤ 1 := by
        rw [card_ofPartition]
        omega
      refine sum_eq_zero fun c hc ↦ ?_
      have h0 : ((0, 0) : ℕ × ℕ) ∈ (ofPartition μ).cells := by
        rw [mem_cells] at hc ⊢
        exact (ofPartition μ).up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
      rw [card_le_one.mp hcard c hc _ h0, cellContent_mk, sub_self]
    have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    simp only [Subsingleton.elim _ (1 : Perm (Fin n)), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hC, mul_zero, add_zero]
    interval_cases n <;> simp
  · -- Every transposition `(a b)` with `a ≠ b` is conjugate to `τ = (0 1)`.
    set τ : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hτ
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hval (a b : Fin n) : spechtChar μ (swap a b) =
        spechtChar μ τ + if a = b then spechtChar μ 1 - spechtChar μ τ else 0 := by
      split_ifs with hab
      · rw [hab, swap_self, ← Perm.one_def]
        ring
      · rw [spechtChar_eq_of_isConj μ (Perm.isConj_swap hab h01), add_zero]
    have hfrob := mul_spechtChar_swap μ h01
    rw [← hτ] at hfrob
    simp only [hval, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq, mem_univ, ite_true]
    linear_combination hfrob

end TauCeti

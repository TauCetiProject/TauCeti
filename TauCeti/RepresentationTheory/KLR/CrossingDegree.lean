/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import TauCeti.GroupTheory.Perm.Parabolic
public import TauCeti.LinearAlgebra.Matrix.Cartan.RootForm
public import TauCeti.RepresentationTheory.KLR.Sequence

import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Degrees of coloured crossing words

A crossing of colours `i,j` has degree minus their symmetrized Cartan entry.
The degree of a word is the sum of these local degrees, tracking the colours through
the suffix to the right of each crossing. For a reduced word this is precisely the sum
over inversions of its permutation, with weights at the original source positions.
Consequently the degree is independent of the reduced expression.

The length-additive composition law gives the degree of a product of reduced crossings;
inversion gives the same degree with source and target interchanged. These formulas
determine the crossing contributions to the degrees of polynomial–crossing basis elements.
Reversing a word with its target colours preserves the degree for symmetric local degrees,
and the ascending and descending Coxeter cycles have explicit sums over the strands they cross.
A shuffle has only inversions between its two source blocks; its degree is the sum over
exactly those cross-block pairs it reverses. No coefficient ring or polynomial parameters
enter these degrees.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.1–2.3, for degrees of coloured diagrams and their basis elements.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
-/

public section

namespace TauCeti

open BraidGroup

variable {I : Type*} {n : ℕ}

/-- The degree of a word with local colour degree `f`, evaluated from right to left
on its source colours.
The leftmost crossing sees the colours permuted by the entire suffix. -/
noncomputable def coloredWordDegree (f : I → I → ℤ) : List (Fin (n - 1)) → (Fin n → I) → ℤ
  | [], _ => 0
  | r :: ω, i =>
    f (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
      (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) + coloredWordDegree f ω i

@[simp]
theorem coloredWordDegree_nil (f : I → I → ℤ) (i : Fin n → I) :
    coloredWordDegree f [] i = 0 := (rfl)

/-- Prepending a letter adds its local degree after the suffix has permuted the colours. -/
@[simp]
theorem coloredWordDegree_cons (f : I → I → ℤ) (r : Fin (n - 1))
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    coloredWordDegree f (r :: ω) i =
      f (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
        (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) + coloredWordDegree f ω i := (rfl)

/-- Concatenating diagrams adds their degrees, using the target colours of the right
diagram as the source colours of the left diagram. This holds for all words. -/
theorem coloredWordDegree_append (f : I → I → ℤ) (ω τ : List (Fin (n - 1))) (i : Fin n → I) :
    coloredWordDegree f (ω ++ τ) i =
      coloredWordDegree f ω (i ∘ (((permCoxeterSystem n).wordProd τ)⁻¹ : Equiv.Perm (Fin n))) +
        coloredWordDegree f τ i := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    simp only [List.cons_append, coloredWordDegree_cons, CoxeterSystem.wordProd_append,
      mul_inv_rev, Equiv.Perm.mul_apply, Function.comp_apply, ih, add_assoc]

/-- Reversing a diagram and exchanging the arguments of its local degrees preserves its
degree, using the original target colours as the new source colours. No reducedness
assumption is needed. -/
theorem coloredWordDegree_reverse (f : I → I → ℤ)
    (ω : List (Fin (n - 1))) (i : Fin n → I) :
    coloredWordDegree (fun a b => f b a) ω.reverse
        (i ∘ (((permCoxeterSystem n).wordProd ω)⁻¹ : Equiv.Perm (Fin n))) =
      coloredWordDegree f ω i := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    rw [List.reverse_cons, coloredWordDegree_append, coloredWordDegree_cons]
    have hcomp :
        (i ∘ ⇑((permCoxeterSystem n).wordProd (r :: ω))⁻¹) ∘
          ⇑((permCoxeterSystem n).wordProd [r])⁻¹ =
        i ∘ ⇑((permCoxeterSystem n).wordProd ω)⁻¹ := by
      ext a
      simp [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, transposition_eq_swap]
    rw [hcomp, ih]
    simp only [coloredWordDegree_cons, coloredWordDegree_nil, CoxeterSystem.wordProd_nil,
      inv_one, Equiv.Perm.one_apply, add_zero, Function.comp_apply,
      CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, mul_inv_rev,
      Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_inv,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [add_comm]

/-- Moving the first strand past the next `t` strands contributes its local degree with
each of them, in descending crossing order. -/
theorem coloredWordDegree_reverse_take_finRange (f : I → I → ℤ) {n : ℕ}
    (t : ℕ) (i : Fin (n + 1) → I) :
    coloredWordDegree f ((List.finRange (n + 1 - 1)).take t).reverse i =
      (((List.finRange (n + 1 - 1)).take t).map
        (fun r => f (i 0) (i (strandSucc r)))).sum := by
  induction t with
  | zero => simpa only [List.take_zero, List.reverse_nil, List.map_nil, List.sum_nil] using
      coloredWordDegree_nil f i
  | succ t ih =>
    by_cases hsat : n + 1 - 1 ≤ t
    · have hlen : (List.finRange (n + 1 - 1)).length ≤ t := by simp; omega
      simpa only [List.take_of_length_le hlen,
        List.take_of_length_le (by omega : (List.finRange (n + 1 - 1)).length ≤ t + 1)] using ih
    · have ht' : t < n + 1 - 1 := by omega
      have h0 := prod_map_transposition_take_reverse_apply_zero t (by omega : t < n + 1)
      have hs := prod_map_transposition_take_reverse_apply_of_lt t
        (s := strandSucc (⟨t, ht'⟩ : Fin (n + 1 - 1))) (by simp)
      have hpre : ((permCoxeterSystem (n + 1)).wordProd
          ((List.finRange (n + 1 - 1)).take t).reverse)⁻¹ (strand ⟨t, ht'⟩) = 0 := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        symm
        rw [← mk_eq_strand _ (by omega)]
        simpa only [permCoxeterSystem_wordProd] using h0
      have hfixed : ((permCoxeterSystem (n + 1)).wordProd
          ((List.finRange (n + 1 - 1)).take t).reverse)⁻¹ (strandSucc ⟨t, ht'⟩) =
            strandSucc ⟨t, ht'⟩ := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        symm
        simpa only [permCoxeterSystem_wordProd] using hs
      simp only [List.take_add_one,
        List.getElem?_eq_getElem (l := List.finRange (n + 1 - 1)) (i := t)
          (by simpa using ht'), List.getElem_finRange, Fin.cast_mk, Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        coloredWordDegree_cons, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, ih]
      rw [hpre, hfixed, add_comm]

/-- The descending Coxeter cycle moves the first colour past all the other colours. -/
theorem coloredWordDegree_reverse_finRange (f : I → I → ℤ) {n : ℕ}
    (i : Fin (n + 1) → I) :
    coloredWordDegree f (List.finRange (n + 1 - 1)).reverse i =
      ∑ r : Fin n, f (i 0) (i r.succ) := by
  have hs (r : Fin n) : strandSucc (n := n + 1) (Fin.cast (by omega) r) = r.succ := by
    apply Fin.ext
    simp only [val_strandSucc, Fin.val_cast, Fin.val_succ]
  have hlen : (List.finRange (n + 1 - 1)).length ≤ n := by simp
  simpa only [List.take_of_length_le hlen,
    ← List.ofFn_eq_map, List.sum_ofFn, Nat.add_sub_cancel, hs] using
    coloredWordDegree_reverse_take_finRange f n i

/-- The ascending Coxeter cycle moves the last colour past all preceding colours. -/
theorem coloredWordDegree_finRange (f : I → I → ℤ)
    {n : ℕ} (i : Fin (n + 1) → I) :
    coloredWordDegree f (List.finRange (n + 1 - 1)) i =
      ∑ r : Fin n, f (i r.castSucc) (i (Fin.last n)) := by
  rw [← coloredWordDegree_reverse f, coloredWordDegree_reverse_finRange,
    permCoxeterSystem_wordProd_finRange]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Function.comp_apply, Equiv.Perm.inv_def, Fin.finRotate_symm_zero,
    Fin.finRotate_symm_succ]

end TauCeti

namespace TauCeti.SymmetrizableDatum

open Finset BraidGroup

variable {I : Type*} {n : ℕ} (A : SymmetrizableDatum I)

/-- The degree of a crossing with the specified source colours. -/
def crossingDegree (i j : I) : ℤ := -A.symmetrizedMatrix i j

/-- A crossing has degree minus the symmetrized Cartan entry. -/
theorem crossingDegree_def (i j : I) :
    A.crossingDegree i j = -A.symmetrizedMatrix i j := (rfl)

/-- The local crossing degree in terms of the Cartan matrix and its symmetrizer. -/
theorem crossingDegree_eq_neg_symmetrizer_mul_cartan (i j : I) :
    A.crossingDegree i j = -((A.symmetrizer i : ℤ) * A.cartan i j) := by
  simp only [crossingDegree_def, symmetrizedMatrix_apply]

/-- Crossing degrees are symmetric in the two colours. -/
theorem crossingDegree_comm (i j : I) : A.crossingDegree i j = A.crossingDegree j i := by
  simp only [crossingDegree, symmetrizedMatrix_apply, A.symmetrizes i j]

@[simp]
theorem crossingDegree_self (i : I) : A.crossingDegree i i = -2 * A.symmetrizer i := by
  simp [crossingDegree, SymmetrizableDatum.symmetrizedMatrix_apply, mul_comm]

/-- The content-weighted crossing degree is minus the symmetrized Cartan pairing. -/
theorem weight_crossingDegree (β : I →₀ ℕ) (c : I) :
    Finsupp.weight (fun j => A.crossingDegree j c) β =
      -(A.symmetrizer c : ℤ) * β.sum (fun j m => A.cartan c j * m) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.crossingDegree_comm j c, A.crossingDegree_eq_neg_symmetrizer_mul_cartan]
  simp only [nsmul_eq_mul]
  ring

/-- Crossing every pair of strands between two sequences contributes minus the Cartan
pairing of their contents. -/
theorem sum_crossingDegree_eq_neg_finsuppBilinForm {β γ : I →₀ ℕ}
    (j : KLR.Seq β) (l : KLR.Seq γ) :
    ∑ r, ∑ s, A.crossingDegree (j r) (l s) =
      -A.symmetrizedMatrix.finsuppBilinForm
        (β.mapRange (↑) Nat.cast_zero) (γ.mapRange (↑) Nat.cast_zero) := by
  rw [Finset.sum_comm]
  calc
    (∑ s, ∑ r, A.crossingDegree (j r) (l s)) =
        ∑ s, -(A.symmetrizer (l s) : ℤ) * Finsupp.weight (A.cartan (l s)) β := by
      refine sum_congr rfl fun s _ ↦ ?_
      calc
        (∑ r, A.crossingDegree (j r) (l s)) =
            Finsupp.weight (fun c => A.crossingDegree c (l s)) β := by
          simpa only [Finsupp.weight_apply] using j.sum_comp (fun c => A.crossingDegree c (l s))
        _ = _ := by
          rw [A.weight_crossingDegree]
          simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, mul_comm (A.cartan (l s) _)]
    _ = -(Finsupp.weight
        (fun c => (A.symmetrizer c : ℤ) * Finsupp.weight (A.cartan c) β) γ) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (by
        simpa only [Finsupp.weight_apply] using
          l.sum_comp (fun c => (A.symmetrizer c : ℤ) * Finsupp.weight (A.cartan c) β))
    _ = _ := by
      rw [← A.finsuppBilinForm_symmetrizedMatrix_mapRange_natCast]
      simp only [Finsupp.mapRange.addMonoidHom_apply, Nat.coe_castAddMonoidHom]

/-- The degree of a reduced permutation crossing on a source colour sequence: sum the
local degrees at the pairs of source positions reversed by the permutation. -/
def permutationDegree (w : Equiv.Perm (Fin n)) (i : Fin n → I) : ℤ :=
  ∑ p ∈ univ.inversions w, A.crossingDegree (i p.1) (i p.2)

/-- The permutation degree is the sum of local crossing degrees over its inversions. -/
theorem permutationDegree_def (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    A.permutationDegree w i =
      ∑ p ∈ univ.inversions w, A.crossingDegree (i p.1) (i p.2) := (rfl)

/-- The inversion-sum formula for the permutation degree. -/
theorem permutationDegree_eq_sum_symmetrizer_mul_cartan (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    A.permutationDegree w i = ∑ p ∈ univ.inversions w,
      -((A.symmetrizer (i p.1) : ℤ) * A.cartan (i p.1) (i p.2)) := by
  simp only [permutationDegree_def, crossingDegree_eq_neg_symmetrizer_mul_cartan]

@[simp]
theorem permutationDegree_one (i : Fin n → I) : A.permutationDegree 1 i = 0 := by
  simp [permutationDegree, Equiv.Perm.coe_one]

/-- Adding a crossing at the target of a reduced diagram contributes the degree of
the two colours that have arrived at those target positions. -/
theorem permutationDegree_transposition_mul (w : Equiv.Perm (Fin n))
    (r : Fin (n - 1)) (h : w⁻¹ (strand r) < w⁻¹ (strandSucc r)) (i : Fin n → I) :
    A.permutationDegree (transposition r * w) i =
      A.crossingDegree (i (w⁻¹ (strand r))) (i (w⁻¹ (strandSucc r))) +
        A.permutationDegree w i := by
  classical
  have hc : strand r ⋖ strandSucc r := Fin.covBy_of_val_add_one_eq (by simp)
  rw [permutationDegree, transposition_eq_swap,
    w.inversions_swap_mul_of_lt hc h, sum_insert]
  · rfl
  · simp only [mem_inversions, mem_univ, true_and, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
    exact fun hx => hc.lt.not_gt hx.2

@[simp]
theorem permutationDegree_transposition (r : Fin (n - 1)) (i : Fin n → I) :
    A.permutationDegree (transposition r) i =
      A.crossingDegree (i (strand r)) (i (strandSucc r)) := by
  simpa using A.permutationDegree_transposition_mul 1 r
    (by simp [Fin.lt_def]) i

/-- Reading a reduced diagram from its other end preserves its degree, with the target
colour sequence `i ∘ w⁻¹` as the new source. -/
theorem permutationDegree_inv (w : Equiv.Perm (Fin n)) (i : Fin n → I) :
    A.permutationDegree w⁻¹ (i ∘ (w⁻¹ : Equiv.Perm (Fin n))) = A.permutationDegree w i := by
  unfold permutationDegree
  simp only [Function.comp_apply]
  rw [w.sum_inversions_inv (fun a b =>
    A.crossingDegree (i (w⁻¹ a)) (i (w⁻¹ b)))]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact sum_congr rfl fun p _ => A.crossingDegree_comm _ _

/-- The degree of a crossing word, evaluated from right to left
on its source colours.
The leftmost crossing sees the colours permuted by the entire suffix. -/
noncomputable def wordDegree (ω : List (Fin (n - 1))) (i : Fin n → I) : ℤ :=
  coloredWordDegree A.crossingDegree ω i

/-- Crossing word degrees specialize the colour-tracking sum to crossing degrees. -/
theorem wordDegree_def (ω : List (Fin (n - 1))) (i : Fin n → I) :
    A.wordDegree ω i = coloredWordDegree A.crossingDegree ω i := (rfl)

@[simp]
theorem wordDegree_nil (i : Fin n → I) : A.wordDegree [] i = 0 := (rfl)

/-- Prepending a letter adds its local degree after the suffix has permuted the colours. -/
@[simp]
theorem wordDegree_cons (r : Fin (n - 1)) (ω : List (Fin (n - 1))) (i : Fin n → I) :
    A.wordDegree (r :: ω) i =
      A.crossingDegree (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
        (i (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) + A.wordDegree ω i := (rfl)

/-- Prepending a crossing changes the word degree by minus the corresponding
symmetrized Cartan entry, after transporting colours through the suffix. -/
theorem wordDegree_cons_eq_sub_symmetrizer_mul_cartan
    (r : Fin (n - 1)) (ω : List (Fin (n - 1))) (c : Fin n → I) :
    A.wordDegree (r :: ω) c = A.wordDegree ω c -
      (A.symmetrizer (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r))) : ℤ) *
        A.cartan (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strand r)))
          (c (((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r))) := by
  rw [wordDegree_cons, crossingDegree_eq_neg_symmetrizer_mul_cartan]
  ring

/-- Concatenating diagrams adds their degrees, using the target colours of the right
diagram as the source colours of the left diagram. This holds for all words. -/
theorem wordDegree_append (ω τ : List (Fin (n - 1))) (i : Fin n → I) :
    A.wordDegree (ω ++ τ) i =
      A.wordDegree ω (i ∘ (((permCoxeterSystem n).wordProd τ)⁻¹ : Equiv.Perm (Fin n))) +
        A.wordDegree τ i :=
  coloredWordDegree_append A.crossingDegree ω τ i

/-- The sum of the local crossing degrees along any reduced expression is the inversion
sum at the source colours. In particular, the inversions are those of `wordProd ω`,
rather than of its inverse. -/
theorem wordDegree_eq_permutationDegree (ω : List (Fin (n - 1)))
    (hω : (permCoxeterSystem n).IsReduced ω) (i : Fin n → I) :
    A.wordDegree ω i = A.permutationDegree ((permCoxeterSystem n).wordProd ω) i := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    have ht : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    have hn : ¬(permCoxeterSystem n).IsLeftDescent
        ((permCoxeterSystem n).wordProd ω) r := by
      rw [CoxeterSystem.not_isLeftDescent_iff, ← CoxeterSystem.wordProd_cons,
        hω.eq, ht.eq, List.length_cons]
    have hne := (((permCoxeterSystem n).wordProd ω)⁻¹).injective.ne
      (strand_ne_strandSucc r)
    have hlt : ((permCoxeterSystem n).wordProd ω)⁻¹ (strand r) <
        ((permCoxeterSystem n).wordProd ω)⁻¹ (strandSucc r) := by
      rw [isLeftDescent_permCoxeterSystem_iff] at hn
      exact lt_of_le_of_ne (not_lt.mp hn) hne
    rw [wordDegree_cons, ih ht, CoxeterSystem.wordProd_cons,
      permCoxeterSystem_simple, A.permutationDegree_transposition_mul _ r hlt]

/-- Reduced expressions for the same permutation have the same coloured degree. -/
theorem wordDegree_eq_of_isReduced {ω τ : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hτ : (permCoxeterSystem n).IsReduced τ)
    (h : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd τ)
    (i : Fin n → I) : A.wordDegree ω i = A.wordDegree τ i := by
  rw [A.wordDegree_eq_permutationDegree ω hω, A.wordDegree_eq_permutationDegree τ hτ, h]

/-- Length-additive products of permutation crossings have additive coloured degrees. -/
theorem permutationDegree_mul (v w : Equiv.Perm (Fin n))
    (h : (permCoxeterSystem n).length (v * w) =
      (permCoxeterSystem n).length v + (permCoxeterSystem n).length w)
    (i : Fin n → I) :
    A.permutationDegree (v * w) i =
      A.permutationDegree v (i ∘ (w⁻¹ : Equiv.Perm (Fin n))) + A.permutationDegree w i := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  obtain ⟨τ, hτ, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  have hωτ : (permCoxeterSystem n).IsReduced (ω ++ τ) := by
    simp only [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, h, hω.eq, hτ.eq,
      List.length_append]
  rw [← CoxeterSystem.wordProd_append, ← A.wordDegree_eq_permutationDegree _ hωτ,
    A.wordDegree_append, A.wordDegree_eq_permutationDegree _ hω,
    A.wordDegree_eq_permutationDegree _ hτ]

/-- For a single colour, each inversion has degree `-2d`, recovering the nilHecke degree. -/
@[simp]
theorem permutationDegree_const (w : Equiv.Perm (Fin n)) (i : I) :
    A.permutationDegree w (fun _ => i) =
      -2 * A.symmetrizer i * (permCoxeterSystem n).length w := by
  simp [permutationDegree, permCoxeterSystem_length_eq_card_inversion,
    inversions_univ, mul_comm]

/-- A shuffle crosses only strands from different blocks. Its degree is the sum of the
local degrees for precisely those pairs whose order it reverses, with colours taken at
the source positions. This includes empty blocks. -/
theorem permutationDegree_of_isMinimalCosetRep_blockParabolicSet {n m : ℕ}
    {w : Equiv.Perm (Fin (n + m))}
    (hw : (permCoxeterSystem (n + m)).IsMinimalCosetRep (blockParabolicSet n m) w)
    (i : Fin (n + m) → I) :
    A.permutationDegree w i =
      ∑ a : Fin n, ∑ b : Fin m,
        if w (Fin.natAdd n b) < w (Fin.castAdd m a) then
          A.crossingDegree (i (Fin.castAdd m a)) (i (Fin.natAdd n b)) else 0 := by
  classical
  obtain ⟨hleft, hright⟩ := isMinimalCosetRep_blockParabolicSet_iff.mp hw
  have he : (finSumFinEquiv.trans (finCongr (show n + m = n + m from rfl))).symm.trans
      (finSumFinEquiv.trans w) = w := by
    ext x
    simp
  have hsum := sum_univ_inversions_shuffle rfl (finSumFinEquiv.trans w) hleft hright
    (fun x y => A.crossingDegree (i (w.symm x)) (i (w.symm y)))
  rw [he] at hsum
  simpa [permutationDegree_def] using hsum

end TauCeti.SymmetrizableDatum

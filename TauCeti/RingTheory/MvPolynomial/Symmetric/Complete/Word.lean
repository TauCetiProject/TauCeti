/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Combinatorics.Enumerative.Composition
import Mathlib.Data.List.Sort

/-!
# Complete homogeneous symmetric polynomials as sums over words

Over a finite linearly ordered alphabet `σ`, the monomials of degree `d` are the unordered
`d`-tuples of letters, and listing the letters of such a tuple in increasing order gives a weakly
increasing word `Fin d → σ`; conversely a weakly increasing word is the sorted listing of its
multiset of letters. So the complete homogeneous symmetric polynomial `h_d` is the sum of the
monomials `x_(u 0) ⋯ x_(u (d-1))` over the weakly increasing words `u` of length `d`
(`TauCeti.hsymm_eq_sum_prod_X`).

For a composition `β = (β₀, β₁, …)` of `n`, a word of length `n` is the same as a family of words,
one of length `βᵢ` on each block of `β`. Multiplying the expansions of the factors, the product
`h_β = h_(β₀) h_(β₁) ⋯` is the sum of the monomials of the words of length `n` that weakly
increase within each block of `β` (`TauCeti.prod_hsymm_eq_sum_prod_X`). This is the word model in
which the ribbon Schur polynomials expand in the `h_β`.

## Main results

* `TauCeti.hsymm_eq_sum_prod_X`: `h_d` is the sum over the weakly increasing words of length `d`.
* `TauCeti.prod_hsymm_eq_sum_prod_X`: `h_β` is the sum over the words weakly increasing within each
  block of `β`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999), §7.5.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {σ : Type*} (R : Type*) [CommSemiring R]

/-- The multiset of letters of a word, as an unordered tuple. -/
private def symOfWord {d : ℕ} (u : Fin d → σ) : Sym σ d :=
  ⟨univ.val.map u, by simp⟩

private theorem val_symOfWord {d : ℕ} (u : Fin d → σ) : (symOfWord u).val = ↑(List.ofFn u) :=
  Fin.univ_val_map u

variable [LinearOrder σ]

/-- The letters of an unordered tuple, listed in increasing order. -/
private def wordOfSym {d : ℕ} (s : Sym σ d) : Fin d → σ :=
  fun j => (s.val.sort)[(j : ℕ)]'(by simp)

private theorem ofFn_wordOfSym {d : ℕ} (s : Sym σ d) : List.ofFn (wordOfSym s) = s.val.sort :=
  List.ext_getElem (by simp) fun k _ _ => by rw [List.getElem_ofFn, wordOfSym]

private theorem monotone_wordOfSym {d : ℕ} (s : Sym σ d) : Monotone (wordOfSym s) := by
  rw [← List.sortedLE_ofFn_iff, ofFn_wordOfSym]
  exact (Multiset.pairwise_sort _ _).sortedLE

/-- **The word model of complete homogeneous symmetric polynomials**: `h_d` is the sum of the
monomials `x_(u 0) ⋯ x_(u (d-1))` over the weakly increasing words `u` of length `d`. -/
theorem hsymm_eq_sum_prod_X [Fintype σ] (d : ℕ) :
    hsymm σ R d = ∑ u : Fin d → σ with Monotone u, ∏ j, X (u j) := by
  rw [hsymm]
  refine (Finset.sum_nbij' symOfWord wordOfSym (fun _ _ => mem_univ _)
    (fun s _ => mem_filter.mpr ⟨mem_univ _, monotone_wordOfSym s⟩) (fun u hu => ?_)
    (fun s _ => ?_) fun u _ => ?_).symm
  · -- A weakly increasing word is the sorted listing of its letters.
    refine List.ofFn_injective ?_
    rw [ofFn_wordOfSym, val_symOfWord]
    exact List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE
      (mem_filter.mp hu).2.sortedLE_ofFn (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  · exact Subtype.ext (by rw [val_symOfWord, ofFn_wordOfSym, Multiset.sort_eq])
  · rw [val_symOfWord, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl

/-- A word weakly increases exactly when it weakly increases between adjacent positions. -/
private theorem monotone_iff_forall_adjacent {d : ℕ} {u : Fin d → σ} :
    Monotone u ↔ ∀ j j' : Fin d, (j' : ℕ) = j + 1 → u j ≤ u j' := by
  cases d with
  | zero => exact ⟨fun _ j => j.elim0, fun _ j => j.elim0⟩
  | succ d =>
    rw [Fin.monotone_iff_le_succ]
    refine ⟨fun h j j' hj => ?_, fun h i => h _ _ (by simp)⟩
    have hj' : (j : ℕ) < d := by omega
    have hcast : (⟨j, hj'⟩ : Fin d).castSucc = j := Fin.ext rfl
    have hsucc : (⟨j, hj'⟩ : Fin d).succ = j' := Fin.ext (by simp [hj])
    rw [← hcast, ← hsucc]
    exact h _

/-- **The word model of complete homogeneous products**: `h_β = h_(β₀) h_(β₁) ⋯` is the sum of the
monomials `x_(w 0) ⋯ x_(w (n-1))` over the words `w` that weakly increase within each block of
`β`. -/
theorem prod_hsymm_eq_sum_prod_X [Fintype σ] {n : ℕ} (β : Composition n) :
    ∏ i, hsymm σ R (β.blocksFun i) =
      ∑ w : Fin n → σ with
        ∀ t t' : Fin n, (t' : ℕ) = t + 1 → β.index t = β.index t' → w t ≤ w t',
        ∏ t, X (w t) := by
  simp_rw [hsymm_eq_sum_prod_X, monotone_iff_forall_adjacent]
  rw [Finset.prod_univ_sum]
  -- A word on `Fin n` is a family of words, one on each block of `β`.
  let Φ : (Fin n → σ) ≃ ∀ i, Fin (β.blocksFun i) → σ :=
    (Equiv.arrowCongr β.blocksFinEquiv.symm (Equiv.refl _)).trans (Equiv.piCurry fun _ _ => σ)
  have hΦ (w : Fin n → σ) (i : Fin β.length) (j : Fin (β.blocksFun i)) :
      Φ w i j = w (β.embedding i j) := by
    simp only [Φ, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
      Function.comp_apply, id_eq, Equiv.piCurry_apply, Sigma.curry,
      Composition.blocksFinEquiv_apply]
  refine (Finset.sum_equiv Φ (fun w => ?_) fun w _ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hΦ]
    constructor
    · intro hw i j j' hj
      refine hw _ _ ?_ (by rw [β.index_embedding, β.index_embedding])
      rw [β.coe_embedding, β.coe_embedding, hj, add_assoc]
    · intro hw t t' ht hi
      obtain ⟨⟨i, j⟩, rfl⟩ := β.blocksFinEquiv.surjective t
      obtain ⟨⟨i', j'⟩, rfl⟩ := β.blocksFinEquiv.surjective t'
      simp only [Composition.blocksFinEquiv_apply, β.index_embedding] at hi ht ⊢
      subst hi
      rw [β.coe_embedding, β.coe_embedding] at ht
      exact hw i j j' (by omega)
  · simp only [hΦ]
    exact (β.prod_prod_apply_embedding fun t => (X (w t) : MvPolynomial σ R)).symm

end TauCeti

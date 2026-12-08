/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Ribbon
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Ribbon Schur polynomials

The **ribbon Schur polynomial** `r_α` of a composition `α` of `n` is the skew Schur polynomial of
the ribbon of `α` (`Composition.ribbonOuter` / `Composition.ribbonInner`): the skew shape whose
rows, read from the bottom, have the lengths `α₀, α₁, …`, each row starting directly above the last
cell of the row below it. Ribbon Schur polynomials interpolate between `h_n = r_(n)` and
`e_n = r_(1, …, 1)`, and they are the images of the ribbon basis of the noncommutative symmetric
functions.

A semistandard tableau of a ribbon is the same as a word with descent composition `α`
(`Composition.ribbonTableauEquiv`), so `r_α` is the sum of the monomials `x_(w 0) ⋯ x_(w (n-1))`
over the words `w` that weakly increase within each block of `α` and strictly decrease between
consecutive blocks (`TauCeti.ribbonSchurPoly_eq_sum_prod_X`). Dropping the strict descents
gives the words weakly increasing within each block of `β`, whose monomials add up to
`h_β = h_(β₀) h_(β₁) ⋯` (`TauCeti.prod_hsymm_eq_sum_prod_X`); inclusion–exclusion over the
descents then expresses `r_α` in the `h_β`.

## Main definitions

* `TauCeti.ribbonSchurPoly N R α`: the ribbon Schur polynomial of `α` in `N` variables.

## Main results

* `TauCeti.ribbonSchurPoly_eq_sum_prod_X`: the word model of `r_α`.
* `TauCeti.ribbonSchurPoly_single`, `TauCeti.ribbonSchurPoly_ones`: `r_(n) = h_n` and
  `r_(1, …, 1) = e_n`.
* `TauCeti.prod_hsymm_eq_sum_prod_X`: the word model of `h_β`.
* `TauCeti.ribbonSchurPoly_eq_sum_neg_one_pow_mul_prod_hsymm`: **the expansion of ribbon Schur
  polynomials in the complete homogeneous products**,
  `r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`, the sum over the compositions `β` that `α` refines.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, second edition, Chapter I, §5,
  (5.4).
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  §7.16, Theorem 7.16.1, and §7.23.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercise 2.9.14.
-/

public section

namespace TauCeti

open Finset MvPolynomial

variable {n : ℕ}

section CommSemiring

variable (N : ℕ) (R : Type*) [CommSemiring R]

/-- The **ribbon Schur polynomial** `r_α` of a composition `α` in `N` variables: the skew Schur
polynomial of the ribbon of `α`. -/
noncomputable def ribbonSchurPoly (α : Composition n) : MvPolynomial (Fin N) R :=
  skewSchurPoly N R α.ribbonInner α.ribbonOuter

/-- Unfolds `TauCeti.ribbonSchurPoly`. -/
theorem ribbonSchurPoly_def (α : Composition n) :
    ribbonSchurPoly N R α = skewSchurPoly N R α.ribbonInner α.ribbonOuter :=
  (rfl)

variable {N R}

/-- The weight of a ribbon tableau is the content of its word. -/
private theorem weight_eq_sum_single (α : Composition n)
    (T : BoundedSkewSSYT N α.ribbonInner α.ribbonOuter) :
    T.weight = ∑ t, Finsupp.single ((α.ribbonTableauEquiv N T).val t) 1 := by
  ext a
  rw [BoundedSkewSSYT.weight_apply, α.content_apply_eq_card, Finset.sum_apply',
    Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finsupp.single_apply, Fin.val_inj]

/-- **The word model of ribbon Schur polynomials**: `r_α` is the sum of the monomials
`x_(w 0) ⋯ x_(w (n-1))` over the words `w` whose descent composition is `α`. -/
theorem ribbonSchurPoly_eq_sum_prod_X (α : Composition n) :
    ribbonSchurPoly N R α =
      ∑ w : Fin n → Fin N with α.IsDescentComposition w, ∏ t, X (w t) := by
  rw [ribbonSchurPoly_def, skewSchurPoly_eq_sum,
    Finset.sum_subtype (p := α.IsDescentComposition) _ fun w => by simp]
  exact Fintype.sum_equiv (α.ribbonTableauEquiv N) _ _ fun T => by
    simp only [weight_eq_sum_single, monomial_sum_one, ← X_pow_eq_monomial, pow_one]

/-- Ribbon Schur polynomials are homogeneous of degree `n`. -/
theorem isHomogeneous_ribbonSchurPoly (α : Composition n) :
    (ribbonSchurPoly N R α).IsHomogeneous n := by
  rw [ribbonSchurPoly_def]
  simpa only [α.card_ribbonOuter_sub_card_ribbonInner] using
    (isHomogeneous_skewSchurPoly : (skewSchurPoly N R α.ribbonInner α.ribbonOuter).IsHomogeneous _)

/-- Changing coefficients commutes with ribbon Schur polynomials. -/
@[simp]
theorem map_ribbonSchurPoly {S : Type*} [CommSemiring S] (f : R →+* S) (α : Composition n) :
    MvPolynomial.map f (ribbonSchurPoly N R α) = ribbonSchurPoly N S α :=
  map_skewSchurPoly f

/-- The ribbon of the composition `(n)` is a single row, so its ribbon Schur polynomial is the
complete homogeneous symmetric polynomial: `r_(n) = h_n`. -/
@[simp]
theorem ribbonSchurPoly_single (h : 0 < n) :
    ribbonSchurPoly N R (Composition.single n h) = hsymm (Fin N) R n := by
  have hcard := (Composition.single n h).card_ribbonOuter_sub_card_ribbonInner
  rw [Composition.ribbonInner_single] at hcard
  rw [ribbonSchurPoly_def, Composition.ribbonInner_single, skewSchurPoly_bot,
    diagramSchurPoly_eq_hsymm_of_colLen_le_one (Composition.colLen_ribbonOuter_single_le h)]
  simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, Nat.sub_zero] at hcard
  exact congrArg _ hcard

/-- The ribbon of the composition `(1, …, 1)` is a single column, so its ribbon Schur polynomial
is the elementary symmetric polynomial: `r_(1, …, 1) = e_n`. -/
@[simp]
theorem ribbonSchurPoly_ones : ribbonSchurPoly N R (Composition.ones n) = esymm (Fin N) R n := by
  have hcard := (Composition.ones n).card_ribbonOuter_sub_card_ribbonInner
  rw [Composition.ribbonInner_ones] at hcard
  rw [ribbonSchurPoly_def, Composition.ribbonInner_ones, skewSchurPoly_bot,
    diagramSchurPoly_eq_esymm_of_rowLen_le_one Composition.rowLen_ribbonOuter_ones_le]
  simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty, Nat.sub_zero] at hcard
  exact congrArg _ hcard

/-- **The word model of complete homogeneous products**: `h_β = h_(β₀) h_(β₁) ⋯` is the sum of the
monomials `x_(w 0) ⋯ x_(w (n-1))` over the words `w` that weakly increase within each block of
`β`. -/
theorem prod_hsymm_eq_sum_prod_X (β : Composition n) :
    ∏ i, hsymm (Fin N) R (β.blocksFun i) =
      ∑ w : Fin n → Fin N with
        ∀ t t' : Fin n, (t' : ℕ) = t + 1 → β.index t = β.index t' → w t ≤ w t',
        ∏ t, X (w t) := by
  -- Each factor `h_(βᵢ) = r_(βᵢ)` is the sum over the weakly increasing words of length `βᵢ`.
  have hfac (i : Fin β.length) : hsymm (Fin N) R (β.blocksFun i) =
      ∑ u : Fin (β.blocksFun i) → Fin N with
        ∀ j j' : Fin (β.blocksFun i), (j' : ℕ) = j + 1 → u j ≤ u j', ∏ j, X (u j) := by
    rw [← ribbonSchurPoly_single (β.one_le_blocksFun i), ribbonSchurPoly_eq_sum_prod_X]
    refine Finset.sum_congr (Finset.filter_congr fun u _ => ?_) fun _ _ => rfl
    have : Subsingleton (Fin (Composition.single _ (β.one_le_blocksFun i)).length) := by
      rw [Composition.single_length]
      infer_instance
    rw [Composition.isDescentComposition_iff]
    refine forall_congr' fun j => forall_congr' fun j' => imp_congr_right fun _ => ?_
    rw [Subsingleton.elim (Composition.index _ j) (Composition.index _ j')]
    simp only [ne_eq, not_true_eq_false, iff_false, not_lt]
  simp_rw [hfac]
  rw [Finset.prod_univ_sum]
  -- A word on `Fin n` is a family of words, one on each block of `β`.
  let Φ : (Fin n → Fin N) ≃ ∀ i, Fin (β.blocksFun i) → Fin N :=
    (Equiv.arrowCongr β.blocksFinEquiv.symm (Equiv.refl _)).trans
      (Equiv.piCurry fun i _ => Fin N)
  have hΦ (w : Fin n → Fin N) (i : Fin β.length) (j : Fin (β.blocksFun i)) :
      Φ w i j = w (β.embedding i j) :=
    rfl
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
    exact (β.prod_prod_apply_embedding fun t => (X (w t) : MvPolynomial (Fin N) R)).symm

end CommSemiring

/-! ### The expansion in complete homogeneous products -/

section CommRing

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The word `w` weakly increases from position `i` to position `i + 1`. -/
private abbrev AscendsAt (w : Fin n → Fin N) (i : Fin (n - 1)) : Prop :=
  w ⟨i, by omega⟩ ≤ w ⟨i + 1, by omega⟩

/-- The word `w` weakly increases from position `i` to position `i + 1` for every `i ∉ B`. -/
private abbrev AscendsOff (B : Finset (Fin (n - 1))) (w : Fin n → Fin N) : Prop :=
  ∀ i, i ∉ B → AscendsAt w i

/-- The descent composition of a word, read off its ascents and descents between adjacent
positions. -/
private theorem isDescentComposition_iff_ascendsOff (α : Composition n) (w : Fin n → Fin N) :
    α.IsDescentComposition w ↔
      AscendsOff (compositionAsSetEquiv n α.toCompositionAsSet) w ∧
        ∀ i ∈ compositionAsSetEquiv n α.toCompositionAsSet, ¬AscendsAt w i := by
  have key : α.IsDescentComposition w ↔ ∀ i : Fin (n - 1),
      (w ⟨i + 1, by omega⟩ < w ⟨i, by omega⟩ ↔
        i ∈ compositionAsSetEquiv n α.toCompositionAsSet) := by
    simp only [α.isDescentComposition_iff, α.mem_compositionAsSetEquiv_iff_index_ne]
    refine ⟨fun h i => h _ _ rfl, fun h t t' ht => ?_⟩
    obtain ⟨m, hm⟩ := t'
    dsimp only at ht
    subst ht
    exact h ⟨t, by omega⟩
  rw [key]
  refine ⟨fun h => ⟨fun i hi => not_lt.mp fun h' => hi ((h i).mp h'),
    fun i hi => not_le.mpr ((h i).mpr hi)⟩, fun h i => ⟨fun h' => ?_, fun hi => ?_⟩⟩
  · by_contra hi
    exact (not_lt.mpr (h.1 i hi)) h'
  · exact not_le.mp (h.2 i hi)

/-- The words weakly increasing within each block of `β` are those ascending at every position
that is not a boundary of `β`. -/
private theorem ascendsOff_iff (β : Composition n) (w : Fin n → Fin N) :
    AscendsOff (compositionAsSetEquiv n β.toCompositionAsSet) w ↔
      ∀ t t' : Fin n, (t' : ℕ) = t + 1 → β.index t = β.index t' → w t ≤ w t' := by
  simp only [AscendsOff, AscendsAt, β.mem_compositionAsSetEquiv_iff_index_ne, not_not]
  refine ⟨fun h t t' ht => ?_, fun h i hi => h _ _ rfl hi⟩
  obtain ⟨m, hm⟩ := t'
  dsimp only at ht
  subst ht
  exact h ⟨t, by omega⟩

/-- **Inclusion–exclusion over the descents of a word.** The indicator of having descent
composition `α` is the signed sum, over the sets `B` of boundaries of `α`, of the indicators of
ascending off `B`. -/
private theorem ite_isDescentComposition_eq_sum (α : Composition n) (w : Fin n → Fin N) :
    (if α.IsDescentComposition w then (1 : R) else 0) =
      ∑ B ∈ (compositionAsSetEquiv n α.toCompositionAsSet).powerset,
        (-1) ^ (#(compositionAsSetEquiv n α.toCompositionAsSet) - #B) *
          if AscendsOff B w then 1 else 0 := by
  set s := compositionAsSetEquiv n α.toCompositionAsSet
  have hsplit : (if α.IsDescentComposition w then (1 : R) else 0) =
      (if AscendsOff s w then 1 else 0) * if ∀ i ∈ s, ¬AscendsAt w i then 1 else 0 := by
    rw [if_congr (isDescentComposition_iff_ascendsOff α w) rfl rfl, ite_zero_mul_ite_zero, mul_one]
  have hD : (if ∀ i ∈ s, ¬AscendsAt w i then (1 : R) else 0) =
      ∑ B ∈ s.powerset, (-1) ^ (#s - #B) * if ∀ i ∈ s \ B, AscendsAt w i then 1 else 0 := by
    have hneg (i : Fin (n - 1)) : (if ¬AscendsAt w i then (1 : R) else 0) =
        1 + -(if AscendsAt w i then 1 else 0) := by
      split_ifs <;> simp
    rw [show (if ∀ i ∈ s, ¬AscendsAt w i then (1 : R) else 0) =
        ∏ i ∈ s, if ¬AscendsAt w i then (1 : R) else 0 by
          rw [Finset.prod_boole]
          congr,
      Finset.prod_congr rfl fun i _ => hneg i, Finset.prod_add]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.prod_const_one, one_mul, Finset.prod_neg,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hB), Finset.prod_boole]
    congr
  rw [hsplit, hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mem_powerset] at hB
  rw [mul_left_comm, ite_zero_mul_ite_zero, mul_one]
  refine congrArg _ (if_congr ⟨fun h i hi => ?_, fun h => ⟨fun i hi => h i fun hB' => hi (hB hB'),
    fun i hi => h i (Finset.mem_sdiff.mp hi).2⟩⟩ rfl rfl)
  by_cases his : i ∈ s
  · exact h.2 i (Finset.mem_sdiff.mpr ⟨his, hi⟩)
  · exact h.1 i his

/-- **The expansion of ribbon Schur polynomials in complete homogeneous products**:
`r_α = ∑_β (-1)^(ℓ(α) - ℓ(β)) h_β`, the sum over the compositions `β` that `α` refines, that is,
whose boundaries are boundaries of `α`, with `h_β = h_(β₀) h_(β₁) ⋯`. -/
theorem ribbonSchurPoly_eq_sum_neg_one_pow_mul_prod_hsymm (α : Composition n) :
    ribbonSchurPoly N R α =
      ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
        (-1) ^ (α.length - β.length) * ∏ i, hsymm (Fin N) R (β.blocksFun i) := by
  set s := compositionAsSetEquiv n α.toCompositionAsSet
  -- Index the compositions `β` that `α` refines by the subsets `B` of the boundaries of `α`.
  have hR : ∑ β : Composition n with β.boundaries ⊆ α.boundaries,
      (-1) ^ (α.length - β.length) * ∏ i, hsymm (Fin N) R (β.blocksFun i) =
      ∑ B ∈ s.powerset, (-1) ^ (#s - #B) *
        ∑ w : Fin n → Fin N with AscendsOff B w, ∏ t, X (w t) := by
    refine Finset.sum_equiv ((compositionEquiv n).trans (compositionAsSetEquiv n))
      (fun β => ?_) fun β _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
        Equiv.trans_apply, s, compositionEquiv, Equiv.coe_fn_mk,
        CompositionAsSet.compositionAsSetEquiv_subset_iff,
        Composition.toCompositionAsSet_boundaries]
    · simp only [Equiv.trans_apply, compositionEquiv, Equiv.coe_fn_mk, s,
        CompositionAsSet.card_compositionAsSetEquiv, Composition.toCompositionAsSet_length,
        prod_hsymm_eq_sum_prod_X, ← ascendsOff_iff]
      congr 2
      have hα := α.length_pos_iff
      have hβ := β.length_pos_iff
      omega
  -- Expand each word's indicator by inclusion–exclusion and swap the sums.
  have hw (w : Fin n → Fin N) :
      (if α.IsDescentComposition w then ∏ t, X (w t) else 0 : MvPolynomial (Fin N) R) =
        ∑ B ∈ s.powerset, (-1) ^ (#s - #B) * if AscendsOff B w then ∏ t, X (w t) else 0 := by
    rw [← boole_mul, ite_isDescentComposition_eq_sum (R := MvPolynomial (Fin N) R),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ => by rw [mul_assoc, boole_mul]
  rw [hR, ribbonSchurPoly_eq_sum_prod_X, Finset.sum_filter, Finset.sum_congr rfl fun w _ => hw w,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  simp only [mul_ite, mul_zero]

end CommRing

end TauCeti

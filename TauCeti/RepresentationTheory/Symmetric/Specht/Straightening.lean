/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.StandardTableau.Order
public import TauCeti.RepresentationTheory.Symmetric.Specht.Garnir
import TauCeti.Combinatorics.Young.Garnir.Basic

/-!
# The Garnir element and the straightening algorithm

The Garnir relation of `TauCeti/RepresentationTheory/Symmetric/Specht/Garnir.lean` says that over
any commutative ring the signed sum

`∑_{σ} sgn(σ) e_{σt} = 0`

over the permutations `σ` supported in a set `X` whose labels cannot be spread over the rows
available to them vanishes. The unscaled shuffle relation gives a rewriting step over the same
ring: **`e_t` lies in the span of the polytabloids `e_{σt}` for those `σ` that do not preserve
the columns of `t`**. Iterating this step and correcting column inversions shows that **the
standard polytabloids span the Specht module over any commutative ring**.

## Splitting the relation

A column permutation `q` scales the polytabloid by its sign
(`TauCeti.YoungTableau.polytabloid_relabel_of_mem_colSubgroup`), so its term
`sgn(q) e_{qt} = sgn(q)² e_t` is `e_t`.  Splitting the sum accordingly gives

`N · e_t + ∑_{σ ∉ colSubgroup t} sgn(σ) e_{σt} = 0`,

where `N` counts the permutations supported in `X` that preserve the columns of `t`.  This
multiplicity can vanish in the coefficient ring. The unscaled relation
`TauCeti.YoungTableau.polytabloid_eq_neg_sum_garnirShuffleTerm` instead counts each coset once.
The identity coset contributes `e_t`, and every other coset contributes a signed relabeling by
a permutation outside the column group.

## Which permutations are internal

For the Garnir set `X` of `t` at a cell `(i, j)` -- the labels of `t` in column `j` from row `i`
down together with those in column `j + 1` from row `i` up -- the internal permutations are
exactly the ones preserving the column-`j` half `TauCeti.YoungTableau.garnirSetLeft`, by
`TauCeti.YoungTableau.mem_colSubgroup_iff_image_garnirSetLeft_eq`. Whenever `(i, j + 1) ∈ μ`,
`TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_relabel_garnirSet` rewrites `e_t` using
permutations that exchange labels between the two columns. To ensure progress, straightening
uses this relation at an adjacent row descent after the columns are increasing.

## The straightening algorithm

The straightening step is the second of two moves that rewrite an arbitrary polytabloid into
standard ones.  If two labels of one column of `t` are out of order, exchanging them is a
permutation of the column group of `t`, so it changes the polytabloid only by its sign
(`TauCeti.YoungTableau.polytabloid_relabel_of_mem_colSubgroup`).  If instead the columns of `t`
increase but two labels of one row are out of order, then two labels in *adjacent* columns of one
row are, and the straightening step at that cell writes `e_t` in terms of the polytabloids of the
relabelings by the permutations of the Garnir set that move a label between the two columns it
straddles.

Termination is independent of coefficients. Transpose the tableau and sort its rows: its row word
now records the column of each original label. At a row inversion the transposed belt is the row
belt of `TauCeti.RowStandardTableau.garnir_induction`, so changing columns strictly decreases that
word. Within a fixed column assignment, correcting a column inversion moves its smaller label up
and strictly decreases the word recording the row of each label. Induction on these two levels
allows the recursive hypotheses to concern the actual relabelings, before any sorting.

## Main results

* `TauCeti.YoungTableau.card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero`: the
  Garnir relation with its column-group terms collected, **the Garnir element relation**.
* `TauCeti.YoungTableau.garnir_induction`: coefficient-free straightening induction on all tableaux.
* `TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard`: **the straightening
  algorithm**, every polytabloid lies in the span of the standard ones over any commutative ring.
* `TauCeti.spechtSubrepresentation_eq_span_standard`: the standard polytabloids span the Specht
  module over any commutative ring.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Sections 7 and 8.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Sections 2.5 and 2.6.
-/

public section

namespace TauCeti

open scoped BigOperators

namespace YoungTableau

variable {μ : YoungDiagram}

attribute [local instance] YoungTableau.decidablePredMemColSubgroup

/-! ## Collecting the column-group terms of a Garnir relation -/

/-- **The Garnir element relation.**  Under the hypotheses of the Garnir relation
`TauCeti.YoungTableau.sum_sign_smul_polytabloid_relabel_eq_zero` -- every label of `X` lying in a
column of `μ` with at most `r` cells, and `X` having more than `r` elements -- the permutations
supported in `X` that preserve the columns of `t` contribute one copy of `e_t` each, so the
relation reads as a multiple of `e_t` cancelling against the remaining terms.

The multiplicity is a natural scalar; it need not be invertible in the coefficient ring. -/
theorem card_nsmul_polytabloid_add_sum_sign_smul_polytabloid_relabel_eq_zero
    {R : Type*} [CommRing R] (t : YoungTableau μ) {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    [DecidablePred fun σ : Equiv.Perm (Fin μ.card) => ∀ k ∉ X, σ k = k] :
    ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∈ colSubgroup t} :
        Finset (Equiv.Perm (Fin μ.card))).card • polytabloid (R := R) t +
      ∑ σ ∈ ({σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t} :
          Finset (Equiv.Perm (Fin μ.card))),
        ((Equiv.Perm.sign σ : ℤ) : R) • polytabloid (R := R) (relabel σ t) = 0 := by
  rw [← sum_sign_smul_polytabloid_relabel_eq_zero (R := R) t hX hcard,
    ← Finset.sum_filter_add_sum_filter_not
      ({σ : Equiv.Perm (Fin μ.card) | ∀ k ∉ X, σ k = k} : Finset _) (fun σ => σ ∈ colSubgroup t),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hσ =>
    (sign_smul_polytabloid_relabel_of_mem_colSubgroup (Finset.mem_filter.mp hσ).2.2).symm

/-! ## Coefficient-free straightening induction -/

private theorem rowStandardize_transpose_relabel_eq_iff {t : YoungTableau μ}
    {σ : Equiv.Perm (Fin μ.card)} :
    rowStandardize (transpose (relabel σ t)) = rowStandardize (transpose t) ↔
      σ ∈ colSubgroup t := by
  rw [rowStandardize_eq_iff, funext_iff, mem_colSubgroup]
  simp only [rowIndex_transpose, colIndex_relabel]
  constructor
  · intro h k
    simpa using (h ((σ k).cast (YoungDiagram.card_transpose μ).symm)).symm
  · intro h k
    simpa using (h (σ⁻¹ (k.cast (YoungDiagram.card_transpose μ)))).symm

/-- In a fixed column assignment it suffices to treat the column-sorted representative:
correcting an inverted pair strictly decreases the row word without changing the assignment. -/
private theorem induction_on_col_inversions {P : YoungTableau μ → Prop}
    (hswap : ∀ (t : YoungTableau μ) (a b : Fin μ.card), a < b → colIndex t a = colIndex t b →
      rowIndex t b < rowIndex t a → P (relabel (Equiv.swap a b) t) → P t)
    {s : RowStandardTableau μ.transpose} (hsorted : ∀ t, transpose t = s.toTableau → P t)
    (t : YoungTableau μ) : rowStandardize (transpose t) = s → P t := by
  classical
  let r (u t : YoungTableau μ) := toLex (rowIndex u) < toLex (rowIndex t)
  have : IsTrans (YoungTableau μ) r := ⟨fun _ _ _ => lt_trans⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  induction t using (Finite.wellFounded_of_trans_of_irrefl r).induction with
  | h t ih =>
    intro ht
    by_cases hinc : ∀ (i k j : ℕ) (hik : i < k) (hk : (k, j) ∈ μ),
        t ⟨(i, j), μ.up_left_mem hik.le le_rfl hk⟩ < t ⟨(k, j), hk⟩
    · let u : RowStandardTableau μ.transpose :=
        ⟨transpose t, fun {j i k} hik hk => (transpose_apply_lt_transpose_apply_iff t).mpr
          (hinc i k j hik (YoungDiagram.mem_transpose.mp hk))⟩
      exact hsorted t (congrArg RowStandardTableau.toTableau
        ((rowStandardize_toTableau u).symm.trans ht))
    · push Not at hinc
      obtain ⟨i, k, j, hik, hk, hle⟩ := hinc
      let a := t ⟨(k, j), hk⟩
      let b := t ⟨(i, j), μ.up_left_mem hik.le le_rfl hk⟩
      have hr : rowIndex t b < rowIndex t a := by simpa only [a, b, rowIndex_apply] using hik
      have hc : colIndex t a = colIndex t b := by simp [a, b]
      have hab : a < b := lt_of_le_of_ne hle fun he => hr.ne (congrArg (rowIndex t) he).symm
      refine hswap t a b hab hc hr (ih _ ?_ ?_)
      · have hw : rowIndex (relabel (Equiv.swap a b) t) = rowIndex t ∘ Equiv.swap a b := by
          funext x
          simp only [rowIndex_relabel, Equiv.Perm.inv_def, Equiv.symm_swap, Function.comp_apply]
        simpa only [r, hw] using Pi.lex_desc (f := rowIndex t) hab.le hr
      · exact (rowStandardize_transpose_relabel_eq_iff.mpr (swap_mem_colSubgroup hc)).trans ht

/-- Induction by column swaps and Garnir straightening on arbitrary tableaux. At a row inversion
in a column-increasing tableau the induction hypotheses cover exactly the belt permutations that
change columns, and concern the relabeled tableaux themselves, without sorting their columns. -/
theorem garnir_induction {P : YoungTableau μ → Prop}
    (hstd : ∀ T : StandardYoungTableau μ, P T.toTableau)
    (hswap : ∀ (t : YoungTableau μ) (a b : Fin μ.card), a < b → colIndex t a = colIndex t b →
      rowIndex t b < rowIndex t a → P (relabel (Equiv.swap a b) t) → P t)
    (hgarnir : ∀ (t : YoungTableau μ),
      (∀ (r k c : ℕ) (hrk : r < k) (hc : (k, c) ∈ μ),
        t ⟨(r, c), μ.up_left_mem hrk.le le_rfl hc⟩ < t ⟨(k, c), hc⟩) →
      ∀ (i j : ℕ) (hc : (i, j + 1) ∈ μ),
        t ⟨(i, j + 1), hc⟩ < t ⟨(i, j), μ.up_left_mem le_rfl (Nat.le_succ j) hc⟩ →
        (∀ σ : Equiv.Perm (Fin μ.card), (∀ k ∉ garnirSet t i j, σ k = k) →
          σ ∉ colSubgroup t → P (relabel σ t)) → P t)
    (t : YoungTableau μ) : P t := by
  suffices H : ∀ (s : RowStandardTableau μ.transpose) (u : YoungTableau μ),
      rowStandardize (transpose u) = s → P u from H _ t rfl
  intro s
  induction s using RowStandardTableau.garnir_induction with
  | hstd S =>
    obtain ⟨T, rfl⟩ := (StandardYoungTableau.transposeEquiv μ).surjective S
    refine induction_on_col_inversions hswap fun u hu => ?_
    have heq : transpose u = transpose T.toTableau := by
      simpa only [StandardYoungTableau.transposeEquiv_apply,
        StandardYoungTableau.toRowStandard_toTableau, StandardYoungTableau.transpose_toTableau]
        using hu
    rw [transpose_injective heq]
    exact hstd T
  | hstep s j i hc hinv ih =>
    refine induction_on_col_inversions hswap fun u hu => ?_
    have reflect_lt {c d : ↥μ.transpose.cells} (h : s c < s d) :=
      (transpose_apply_lt_transpose_apply_iff u (c := c) (d := d)).mp (by
        simpa only [hu, RowStandardTableau.toTableau_apply] using h)
    refine hgarnir u ?_ i j (YoungDiagram.mem_transpose.mp hc) (reflect_lt hinv) ?_
    · intro r k c hrk hcell
      exact reflect_lt (s.row_strict (i := c) hrk (YoungDiagram.mem_transpose.mpr hcell))
    · intro σ hfix hcol
      let τ := (finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ
      have heq : rowStandardize (transpose (relabel σ u)) = τ • s := by
        rw [transpose_relabel, hu, rowStandardize_relabel, rowStandardize_toTableau]
      refine ih τ ?_ ?_ _ heq
      · intro k hk
        have hk' : k.cast (YoungDiagram.card_transpose μ) ∉ garnirSet u i j := by
          simpa only [← hu, mem_rowGarnirBelt, rowIndex_transpose, colIndex_transpose,
            mem_garnirSet] using hk
        simp only [τ, Equiv.permCongr_apply, finCongr_symm, finCongr_apply, hfix _ hk',
          Fin.cast_cast, Fin.cast_eq_self]
      · intro h
        apply hcol
        apply rowStandardize_transpose_relabel_eq_iff.mp
        rw [heq, h, hu, rowStandardize_toTableau]

/-- **The straightening algorithm**: over any commutative ring, every polytabloid lies in the
span of the polytabloids of the standard tableaux of the same shape. -/
theorem polytabloid_mem_span_polytabloid_standard {R : Type*} [CommRing R] (t : YoungTableau μ) :
    polytabloid (R := R) t ∈ Submodule.span R
      (Set.range fun T : StandardYoungTableau μ => polytabloid (R := R) T.toTableau) := by
  induction t using garnir_induction with
  | hstd T => exact Submodule.subset_span ⟨T, rfl⟩
  | hswap t a b _ hc _ ih =>
    rw [← sign_smul_polytabloid_relabel_of_mem_colSubgroup (R := R) (swap_mem_colSubgroup hc)]
    exact Submodule.smul_mem _ _ ih
  | hgarnir t _ i j hc _ ih =>
    refine (Submodule.span_le.mpr ?_)
      (polytabloid_mem_span_polytabloid_relabel_garnirSet (R := R) t hc)
    rintro _ ⟨σ, ⟨hfix, hcol⟩, rfl⟩
    exact ih σ hfix hcol

end YoungTableau

open YoungTableau

/-- **The standard polytabloids span the Specht module.**  The polytabloids span `S^μ` by
definition, and every one of them is a combination of the standard ones by
`TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_standard`. -/
theorem spechtSubrepresentation_eq_span_standard {R : Type*} [CommRing R] (μ : YoungDiagram) :
    (spechtSubrepresentation (R := R) μ).toSubmodule =
      Submodule.span R (Set.range fun T : StandardYoungTableau μ ↦
        polytabloid (R := R) T.toTableau) := by
  rw [spechtSubrepresentation_toSubmodule]
  refine Submodule.span_eq_span ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact polytabloid_mem_span_polytabloid_standard (R := R) t
  · rintro _ ⟨T, rfl⟩
    rw [← spechtSubrepresentation_toSubmodule]
    exact polytabloid_mem_spechtSubrepresentation (R := R) T.toTableau

end TauCeti

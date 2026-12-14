/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.GroupTheory.Coset.Basic

/-!
# The Garnir relations

The polytabloids `e_t` of the `μ`-tableaux span the Specht module `S^μ`, and the standard basis
theorem says that the polytabloids of the *standard* tableaux already do.  The relations that the
straightening algorithm rewrites an arbitrary polytabloid with are the **Garnir relations**, and
this file proves them.

Write `A_X` for the signed sum `∑ sgn(σ) σ` over the permutations `σ` fixing every label outside a
finite set `X` (`TauCeti.antisymmetrizerOn`, defined with the other signed sums in
`TauCeti/RepresentationTheory/Symmetric/Symmetrizer.lean`).  Over any commutative ring, the Garnir
relation is

`A_X · e_t = 0`

whenever `X` is too large to be spread over the rows available to it: all the labels of `X` lie in
columns of `μ` of length at most `r`, and `X` has more than `r` elements
(`TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero`).  Applied to the
polytabloid it reads as the vanishing of a signed sum of the polytabloids `e_{σt}`
(`TauCeti.YoungTableau.sum_sign_smul_polytabloid_relabel_eq_zero`).

Two facts drive the proof.

* **A signed sum kills whatever a transposition in it fixes.**  Right multiplication by the
  transposition pairs the summands of `A_X` without fixed points.  On a vector fixed by the
  transposition, the paired terms are negatives of each other and cancel even in characteristic
  two (`TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two`).
* **Pigeonhole in the columns.**  A column permutation `q` of `t` moves a label only within its own
  column, so in the tabloid `q · {t}` the labels of `X` still lie in columns of length at most `r`,
  that is, in `r` rows.  As `X` has more than `r` elements, two of them share a row of `q · {t}`,
  and the transposition swapping those two fixes that tabloid.  Every tabloid occurring in `e_t` is
  of this form, so `A_X` kills them all.

The sets `X` the relation is applied to are the **Garnir sets** `TauCeti.YoungTableau.garnirSet t i
j`: the labels of `t` in column `j` from row `i` downwards together with those in column `j + 1`
from row `i` upwards.  As soon as `(i, j + 1)` is a cell of `μ` there are `μ.colLen j + 1` of them
(`TauCeti.YoungTableau.card_garnirSet`) while they occupy only the `μ.colLen j` rows of column `j`,
so the relation applies
(`TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_garnirSet_polytabloid_eq_zero`).
The relation holds at every such cell. Once the columns increase, straightening uses it where
the label at `(i, j)` exceeds the one at `(i, j + 1)`. The two halves are described here as well:
`TauCeti.YoungTableau.garnirSetLeft` names the column-`j` half, and a permutation supported in the
set preserves the columns of `t` exactly when it maps that half onto itself
(`TauCeti.YoungTableau.mem_colSubgroup_iff_image_garnirSetLeft_eq`), which is the classical
description of the permutations internal to the halves as a product of two symmetric groups.

The **unscaled shuffle relation** counts each left coset `gH` just once, where `H` is the column
group restricted to permutations supported in `X`. The signed term is independent of the
representative: for `h ∈ H`, the sign of `h` in `sgn(gh)` cancels its sign on `e_t`.
The full sum is therefore `|H|` times the shuffle sum. Over `ℤ`, the tabloid module is free
and `|H|` is positive, so the shuffle sum vanishes. Mapping the integer tabloid coefficients
into any commutative ring preserves this unscaled relation, even when `|H|` becomes zero.
The identity coset contributes exactly `e_t`, so the relation writes `e_t` as the negative sum
over the other shuffles, with no division.

## Main definitions

* `TauCeti.YoungTableau.garnirSet`: the Garnir set of a tableau at a row and a column.
* `TauCeti.YoungTableau.garnirSetLeft`: its column-`j` half.
* `TauCeti.YoungTableau.GarnirShuffle`: the left cosets indexing the signed shuffle terms.

## Main results

* `TauCeti.YoungTableau.exists_ne_rowIndex_relabel_eq`: the pigeonhole step, two labels of an
  oversized set share a row after any column permutation.
* `TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero`: **the Garnir
  relation**.
* `TauCeti.YoungTableau.sum_sign_smul_polytabloid_relabel_eq_zero`: the relation as the
  vanishing of a signed sum of polytabloids.
* `TauCeti.YoungTableau.card_garnirSet`: a Garnir set has one more element than the column it
  straddles has cells.
* `TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_garnirSet_polytabloid_eq_zero`: the Garnir
  relation at a Garnir set.
* `TauCeti.YoungTableau.mem_colSubgroup_iff_image_garnirSetLeft_eq`: the permutations of a Garnir
  set internal to its halves are those preserving its left half.
* `TauCeti.YoungTableau.sum_garnirShuffleTerm_eq_zero`: the integral unscaled Garnir relation.
* `TauCeti.YoungTableau.polytabloid_eq_neg_sum_garnirShuffleTerm`: the unscaled relation with
  the identity coset isolated.
* `TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_relabel`: if `X` has more than `r`
  labels, each in a column of length at most `r`, then `e_t` lies in the span of the `e_{σt}`
  for permutations `σ` supported in `X` that do not preserve the columns of `t`.
* `TauCeti.YoungTableau.polytabloid_mem_span_polytabloid_relabel_garnirSet`: when `(i, j + 1) ∈ μ`,
  the same span statement holds for `garnirSet t i j`, using permutations that exchange labels
  between its two halves.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Section 7.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Section 2.6.
-/

public section

namespace TauCeti

open scoped BigOperators

namespace YoungTableau

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

/-! ## The Garnir relation -/

/-- **Pigeonhole in the columns.**  Suppose every label of `X` lies in a column of `μ` with at most
`r` cells, and `X` has more than `r` elements.  Then a column permutation `q` of `t` leaves two
distinct labels of `X` in a common row of `qt`: it moves each of them only inside its own column,
so all of them still lie in the top `r` rows. -/
theorem exists_ne_rowIndex_relabel_eq (t : YoungTableau μ) {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup t) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ rowIndex (relabel q t) x = rowIndex (relabel q t) y := by
  have hmaps : ∀ k ∈ X, rowIndex (relabel q t) k ∈ Finset.range r := by
    intro k hk
    have hcol : colIndex t (q⁻¹ k) = colIndex t k := mem_colSubgroup.mp (inv_mem hq) k
    have hmem : (rowIndex t (q⁻¹ k), colIndex t (q⁻¹ k)) ∈ μ := rowIndex_colIndex_mem t (q⁻¹ k)
    have hlt : rowIndex t (q⁻¹ k) < μ.colLen (colIndex t (q⁻¹ k)) :=
      YoungDiagram.mem_iff_lt_colLen.mp hmem
    rw [Finset.mem_range, rowIndex_relabel]
    calc rowIndex t (q⁻¹ k) < μ.colLen (colIndex t (q⁻¹ k)) := hlt
      _ = μ.colLen (colIndex t k) := by rw [hcol]
      _ ≤ r := hX k hk
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hcard) hmaps

/-- The antisymmetrizer of `X` annihilates every tabloid reachable from `{t}` by a column
permutation of `t`, because two labels of `X` share a row of that tabloid. -/
private theorem asAlgebraHom_antisymmetrizerOn_single_smul_tabloid_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) {q : Equiv.Perm (Fin μ.card)} (hq : q ∈ colSubgroup t) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (antisymmetrizerOn R X)
        (MonoidAlgebra.single (q • tabloid t) (1 : R)) = 0 := by
  classical
  obtain ⟨x, hx, y, hy, hxy, hrow⟩ := exists_ne_rowIndex_relabel_eq t hX hcard hq
  rw [antisymmetrizerOn_def]
  refine asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two _ _ _ (p := Equiv.swap x y)
    ?_ (Equiv.Perm.IsSwap.orderOf ⟨x, y, hxy, rfl⟩) (by simp [signLinearCharacter_swap hxy]) ?_
  · refine (mem_fixingSubgroup_iff _).mpr fun k hk => ?_
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hk (h ▸ hx)) (fun h => hk (h ▸ hy))
  · rw [Representation.ofMulAction_single, ← tabloid_relabel]
    exact congrArg (MonoidAlgebra.single · (1 : R))
      (smul_tabloid_eq_self_iff.mpr (swap_mem_rowSubgroup hrow))

/-- **The Garnir relation over any commutative ring.**  If every label of the finite set `X` lies
in a column of `μ` with at most `r` cells and `X` has more than `r` elements, then the
antisymmetrizer of `X` annihilates the polytabloid of `t`.

The labels of `X` cannot be spread over the rows of those columns, so every tabloid occurring in
`e_t` has two of them in a common row and is killed by the signed sum. -/
theorem asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (antisymmetrizerOn R X)
        (polytabloid (R := R) t) = 0 := by
  rw [polytabloid_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [map_smul, asAlgebraHom_antisymmetrizerOn_single_smul_tabloid_eq_zero t hX hcard q.property,
    smul_zero]

/-- **The Garnir relation, as a signed sum of polytabloids.**  Under the hypotheses of
`TauCeti.YoungTableau.asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero`, the signed sum of the
polytabloids of the relabelings `σt`, over the permutations `σ` supported in `X`, vanishes. -/
theorem sum_sign_smul_polytabloid_relabel_eq_zero (t : YoungTableau μ)
    {X : Finset (Fin μ.card)} {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r)
    (hcard : r < X.card)
    [DecidablePred fun σ : Equiv.Perm (Fin μ.card) => ∀ k ∉ X, σ k = k] :
    ∑ σ ∈ {σ : Equiv.Perm (Fin μ.card) | ∀ k ∉ X, σ k = k},
        ((Equiv.Perm.sign σ : ℤ) : R) • polytabloid (R := R) (relabel σ t) = 0 := by
  rw [← asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero (R := R) t hX hcard,
    asAlgebraHom_antisymmetrizerOn_apply]
  simp only [polytabloid_relabel]

/-! ## Garnir sets -/

/-- The **Garnir set** of a tableau `t` at row `i` and column `j`: the labels of `t` lying in
column `j` from row `i` downwards, together with those lying in column `j + 1` from row `i`
upwards.

When `(i, j + 1)` is a cell of `μ` this set has one element more than column `j` has cells, while
its labels stay in column `j` or `j + 1` under a column permutation of `t`; that is what makes the
Garnir relation apply to it. -/
def garnirSet (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  {k | (colIndex t k = j ∧ i ≤ rowIndex t k) ∨ (colIndex t k = j + 1 ∧ rowIndex t k ≤ i)}

@[simp]
theorem mem_garnirSet {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ garnirSet t i j ↔
      (colIndex t k = j ∧ i ≤ rowIndex t k) ∨ (colIndex t k = j + 1 ∧ rowIndex t k ≤ i) := by
  simp [garnirSet]

/-- Every label of a Garnir set at column `j` lies in a column with at most as many cells as column
`j` has, since columns of a Young diagram shorten to the right. -/
theorem colLen_colIndex_le_colLen_of_mem_garnirSet {t : YoungTableau μ} {i j : ℕ}
    {k : Fin μ.card} (hk : k ∈ garnirSet t i j) : μ.colLen (colIndex t k) ≤ μ.colLen j := by
  rcases mem_garnirSet.mp hk with ⟨hcol, -⟩ | ⟨hcol, -⟩
  · rw [hcol]
  · rw [hcol]
    exact μ.colLen_anti j (j + 1) (Nat.le_succ j)

/-- The cells occupied by a Garnir set: those of column `j` from row `i` down, and those of column
`j + 1` from row `i` up. -/
private theorem image_rowIndex_colIndex_garnirSet (t : YoungTableau μ) (i j : ℕ) :
    (garnirSet t i j).image (fun k => (rowIndex t k, colIndex t k)) =
      {c ∈ μ.cells | (c.2 = j ∧ i ≤ c.1) ∨ (c.2 = j + 1 ∧ c.1 ≤ i)} := by
  ext c
  simp only [Finset.mem_image, mem_garnirSet, Finset.mem_filter]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rowIndex_colIndex_mem t k, hk⟩
  · rintro ⟨hmem, hc⟩
    refine ⟨t ⟨c, hmem⟩, ?_, ?_⟩ <;> simp [hc]

/-- The cells of column `j` from row `i` down are those of the whole column that the first `i`
rows leave over. -/
private theorem card_filter_cells_col (i j : ℕ) :
    {c ∈ μ.cells | c.2 = j ∧ i ≤ c.1}.card = μ.colLen j - i := by
  have htop : {c ∈ μ.col j | c.1 < i} = {c ∈ {c ∈ μ.cells | c.1 < i} | c.2 = j} := by
    simp [YoungDiagram.col, Finset.filter_filter, and_comm]
  have hbot : {c ∈ μ.col j | ¬ c.1 < i} = {c ∈ μ.cells | c.2 = j ∧ i ≤ c.1} := by
    simp [YoungDiagram.col, Finset.filter_filter]
  have hsplit := Finset.card_filter_add_card_filter_not (s := μ.col j)
    (p := fun c : ℕ × ℕ => c.1 < i)
  rw [htop, hbot, YoungDiagram.card_filter_fst_lt_filter_snd_eq, ← μ.colLen_eq_card] at hsplit
  omega

/-- The cells of column `j + 1` from row `i` up are those of that column in the first `i + 1`
rows, and `(i, j + 1) ∈ μ` says the column reaches that far. -/
private theorem card_filter_cells_col_succ {i j : ℕ} (h : (i, j + 1) ∈ μ) :
    {c ∈ μ.cells | c.2 = j + 1 ∧ c.1 ≤ i}.card = i + 1 := by
  have hlt : i < μ.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.mp h
  -- the counting lemma filters the first `i + 1` rows before the column, so its nested filter
  -- has to be flattened into the single filter of the statement
  have hflat : {c ∈ {c ∈ μ.cells | c.1 < i + 1} | c.2 = j + 1} =
      {c ∈ μ.cells | c.2 = j + 1 ∧ c.1 ≤ i} := by
    simp [Finset.filter_filter, and_comm]
  have hcard := YoungDiagram.card_filter_fst_lt_filter_snd_eq μ (i + 1) (j + 1)
  rw [hflat] at hcard
  omega

/-- **A Garnir set is one bigger than the column it straddles.**  Column `j` contributes its cells
from row `i` down and column `j + 1` its cells from row `i` up, and `(i, j + 1) ∈ μ` makes both
counts available. -/
theorem card_garnirSet (t : YoungTableau μ) {i j : ℕ} (h : (i, j + 1) ∈ μ) :
    (garnirSet t i j).card = μ.colLen j + 1 := by
  classical
  have hij : (i, j) ∈ μ := μ.up_left_mem (le_refl i) (Nat.le_succ j) h
  have hi : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
  have hinj : Function.Injective fun k : Fin μ.card => (rowIndex t k, colIndex t k) :=
    rowIndex_colIndex_injective t
  have hcard := Finset.card_image_of_injective (garnirSet t i j) hinj
  rw [image_rowIndex_colIndex_garnirSet] at hcard
  have hdisj :
      Disjoint {c ∈ μ.cells | c.2 = j ∧ i ≤ c.1} {c ∈ μ.cells | c.2 = j + 1 ∧ c.1 ≤ i} := by
    rw [Finset.disjoint_left]
    rintro c h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    omega
  rw [← hcard, Finset.filter_or, Finset.card_union_of_disjoint hdisj, card_filter_cells_col,
    card_filter_cells_col_succ h]
  omega

/-- **The Garnir relation at a Garnir set.**  If `(i, j + 1)` is a cell of `μ`, the antisymmetrizer
of the Garnir set of `t` at `(i, j)` annihilates the polytabloid of `t`. -/
theorem asAlgebraHom_antisymmetrizerOn_garnirSet_polytabloid_eq_zero (t : YoungTableau μ) {i j : ℕ}
    (h : (i, j + 1) ∈ μ) :
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom
        (antisymmetrizerOn R (garnirSet t i j)) (polytabloid (R := R) t) = 0 :=
  asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero t
    (fun _ hk => colLen_colIndex_le_colLen_of_mem_garnirSet hk)
    (by rw [card_garnirSet t h]; exact Nat.lt_succ_self _)

/-! ## The left half of a Garnir set -/

/-- A permutation fixing everything outside `X` maps `X` to itself: were `σ k` outside `X` for
some `k` of `X`, it would be fixed, forcing `σ k = k`. -/
private theorem apply_mem_of_forall_notMem {α : Type*} {X : Finset α} {σ : Equiv.Perm α}
    (hσ : ∀ k ∉ X, σ k = k) {k : α} (hk : k ∈ X) : σ k ∈ X := by
  by_contra h
  have h' : σ k = k := σ.injective (hσ (σ k) h)
  rw [h'] at h
  exact h hk

/-- The **left half of a Garnir set**: the labels of `t` lying in column `j` from row `i`
downwards.  The Garnir set of `t` at `(i, j)` is this set together with the labels in column
`j + 1` from row `i` upwards, and the permutations of the Garnir set that preserve the columns of
`t` are exactly those preserving this half
(`TauCeti.YoungTableau.mem_colSubgroup_iff_image_garnirSetLeft_eq`). -/
def garnirSetLeft (t : YoungTableau μ) (i j : ℕ) : Finset (Fin μ.card) :=
  {k | colIndex t k = j ∧ i ≤ rowIndex t k}

@[simp]
theorem mem_garnirSetLeft {t : YoungTableau μ} {i j : ℕ} {k : Fin μ.card} :
    k ∈ garnirSetLeft t i j ↔ colIndex t k = j ∧ i ≤ rowIndex t k := by
  simp [garnirSetLeft]

/-- The left half of a Garnir set is part of it, being the first of the two cases of its
definition. -/
theorem garnirSetLeft_subset_garnirSet (t : YoungTableau μ) (i j : ℕ) :
    garnirSetLeft t i j ⊆ garnirSet t i j := fun _ hk =>
  mem_garnirSet.mpr (Or.inl (mem_garnirSetLeft.mp hk))

/-- A label of a Garnir set outside its left half lies in column `j + 1`, the two halves being the
two cases of the definition of the Garnir set. -/
theorem colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft {t : YoungTableau μ} {i j : ℕ}
    {k : Fin μ.card} (hk : k ∈ garnirSet t i j) (hk' : k ∉ garnirSetLeft t i j) :
    colIndex t k = j + 1 := by
  rcases mem_garnirSet.mp hk with h | h
  · exact absurd (mem_garnirSetLeft.mpr h) hk'
  · exact h.1

/-- **The internal permutations of a Garnir set are those preserving its left half.**  A
permutation supported in the Garnir set of `t` at `(i, j)` preserves the columns of `t` exactly
when it maps the column-`j` half of that set onto itself; it then automatically preserves the
column-`(j + 1)` half as well, so the internal permutations are the product of the two symmetric
groups on the halves. -/
theorem mem_colSubgroup_iff_image_garnirSetLeft_eq {t : YoungTableau μ} {i j : ℕ}
    {σ : Equiv.Perm (Fin μ.card)} (hσ : ∀ k ∉ garnirSet t i j, σ k = k) :
    σ ∈ colSubgroup t ↔ (garnirSetLeft t i j).image σ = garnirSetLeft t i j := by
  constructor
  · intro hcol
    refine Finset.eq_of_subset_of_card_le ?_
      (le_of_eq (Finset.card_image_of_injective _ σ.injective).symm)
    intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    have hmem : σ l ∈ garnirSet t i j :=
      apply_mem_of_forall_notMem hσ (garnirSetLeft_subset_garnirSet t i j hl)
    have hcolσ : colIndex t (σ l) = j := by
      rw [mem_colSubgroup.mp hcol l]
      exact (mem_garnirSetLeft.mp hl).1
    rcases mem_garnirSet.mp hmem with ⟨-, hrow⟩ | ⟨hc, -⟩
    · exact mem_garnirSetLeft.mpr ⟨hcolσ, hrow⟩
    · exact absurd hc (by omega)
  · intro himg
    rw [mem_colSubgroup]
    intro k
    by_cases hk : k ∈ garnirSet t i j
    · by_cases hkl : k ∈ garnirSetLeft t i j
      · have hmem : σ k ∈ garnirSetLeft t i j := himg ▸ Finset.mem_image_of_mem σ hkl
        rw [(mem_garnirSetLeft.mp hmem).1, (mem_garnirSetLeft.mp hkl).1]
      · have hnot : σ k ∉ garnirSetLeft t i j := by
          intro h
          rw [← himg] at h
          obtain ⟨l, hl, hlk⟩ := Finset.mem_image.mp h
          exact hkl (σ.injective hlk ▸ hl)
        rw [colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft
            (apply_mem_of_forall_notMem hσ hk) hnot,
          colIndex_eq_of_mem_garnirSet_of_notMem_garnirSetLeft hk hkl]
    · rw [hσ k hk]

/-! ## The integral shuffle relation -/

/-- The Garnir shuffles on `X`: left cosets `gH` in the group of permutations supported on `X`,
where `H` consists of the supported permutations preserving the columns of `t`. -/
abbrev GarnirShuffle (t : YoungTableau μ) (X : Finset (Fin μ.card)) : Type :=
  let G := fixingSubgroup (Equiv.Perm (Fin μ.card)) (X : Set (Fin μ.card))ᶜ
  G ⧸ (colSubgroup t).subgroupOf G

/-- The signed polytabloid of a shuffle. `garnirShuffleTerm_mk` computes it using any
representative of the coset. -/
noncomputable def garnirShuffleTerm (t : YoungTableau μ) (X : Finset (Fin μ.card))
    (q : GarnirShuffle t X) : (permutationModule (R := R) (shapePartition μ)).V :=
  ((Equiv.Perm.sign q.out.val : ℤ) : R) • polytabloid (R := R) (relabel q.out.val t)

/-- Every representative `g` of a shuffle contributes `sgn(g) e_{gt}`. In particular, the
identity coset contributes `e_t`, regardless of its chosen representative. -/
@[simp]
theorem garnirShuffleTerm_mk (t : YoungTableau μ) (X : Finset (Fin μ.card))
    (g : fixingSubgroup (Equiv.Perm (Fin μ.card)) (X : Set (Fin μ.card))ᶜ) :
    garnirShuffleTerm (R := R) t X (QuotientGroup.mk g) =
      ((Equiv.Perm.sign g.val : ℤ) : R) • polytabloid (R := R) (relabel g.val t) := by
  obtain ⟨h, hout⟩ := QuotientGroup.mk_out_eq_mul ((colSubgroup t).subgroupOf _) g
  have hcol : h.val.val ∈ colSubgroup t := Subgroup.mem_subgroupOf.mp h.property
  rw [garnirShuffleTerm, hout, Subgroup.coe_mul, ← relabel_relabel]
  simp only [map_mul, Units.val_mul, Int.cast_mul, mul_smul]
  rw [polytabloid_relabel g.val (relabel h.val.val t),
    ← map_smul ((permutationModule (R := R) (shapePartition μ)).ρ g.val),
    sign_smul_polytabloid_relabel_of_mem_colSubgroup hcol, polytabloid_relabel]

/-- Over any commutative ring the full antisymmetrizer counts each shuffle once for every
internal permutation. The multiplicity acts as a natural scalar and need not be invertible. -/
theorem asAlgebraHom_antisymmetrizerOn_polytabloid_eq_card_nsmul_sum_garnirShuffleTerm
    (t : YoungTableau μ) (X : Finset (Fin μ.card)) [Fintype (GarnirShuffle t X)] :
    let G := fixingSubgroup (Equiv.Perm (Fin μ.card)) (X : Set (Fin μ.card))ᶜ
    (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom (antisymmetrizerOn R X)
        (polytabloid (R := R) t) =
      Nat.card ((colSubgroup t).subgroupOf G) • ∑ q, garnirShuffleTerm (R := R) t X q := by
  classical
  intro G
  let H := (colSubgroup t).subgroupOf G
  calc
    _ = ∑ g : G, garnirShuffleTerm (R := R) t X (QuotientGroup.mk g) := by
      rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply]
      -- The character sum can use a different enumeration of the same supported permutations.
      refine Finset.sum_congr (by ext; simp) fun g _ => ?_
      simp only [garnirShuffleTerm_mk, MonoidHom.coe_comp, Function.comp_apply,
        Units.coeHom_apply, coe_signLinearCharacter_apply, polytabloid_relabel]
    _ = _ := by
      -- Identify `G` with `G ⧸ ⊥` to use the multiplicity formula for `G ⧸ ⊥ → G ⧸ H`.
      rw [← H.relIndex_bot_left, ← Subgroup.sum_comp_quotientMapOfLE (bot_le : ⊥ ≤ H)]
      refine Fintype.sum_bijective _ (QuotientGroup.quotientBot (G := G)).symm.bijective _ _
        fun g => ?_
      rw [QuotientGroup.quotientBot_symm_apply, Subgroup.quotientMapOfLE_apply_mk]

/-- **The unscaled Garnir relation.** If `X` has more labels than the rows available to them,
the signed sum over the shuffles vanishes over any commutative ring. The subgroup order is
cancelled only in the integral tabloid module, before mapping its coefficients into `R`. -/
theorem sum_garnirShuffleTerm_eq_zero (t : YoungTableau μ) {X : Finset (Fin μ.card)} {r : ℕ}
    (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    [Fintype (GarnirShuffle t X)] :
    ∑ q, garnirShuffleTerm (R := R) t X q = 0 := by
  let G := fixingSubgroup (Equiv.Perm (Fin μ.card)) (X : Set (Fin μ.card))ᶜ
  have h := asAlgebraHom_antisymmetrizerOn_polytabloid_eq_zero (R := ℤ) t hX hcard
  rw [asAlgebraHom_antisymmetrizerOn_polytabloid_eq_card_nsmul_sum_garnirShuffleTerm] at h
  have hℤ := (nsmul_eq_zero_iff_right (Nat.card_pos (α := (colSubgroup t).subgroupOf G)).ne').mp h
  have hmap (q : GarnirShuffle t X) :
      monoidAlgebraScalarMap ℤ R _ (garnirShuffleTerm (R := ℤ) t X q) =
        garnirShuffleTerm (R := R) t X q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [garnirShuffleTerm_mk, Int.cast_smul_eq_zsmul, map_zsmul,
        monoidAlgebraScalarMap_polytabloid]
  simpa only [map_sum, hmap, map_zero] using congrArg (monoidAlgebraScalarMap ℤ R _) hℤ

/-- If `X` has more labels than the rows available to them, the identity coset contributes
`e_t` once, so `e_t` is the negative sum of the remaining signed shuffle terms. -/
theorem polytabloid_eq_neg_sum_garnirShuffleTerm (t : YoungTableau μ) {X : Finset (Fin μ.card)}
    {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card)
    [Fintype (GarnirShuffle t X)] [DecidableEq (GarnirShuffle t X)] :
    polytabloid (R := R) t =
      -∑ q ∈ Finset.univ.erase (QuotientGroup.mk 1 : GarnirShuffle t X),
        garnirShuffleTerm (R := R) t X q := by
  have hsum := sum_garnirShuffleTerm_eq_zero (R := R) t hX hcard
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_univ (QuotientGroup.mk 1 : GarnirShuffle t X))] at hsum
  simpa only [garnirShuffleTerm_mk, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one,
    relabel_one, one_smul] using (eq_neg_of_add_eq_zero_left hsum)

/-! ## The straightening step -/

/-- **The straightening step, in the abstract.**  Under the hypotheses of the Garnir relation, the
polytabloid of `t` lies in the span of the polytabloids of the relabelings `σt` for the
permutations `σ` that are supported in `X` and do **not** preserve the columns of `t`. -/
theorem polytabloid_mem_span_polytabloid_relabel (t : YoungTableau μ) {X : Finset (Fin μ.card)}
    {r : ℕ} (hX : ∀ k ∈ X, μ.colLen (colIndex t k) ≤ r) (hcard : r < X.card) :
    polytabloid (R := R) t ∈ Submodule.span R
      ((fun σ => polytabloid (R := R) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ X, σ k = k) ∧ σ ∉ colSubgroup t}) := by
  classical
  let := Fintype.ofFinite (GarnirShuffle t X)
  rw [polytabloid_eq_neg_sum_garnirShuffleTerm (R := R) t hX hcard]
  refine neg_mem (Submodule.sum_mem _ fun q hq => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hfix : ∀ k ∉ X, g.val k = k := by
    simpa only [Set.mem_compl_iff, Finset.mem_coe, Equiv.Perm.smul_def] using
      (mem_fixingSubgroup_iff _).mp g.property
  have hcol : g.val ∉ colSubgroup t := fun h =>
    (Finset.mem_erase.mp hq).1 (QuotientGroup.mk_eq_one_iff.mpr (Subgroup.mem_subgroupOf.mpr h))
  rw [garnirShuffleTerm_mk]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g.val, ⟨hfix, hcol⟩, rfl⟩)

/-- **The straightening step.**  As soon as `(i, j + 1)` is a cell of `μ`, the polytabloid of `t`
lies in the span of the polytabloids of the relabelings `σt` by the permutations `σ` that
are supported in the Garnir set of `t` at `(i, j)` and move a label between its two halves, that
is between columns `j` and `j + 1`.

The relation needs no ordering hypothesis. Straightening uses it once the columns increase,
at an adjacent row descent from `(i, j)` to `(i, j + 1)`. Then every such exchange strictly
decreases the word of column indices read in increasing order of labels. -/
theorem polytabloid_mem_span_polytabloid_relabel_garnirSet (t : YoungTableau μ) {i j : ℕ}
    (h : (i, j + 1) ∈ μ) :
    polytabloid (R := R) t ∈ Submodule.span R
      ((fun σ => polytabloid (R := R) (relabel σ t)) ''
        {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
          (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j}) := by
  have hindex : {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
        σ ∉ colSubgroup t} =
      {σ : Equiv.Perm (Fin μ.card) | (∀ k ∉ garnirSet t i j, σ k = k) ∧
        (garnirSetLeft t i j).image σ ≠ garnirSetLeft t i j} := by
    ext σ
    exact and_congr_right fun hσ => not_congr (mem_colSubgroup_iff_image_garnirSetLeft_eq hσ)
  rw [← hindex]
  exact polytabloid_mem_span_polytabloid_relabel (R := R) t
    (fun _ hk => colLen_colIndex_le_colLen_of_mem_garnirSet hk)
    (by rw [card_garnirSet t h]; exact Nat.lt_succ_self _)

end YoungTableau

end TauCeti

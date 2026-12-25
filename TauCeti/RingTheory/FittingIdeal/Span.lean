/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Prod

/-!
# Minors ideals and generating families

Let `F` be a module over a commutative ring `R`. This file relates the ideals of minors
`Submodule.minorsIdeal` to explicit generating families:

* Adjoining a finite family of `m` generators to a submodule `N` shifts its minors ideals by at
  most `m`: `(N ⊔ span R (range v)).minorsIdeal (p + Nat.card ι) ≤ N.minorsIdeal p`
  (`Submodule.minorsIdeal_sup_span_range_add_le`), proved directly from
  `Submodule.minorsIdeal_prod_top` and `Submodule.minorsIdeal_map_le` via the surjection
  `N × (ι → R) → N ⊔ span R (range v)`. Specializing to a single generator gives
  `(N ⊔ R ∙ x).minorsIdeal (p + 1) ≤ N.minorsIdeal p`
  (`Submodule.minorsIdeal_sup_span_singleton_succ_le`).
* Taking `N = ⊥` shows that if a submodule is contained in the span of fewer than `p` vectors, its
  `p × p` minors ideal vanishes (`Submodule.minorsIdeal_span_range_eq_bot_of_lt`,
  `Submodule.minorsIdeal_eq_bot_of_le_span_range`).
* The `p × p` minors of `N ⊔ I • F` lie in `∑_{j ≤ p} I ^ j · (minors of N of size p - j)`: a
  determinant whose `j` rows outside `N` are multiples `a • x` with `a ∈ I` is the product of
  those `j` elements of `I` and a determinant with `p - j` rows in `N`
  (`Submodule.minorsIdeal_sup_smul_top_le_iSup`).
* Adjoining a generator `x` costs a factor from the colon ideal `N : x`, without shift:
  `N.colon {x} * (N ⊔ R ∙ x).minorsIdeal p ≤ N.minorsIdeal p`
  (`Submodule.colon_mul_minorsIdeal_sup_span_singleton_le`), and generators adjoined one at a
  time cost the product of the successive colon ideals
  (`Submodule.prod_colon_mul_minorsIdeal_sup_span_image_le`).

These span-cardinality and single-generator shift bounds control `Module.Grassmannian.rankLocus` on
bounded-rank quotients and across flag steps, enabling the full-flag reduction of Schubert rank
ideals to their jump conditions (`Module.Grassmannian.iSup_rankLocus_flag_succ_eq`).

## Main results

* `Submodule.minorsIdeal_sup_span_range_add_le`: adjoining a finite family of `m` generators shifts
  the minors ideals by at most `m`.
* `Submodule.minorsIdeal_sup_span_singleton_succ_le`: adjoining one generator shifts the minors
  ideals by at most one.
* `Submodule.colon_mul_minorsIdeal_sup_span_singleton_le`: the colon ideal `N : x` multiplies the
  minors of `N ⊔ R ∙ x` into those of `N`.
* `Submodule.prod_colon_mul_minorsIdeal_sup_span_image_le`: adjoining generators `w j` one at a
  time along a linear order, the product of the successive colon ideals multiplies the minors of
  the result into those of `N`.
* `Submodule.minorsIdeal_span_range_eq_bot_of_lt`: the `p × p` minors ideal of the span of fewer
  than `p` vectors vanishes.
* `Submodule.minorsIdeal_eq_bot_of_le_span_range`: the `p × p` minors ideal of a submodule
  contained in the span of fewer than `p` vectors vanishes.
* `Submodule.minorsIdeal_top_eq_bot_of_finrank_lt`: the `k × k` minors of a finite free module of
  rank less than `k` vanish.
* `Submodule.minorsIdeal_sup_smul_top_le`: adjoining `I • F` to `N` adds at most `I` to its
  minors ideals.
* `Submodule.minorsIdeal_sup_smul_top_le_iSup`: the `p × p` minors of `N ⊔ I • F` lie in
  `⨆ j ≤ p, I ^ j * N.minorsIdeal (p - j)`.

## References

* [Stacks Project, Tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6)

## Provenance

`Submodule.minorsIdeal_sup_smul_top_le` follows `New.Selmer.fittingIdeal.sup_smul_top_le` in
grh-lean (https://github.com/lsernau/grh-lean, at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Algebra/FittingIdealsAndLengths.lean`, stated here for the minors ideals of any
size of a submodule of an arbitrary module instead of the zeroth Fitting ideal of `R^ι ⧸ N`.
-/

public section

open Module

namespace Submodule

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]

/-- Adjoining a finite family `v : ι → F` of generators to a submodule `N` shifts its minors ideals
by at most `Nat.card ι`. -/
theorem minorsIdeal_sup_span_range_add_le {ι : Type*} [Finite ι] (N : Submodule R F) (v : ι → F)
    (p : ℕ) :
    (N ⊔ Submodule.span R (Set.range v)).minorsIdeal (p + Nat.card ι) ≤ N.minorsIdeal p := by
  nontriviality R
  cases nonempty_fintype ι
  have hmap : (N.prod (⊤ : Submodule R (ι → R))).map
      (LinearMap.id.coprod (Fintype.linearCombination R v)) =
      N ⊔ Submodule.span R (Set.range v) := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_top,
      Fintype.range_linearCombination]
  rw [← hmap, Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card R]
  exact (Submodule.minorsIdeal_map_le _ _ _).trans_eq (Submodule.minorsIdeal_prod_top N p)

/-- Adjoining a single generator `x` to a submodule `N` shifts its minors ideals by at most one:
every `(p + 1) × (p + 1)` minor of `N ⊔ R ∙ x` lies in `N.minorsIdeal p`. -/
theorem minorsIdeal_sup_span_singleton_succ_le (N : Submodule R F) (x : F) (p : ℕ) :
    (N ⊔ R ∙ x).minorsIdeal (p + 1) ≤ N.minorsIdeal p := by
  simpa [Set.range_const] using minorsIdeal_sup_span_range_add_le N (fun _ : Unit ↦ x) p

/-- The `p × p` minors ideal of the span of fewer than `p` vectors vanishes. -/
theorem minorsIdeal_span_range_eq_bot_of_lt {ι : Type*} [Finite ι] {p : ℕ}
    (h : Nat.card ι < p) (v : ι → F) :
    (Submodule.span R (Set.range v)).minorsIdeal p = ⊥ := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt h)
  have hp : (q + 1) + Nat.card ι = p := by omega
  refine le_bot_iff.mp ?_
  calc (Submodule.span R (Set.range v)).minorsIdeal p
      = (⊥ ⊔ Submodule.span R (Set.range v)).minorsIdeal ((q + 1) + Nat.card ι) := by
          rw [bot_sup_eq, hp]
    _ ≤ (⊥ : Submodule R F).minorsIdeal (q + 1) := minorsIdeal_sup_span_range_add_le ⊥ v (q + 1)
    _ = ⊥ := minorsIdeal_bot q

/-- **Adjoining a multiple of the unit submodule.** Adding `I • F` to a submodule `N` adds at most
`I` to its minors ideals: each minor of `N ⊔ I • F` agrees modulo `I` with a minor of `N`. -/
theorem minorsIdeal_sup_smul_top_le (N : Submodule R F) (I : Ideal R) (p : ℕ) :
    (N ⊔ I • (⊤ : Submodule R F)).minorsIdeal p ≤ N.minorsIdeal p ⊔ I := by
  refine minorsIdeal_le_iff.2 fun f v hv ↦ ?_
  choose n hn m hm hnm using fun i ↦ mem_sup.1 (hv i)
  have hfm (i j : Fin p) : f j (m i) ∈ I :=
    smul_induction_on (p := fun x ↦ f j x ∈ I) (hm i)
      (fun r hr x _ ↦ by simpa using I.mul_mem_right (f j x) hr)
      fun x y hx hy ↦ by simpa using add_mem hx hy
  -- Modulo `I` the two matrices agree entrywise.
  have hdet : (Matrix.of fun i j ↦ f j (v i)).det - (Matrix.of fun i j ↦ f j (n i)).det ∈ I := by
    rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    simp [← hnm, Ideal.Quotient.eq_zero_iff_mem.2 (hfm i j)]
  simpa using add_mem_sup (det_mem_minorsIdeal f hn) hdet

/-- **Minors of `N ⊔ I • F`.** Every `p × p` minor of `N ⊔ I • F` lies in
`⨆ j ≤ p, I ^ j * N.minorsIdeal (p - j)`. This refines `Submodule.minorsIdeal_sup_smul_top_le`. -/
theorem minorsIdeal_sup_smul_top_le_iSup (N : Submodule R F) (I : Ideal R) (p : ℕ) :
    (N ⊔ I • (⊤ : Submodule R F)).minorsIdeal p ≤ ⨆ j ≤ p, I ^ j * N.minorsIdeal (p - j) := by
  classical
  set s : Set F := (N : Set F) ∪ {y | ∃ a ∈ I, ∃ x : F, a • x = y}
  have hs : N ⊔ I • (⊤ : Submodule R F) ≤ span R s :=
    sup_le (subset_span.trans (span_mono Set.subset_union_left)) <|
      smul_le.2 fun a ha x _ ↦ subset_span (Set.mem_union_right _ ⟨a, ha, x, rfl⟩)
  refine minorsIdeal_le_iff.2 fun f v hv ↦
    TauCeti.det_mem_of_mem_span f (fun i ↦ hs (hv i)) fun w hw ↦ ?_
  -- Each row `w i` outside `N` is `a i • x i` with `a i ∈ I`.
  choose! a ha x hx using fun i (hi : w i ∉ N) ↦ (hw i).resolve_left hi
  set S : Finset (Fin p) := Finset.univ.filter fun i ↦ w i ∉ N
  set c : Fin p → R := fun i ↦ if w i ∉ N then a i else 1
  set u : Fin p → F := fun i ↦ if w i ∉ N then x i else w i
  have hcu (i : Fin p) : w i = c i • u i := by
    by_cases hi : w i ∈ N <;> simp [c, u, hi, hx]
  have hdet : (Matrix.of fun i j ↦ f j (w i)).det =
      (∏ i, c i) * (Matrix.of fun i j ↦ f j (u i)).det := by
    rw [← Matrix.det_mul_column]
    simp only [hcu, map_smul, smul_eq_mul, Matrix.of_apply]
  -- The scalars outside `N` contribute an element of `I ^ #S`.
  have hc : ∏ i, c i ∈ I ^ S.card := by
    rw [← Finset.prod_filter, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi ↦ ha i (Finset.mem_filter.1 hi).2
  -- The remaining determinant has all rows but `#S` in `N`.
  have hu : (Matrix.of fun i j ↦ f j (u i)).det ∈ N.minorsIdeal (p - S.card) := by
    have hle := minorsIdeal_sup_span_range_add_le N (fun i : S ↦ x i) (p - S.card)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      Nat.sub_add_cancel (S.card_le_univ.trans_eq (Fintype.card_fin p))] at hle
    refine hle (det_mem_minorsIdeal f fun i ↦ ?_)
    by_cases hi : w i ∈ N
    · simpa [u, hi] using mem_sup_left hi
    · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      simpa [u, hi] using mem_sup_right (subset_span (Set.mem_range_self (⟨i, hiS⟩ : S)))
  rw [hdet]
  exact (le_iSup₂ (f := fun j (_ : j ≤ p) ↦ I ^ j * N.minorsIdeal (p - j)) S.card
    (S.card_le_univ.trans_eq (Fintype.card_fin p))) (Ideal.mul_mem_mul hc hu)

/-- If a submodule `N` is contained in the span of fewer than `p` vectors, its `p × p` minors ideal
vanishes. -/
theorem minorsIdeal_eq_bot_of_le_span_range {ι : Type*} [Finite ι] {N : Submodule R F} {p : ℕ}
    {v : ι → F} (hN : N ≤ Submodule.span R (Set.range v)) (hp : Nat.card ι < p) :
    N.minorsIdeal p = ⊥ :=
  le_bot_iff.mp <| (minorsIdeal_mono hN p).trans_eq (minorsIdeal_span_range_eq_bot_of_lt hp v)

/-- The `k × k` minors of a finite free module of rank less than `k` vanish. -/
theorem minorsIdeal_top_eq_bot_of_finrank_lt [Module.Free R F] [Module.Finite R F] {k : ℕ}
    (h : finrank R F < k) : (⊤ : Submodule R F).minorsIdeal k = ⊥ := by
  nontriviality R
  let b := Module.finBasis R F
  exact minorsIdeal_eq_bot_of_le_span_range (v := b) (b.span_eq ▸ le_rfl) (by simpa using h)

/-- A determinant `det (f j (w i))` whose rows lie in `N` except for rows equal to `x` lies in the
colon ideal `N.minorsIdeal p : a` as soon as `a • x ∈ N`. -/
private theorem det_mem_colon_of_mem_insert {N : Submodule R F} {x : F} {a : R} (hax : a • x ∈ N)
    {p : ℕ} (f : Fin p → Module.Dual R F) {w : Fin p → F} (hw : ∀ i, w i ∈ insert x (N : Set F)) :
    (Matrix.of fun i j ↦ f j (w i)).det ∈ (N.minorsIdeal p).colon {a} := by
  rw [mem_colon_singleton, smul_eq_mul, mul_comm]
  by_cases hx : ∃ i₀, w i₀ = x
  · obtain ⟨i₀, hi₀⟩ := hx
    by_cases h' : ∃ i, i ≠ i₀ ∧ w i = x
    · -- Two rows equal to `x` make the determinant vanish.
      obtain ⟨i, hi, hwi⟩ := h'
      rw [Matrix.det_zero_of_row_eq hi (by ext j; simp [hwi, hi₀]), mul_zero]
      exact zero_mem _
    · -- Multiplying the row `x` by `a` gives a matrix with all its rows in `N`.
      push Not at h'
      set M := Matrix.of fun i j ↦ f j (w i)
      have hrow : (Matrix.of fun i j ↦ f j (Function.update w i₀ (a • x) i)) =
          M.updateRow i₀ (a • M i₀) := by
        ext i j
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [M, hi₀]
        · simp [M, hi]
      rw [← Matrix.updateRow_eq_self M i₀, ← Matrix.det_updateRow_smul, ← hrow]
      refine det_mem_minorsIdeal f fun i ↦ ?_
      rcases eq_or_ne i i₀ with rfl | hi
      · simpa using hax
      · simpa [hi] using (hw i).resolve_left (h' i hi)
  · -- All rows lie in `N`.
    push Not at hx
    exact Ideal.mul_mem_left _ _ (det_mem_minorsIdeal f fun i ↦ (hw i).resolve_left (hx i))

/-- **Adjoining one generator.** The colon ideal `N : x` multiplies the minors of `N ⊔ R ∙ x` into
those of `N`. -/
theorem colon_mul_minorsIdeal_sup_span_singleton_le (N : Submodule R F) (x : F) (p : ℕ) :
    N.colon {x} * (N ⊔ R ∙ x).minorsIdeal p ≤ N.minorsIdeal p := by
  -- By multilinearity, a minor of `N ⊔ R ∙ x` is a combination of minors whose rows lie in `N` or
  -- equal `x`; two rows equal to `x` give a vanishing determinant, and an element of `N : x`
  -- turns a single such row into a row of `N`.
  refine Submodule.mul_le.2 fun a ha d hd ↦ ?_
  suffices h : (N ⊔ R ∙ x).minorsIdeal p ≤ (N.minorsIdeal p).colon {a} by
    simpa [smul_eq_mul, mul_comm] using mem_colon_singleton.1 (h hd)
  have hspan : N ⊔ R ∙ x = span R (insert x (N : Set F)) := by
    rw [span_insert, span_eq, sup_comm]
  exact minorsIdeal_le_iff.2 fun f v hv ↦ TauCeti.det_mem_of_mem_span f (fun i ↦ hspan ▸ hv i)
    fun _ hw ↦ det_mem_colon_of_mem_insert (mem_colon_singleton.1 ha) f hw

/-- **Adjoining generators in a triangle.** Let `I` be a finite subset of a linear order and `w` a
family of vectors. Adjoin the `w j`, `j ∈ I`, to `N` one at a time in increasing order of `j`: the
product over `j ∈ I` of the colon ideals at `w j` of the submodules reached before `w j` multiplies
the minors of `N ⊔ span R (w '' I)` into those of `N`. -/
theorem prod_colon_mul_minorsIdeal_sup_span_image_le {J : Type*} [LinearOrder J]
    (N : Submodule R F) (w : J → F) (I : Finset J) (p : ℕ) :
    (∏ j ∈ I, (N ⊔ span R (w '' {i | i ∈ I ∧ i < j})).colon {w j}) *
        (N ⊔ span R (w '' I)).minorsIdeal p ≤ N.minorsIdeal p := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert a s has ih =>
    have ha : a ∉ s := fun h ↦ lt_irrefl a (has a h)
    have hlt_a : {i | i ∈ insert a s ∧ i < a} = (s : Set J) := by
      ext i
      simp only [Finset.mem_insert, Set.mem_ofPred_eq, Finset.mem_coe]
      exact ⟨fun ⟨h, hi⟩ ↦ h.resolve_left (ne_of_lt hi), fun h ↦ ⟨Or.inr h, has i h⟩⟩
    have hlt (j : J) (hj : j ∈ s) : {i | i ∈ insert a s ∧ i < j} = {i | i ∈ s ∧ i < j} := by
      ext i
      simp only [Finset.mem_insert, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h, hi⟩ ↦ ⟨h.resolve_left ?_, hi⟩, fun ⟨h, hi⟩ ↦ ⟨Or.inr h, hi⟩⟩
      rintro rfl
      exact lt_asymm hi (has j hj)
    have hsup : N ⊔ span R (w '' ↑(insert a s)) = (N ⊔ span R (w '' s)) ⊔ R ∙ w a := by
      rw [Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm (R ∙ w a), sup_assoc]
    rw [Finset.prod_insert ha, hlt_a, Finset.prod_congr rfl fun j hj ↦ by rw [hlt j hj], hsup,
      mul_comm ((N ⊔ span R (w '' s)).colon {w a}), mul_assoc]
    exact (Ideal.mul_mono_right (colon_mul_minorsIdeal_sup_span_singleton_le _ _ p)).trans ih

end Submodule

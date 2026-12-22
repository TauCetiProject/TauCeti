/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Colouring bounds for sums in `ℝ≥0∞`

If the index set of a sum of weights in `ℝ≥0∞` is coloured with at most `N` colours, and the
weight of each colour class is at most `x`, then the total weight is at most `N * x`. Typically the
colour classes are not known individually; one knows instead that elements of one colour are
related, and bounds the weight of every set of pairwise related elements. A useful colouring is by
residue classes: if `f a` is a vector of `#ι` elements of `K'` and elements with the same residues
modulo `K` are related, then `[K' : K ⊓ K'] ^ #ι` colours suffice.

## Main results

* `ENNReal.tsum_le_mul_of_encard_range_le`: the bound for a colouring `f` with at most `N` colours.
* `ENNReal.tsum_le_mul_of_encard_range_le_of_rel`: the same, when every set of pairwise related
  elements has weight at most `x` and elements of one colour are related.
* `ENNReal.tsum_le_relIndex_pow_mul`: colouring by residue classes modulo an additive subgroup of
  finite relative index.

## References

`ENNReal.tsum_le_mul_of_encard_range_le_of_rel` and `ENNReal.tsum_le_relIndex_pow_mul` are adapted
from `New.Filling.tsum_le_of_encard_range_le` and `New.Filling.tsum_le_relIndex_pow_mul` in
`src/New/Spanning/Unfolding/ReducedPoints.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the sums
run over a type instead of a set, and the number of colours is a natural number cast to `ℝ≥0∞`.
-/

public section

open Set

namespace ENNReal

variable {α β : Type*} {w : α → ℝ≥0∞} {N x : ℝ≥0∞}

/-- **Colouring bound.** If `f` takes at most `N` values and the weights `w` over each fibre of `f`
sum to at most `x`, then all the weights sum to at most `N * x`. -/
theorem tsum_le_mul_of_encard_range_le (f : α → β) (h_colours : ((range f).encard : ℝ≥0∞) ≤ N)
    (h_fibre : ∀ b ∈ range f, ∑' a : f ⁻¹' {b}, w a ≤ x) :
    ∑' a, w a ≤ N * x := by
  have h_class (b : range f) : ∑' a : rangeFactorization f ⁻¹' {b}, w a ≤ x := by
    have h_eq : rangeFactorization f ⁻¹' {b} = f ⁻¹' {b.val} := by
      ext a
      simp [rangeFactorization, Subtype.ext_iff]
    rw [h_eq]
    exact h_fibre b b.property
  calc
    ∑' a, w a = ∑' (b : range f) (a : rangeFactorization f ⁻¹' {b}), w a :=
      (tsum_fiberwise w _).symm
    _ ≤ ∑' _ : range f, x := tsum_le_tsum h_class
    _ ≤ N * x := by
      rw [tsum_set_const]
      exact mul_le_mul' h_colours le_rfl

/-- **Colouring bound for a relation.** Colour the elements of `A` by `f` with at most `N`
colours so that elements of one colour are `R`-related. If every nonempty set of pairwise
`R`-related elements of `A` has weight at most `x`, then `A` has weight at most `N * x`. -/
theorem tsum_le_mul_of_encard_range_le_of_rel {R : α → α → Prop} {A : Set α} (f : A → β)
    (h_colours : ((range f).encard : ℝ≥0∞) ≤ N) (h_rel : ∀ a b : A, f a = f b → R a b)
    (h_class : ∀ B ⊆ A, B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, R a b) → ∑' a : B, w a ≤ x) :
    ∑' a : A, w a ≤ N * x := by
  refine tsum_le_mul_of_encard_range_le f h_colours ?_
  rintro _ ⟨b, rfl⟩
  -- the fibre through `b` is a nonempty set of pairwise related elements
  rw [← tsum_image w Subtype.val_injective.injOn]
  refine h_class _ (Subtype.coe_image_subset A _) ⟨b, b, rfl, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
  exact h_rel a a' (ha.trans ha'.symm)

/-- **Colouring by residue classes.** Let `f a`, for `a ∈ A`, be a vector of elements of `K'`, and
let `K ⊓ K'` have finite index in `K'`. If every nonempty subset of `A` on which `f` is constant
modulo `K` has weight at most `x`, then `A` has weight at most `[K' : K ⊓ K'] ^ #ι * x`. -/
theorem tsum_le_relIndex_pow_mul {ι : Type*} [Fintype ι] [AddCommGroup β] {A : Set α}
    (f : α → ι → β) {K K' : AddSubgroup β} (h_index : K.relIndex K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i, f a i ∈ K')
    (h_class : ∀ B ⊆ A, B.Nonempty → (∀ a ∈ B, ∀ b ∈ B, ∀ i, f a i - f b i ∈ K) →
      ∑' a : B, w a ≤ x) :
    ∑' a : A, w a ≤ ((K.relIndex K' ^ Fintype.card ι : ℕ) : ℝ≥0∞) * x := by
  classical
  -- colour `a` by the classes of the `f a i` in `K' / (K ⊓ K')`
  let : Fintype (K' ⧸ K.addSubgroupOf K') := AddSubgroup.fintypeOfIndexNeZero h_index
  let colour (a : A) (i : ι) : K' ⧸ K.addSubgroupOf K' :=
    QuotientAddGroup.mk ⟨f a i, hf a a.property i⟩
  refine tsum_le_mul_of_encard_range_le_of_rel colour ?_ (fun a b hab i ↦ ?_) h_class
  · have h_card : (range colour).encard ≤ (Fintype.card (ι → K' ⧸ K.addSubgroupOf K') : ℕ∞) :=
      encard_le_card.trans_eq ENat.card_eq_coe_fintype_card
    have h_q : Fintype.card (ι → K' ⧸ K.addSubgroupOf K') = K.relIndex K' ^ Fintype.card ι := by
      rw [Fintype.card_fun, AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]
    rw [← h_q]
    simpa using ENat.toENNReal_le.2 h_card
  · simpa [colour, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf] using
      congrFun hab i

end ENNReal

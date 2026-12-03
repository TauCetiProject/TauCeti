/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fibre-cardinality upper bounds for `ℝ≥0∞`-valued infinite sums

Let `v : I → ℝ≥0∞` and `w : Y → ℝ≥0∞` be families of extended nonnegative reals. Grouping
`∑' i, v i` along a map `f : I → Y` (`tsum_fiberwise`) bounds each fibre by the weight `w y` times
the extended cardinality `(f ⁻¹' {y}).encard`:

* `ENNReal.tsum_le_tsum_mul_encard`: if `v i ≤ w (f i)` for every `i`, then
  `∑' i, v i ≤ ∑' y, w y * (f ⁻¹' {y}).encard`.
* `ENNReal.tsum_le_tsum_mul_of_map_encard_le`: with a fibre bound `(f ⁻¹' {y}).encard ≤ c y`,
  `∑' i, v i ≤ ∑' y, w y * c y`.
* `ENNReal.tsum_le_tsum_mul_of_rel_encard_le` and
  `ENNReal.tsum_le_tsum_mul_const_of_rel_encard_le`: for a covering relation `R : I → Y → Prop`
  with `∀ i, ∃ y, R i y ∧ v i ≤ w y` and fibre bound `{i | R i y}.encard ≤ c y` (respectively
  `≤ x`), `∑' i, v i ≤ ∑' y, w y * c y` (respectively `(∑' y, w y) * x`).
* `ENNReal.tsum_le_tsum_mul_sq_of_inj_mem_prod`: when an injective map `ι : I → P × P` lands each
  index `i` in a product `S y ×ˢ S y` with `v i ≤ w y` and `(S y).encard ≤ c y`, then
  `∑' i, v i ≤ ∑' y, w y * (c y) ^ 2`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/New/Spanning/RemainingTerms/Count.lean`:
`New.Filling.tsum_le_tsum_mul_of_encard_le` and the pair-over-lattice counting step of
`New.Filling.sum_pairDiscriminant_inv_le_tsum`, generalized to arbitrary universes, inequality
weight bounds `v i ≤ w y`, and variable fibre bounds `c : Y → ℝ≥0∞`.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {I Y : Type*} {v : I → ℝ≥0∞} {w : Y → ℝ≥0∞}

/-- **Fibre-cardinality bound along a map.** If `v i ≤ w (f i)` for every `i : I`, then
`∑' i, v i ≤ ∑' y, w y * (f ⁻¹' {y}).encard`. -/
theorem tsum_le_tsum_mul_encard (f : I → Y) (hvw : ∀ i : I, v i ≤ w (f i)) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
  calc
    ∑' i : I, v i = ∑' y : Y, ∑' i : f ⁻¹' {y}, v i := (tsum_fiberwise v f).symm
    _ ≤ ∑' y : Y, ∑' _ : f ⁻¹' {y}, w y :=
      tsum_le_tsum fun y ↦ tsum_le_tsum fun i ↦
        (hvw i.val).trans_eq
          (congrArg w (Set.mem_singleton_iff.mp (Set.mem_preimage.mp i.property)))
    _ = ∑' y : Y, w y * ((f ⁻¹' {y}).encard : ℝ≥0∞) := by
      congr 1; ext y; rw [ENNReal.tsum_set_const, mul_comm]

/-- If `v i ≤ w (f i)` for every `i` and each fibre `f ⁻¹' {y}` has cardinality at most `c y`, then
`∑' i, v i ≤ ∑' y, w y * c y`. -/
theorem tsum_le_tsum_mul_of_map_encard_le (f : I → Y) {c : Y → ℝ≥0∞}
    (hvw : ∀ i : I, v i ≤ w (f i)) (hc : ∀ y : Y, ((f ⁻¹' {y}).encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * c y :=
  (tsum_le_tsum_mul_encard f hvw).trans <|
    tsum_le_tsum fun y ↦ mul_le_mul' le_rfl (hc y)

/-- **Relation-covering fibre bound (variable fibre size).** If every `i : I` is related by `R` to
some `y : Y` with `v i ≤ w y`, and at most `c y` indices are related to each `y`, then
`∑' i, v i ≤ ∑' y, w y * c y`. -/
theorem tsum_le_tsum_mul_of_rel_encard_le (R : I → Y → Prop) {c : Y → ℝ≥0∞}
    (h_cover : ∀ i : I, ∃ y : Y, R i y ∧ v i ≤ w y)
    (h_fibre : ∀ y : Y, ({i : I | R i y}.encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * c y := by
  choose f hf hvw using h_cover
  refine tsum_le_tsum_mul_of_map_encard_le f hvw fun y ↦ ?_
  have hsub : f ⁻¹' {y} ⊆ {i : I | R i y} := fun i hi ↦
    (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hi)) ▸ hf i
  exact (ENat.toENNReal_mono (Set.encard_le_encard hsub)).trans (h_fibre y)

/-- **Relation-covering fibre bound (uniform fibre size).** If every `i : I` is related by `R` to
some `y : Y` with `v i ≤ w y`, and at most `x` indices are related to each `y`, then
`∑' i, v i ≤ (∑' y, w y) * x`. -/
theorem tsum_le_tsum_mul_const_of_rel_encard_le (R : I → Y → Prop) {x : ℝ≥0∞}
    (h_cover : ∀ i : I, ∃ y : Y, R i y ∧ v i ≤ w y)
    (h_fibre : ∀ y : Y, ({i : I | R i y}.encard : ℝ≥0∞) ≤ x) :
    ∑' i : I, v i ≤ (∑' y : Y, w y) * x := by
  simpa only [ENNReal.tsum_mul_right] using tsum_le_tsum_mul_of_rel_encard_le R h_cover h_fibre

/-- **Pair-over-set counting bound.** If `ι : I → P × P` is injective, every `i : I` has some
`y : Y` with `ι i ∈ S y ×ˢ S y` and `v i ≤ w y`, and `(S y).encard ≤ c y` for every `y`, then
`∑' i, v i ≤ ∑' y, w y * (c y) ^ 2`. -/
theorem tsum_le_tsum_mul_sq_of_inj_mem_prod {P : Type*} {ι : I → P × P}
    (hι : Function.Injective ι) (S : Y → Set P) {c : Y → ℝ≥0∞}
    (h_cover : ∀ i : I, ∃ y : Y, ι i ∈ S y ×ˢ S y ∧ v i ≤ w y)
    (h_card : ∀ y : Y, ((S y).encard : ℝ≥0∞) ≤ c y) :
    ∑' i : I, v i ≤ ∑' y : Y, w y * (c y) ^ 2 := by
  refine tsum_le_tsum_mul_of_rel_encard_le (fun i y ↦ ι i ∈ S y ×ˢ S y) h_cover fun y ↦ ?_
  calc
    ({i : I | ι i ∈ S y ×ˢ S y}.encard : ℝ≥0∞) ≤ ((S y ×ˢ S y).encard : ℝ≥0∞) := by
      apply ENat.toENNReal_mono
      rw [← hι.encard_image]
      exact Set.encard_le_encard (Set.image_preimage_subset ι (S y ×ˢ S y))
    _ = ((S y).encard : ℝ≥0∞) * ((S y).encard : ℝ≥0∞) := by
      rw [Set.encard_prod, ENat.toENNReal_mul]
    _ ≤ c y * c y := mul_le_mul' (h_card y) (h_card y)
    _ = (c y) ^ 2 := (sq (c y)).symm

end ENNReal

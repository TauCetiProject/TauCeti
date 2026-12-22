/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Cauchy–Schwarz inequality for the variation of a function

If the squared increments of a function `g` are bounded by the products of the increments of two
functions `f` and `h`, then so is the squared variation of `g`, by the Cauchy–Schwarz inequality
for finite sums. When `f` and `h` are real monotone functions, that is when
`d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for all `a ≤ b`, it follows that `g` has locally bounded
variation and that its cumulative variation satisfies the same bound as `g`. The bound also
transfers right-continuity from `f` and `h` to `g`.

## Main results

* `eVariationOn.sq_le_mul`: `eVariationOn g s ^ 2 ≤ eVariationOn f s * eVariationOn h s`.
* `TauCeti.locallyBoundedVariationOn_of_sq_dist_le`: `g` has locally bounded variation.
* `TauCeti.sq_variationOnFromTo_sub_le`: the bound for the cumulative variation of `g`.
* `TauCeti.isRightContinuous_of_sq_dist_le`: `g` is right-continuous when `f` and `h` are.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace eVariationOn

variable {α E F G : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]
  [TopologicalSpace F] [WeakPseudoEMetricSpace F] [TopologicalSpace G] [WeakPseudoEMetricSpace G]

/-- **Cauchy–Schwarz inequality for variations.** If the squared increments of `g` on `s` are at
most the products of the increments of `f` and `h`, then the squared variation of `g` on `s` is at
most the product of the variations of `f` and `h`. -/
protected theorem sq_le_mul {f : α → E} {h : α → F} {g : α → G} {s : Set α}
    (hg : ∀ x ∈ s, ∀ y ∈ s, x ≤ y →
      edist (g x) (g y) ^ 2 ≤ edist (f x) (f y) * edist (h x) (h y)) :
    eVariationOn g s ^ 2 ≤ eVariationOn f s * eVariationOn h s := by
  rw [ENNReal.sq_le_mul_iff]
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ ENNReal.sq_le_mul_iff.1 ?_
  calc (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) ^ 2
      ≤ (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) *
          ∑ i ∈ Finset.range n, edist (h (u (i + 1))) (h (u i)) :=
        ENNReal.sum_sq_le_sum_mul_sum_of_sq_le_mul _ fun i _ ↦ by
          simpa only [edist_comm] using hg _ (u_mem i) _ (u_mem (i + 1)) (u_mono i.le_succ)
    _ ≤ eVariationOn f s * eVariationOn h s :=
        mul_le_mul' (eVariationOn.sum_le u_mono u_mem) (eVariationOn.sum_le u_mono u_mem)

end eVariationOn

namespace TauCeti

variable {ι E : Type*} [LinearOrder ι] [PseudoMetricSpace E] {f h : ι → ℝ} {g : ι → E}

/-- If `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h` monotone, then the
variation of `g` on `[a, b]` satisfies the same bound. -/
theorem sq_eVariationOn_Icc_le (hf : Monotone f) (hh : Monotone h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) (a b : ι) :
    eVariationOn g (Icc a b) ^ 2 ≤ ENNReal.ofReal ((f b - f a) * (h b - h a)) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge]
  have key :
      eVariationOn g (Icc a b) ^ 2 ≤ eVariationOn f (Icc a b) * eVariationOn h (Icc a b) := by
    refine eVariationOn.sq_le_mul fun x _ y _ hxy ↦ ?_
    rw [edist_dist, edist_dist, edist_dist, dist_comm (f x), dist_comm (h x), Real.dist_eq,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf hxy)), abs_of_nonneg (sub_nonneg.2 (hh hxy)),
      ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul (sub_nonneg.2 (hf hxy))]
    exact ENNReal.ofReal_le_ofReal (hg x y hxy)
  have e {u : ι → ℝ} (hu : Monotone u) : eVariationOn u (Icc a b) = ENNReal.ofReal (u b - u a) := by
    simpa using (hu.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)
  rwa [e hf, e hh, ← ENNReal.ofReal_mul (sub_nonneg.2 (hf hab))] at key

/-- A function `g` with `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h`
monotone, has locally bounded variation. -/
theorem locallyBoundedVariationOn_of_sq_dist_le (hf : Monotone f) (hh : Monotone h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) (s : Set ι) :
    LocallyBoundedVariationOn g s := by
  intro a b _ _
  refine ne_top_of_le_ne_top (fun h0 ↦ ?_) (eVariationOn.mono g inter_subset_right)
  simpa [h0] using sq_eVariationOn_Icc_le hf hh hg a b

/-- If `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h` monotone, then the
cumulative variation of `g` from any base point satisfies the same bound. -/
theorem sq_variationOnFromTo_sub_le (hf : Monotone f) (hh : Monotone h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) (x₀ a b : ι) :
    (variationOnFromTo g univ x₀ b - variationOnFromTo g univ x₀ a) ^ 2 ≤
      (f b - f a) * (h b - h a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab)]
  have hV := locallyBoundedVariationOn_of_sq_dist_le hf hh hg univ
  rw [variationOnFromTo.sub_right hV (mem_univ x₀) (mem_univ b) (mem_univ a),
    variationOnFromTo.eq_of_le _ _ hab, univ_inter, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (sub_nonneg.2 (hf hab)) (sub_nonneg.2 (hh hab)))
    (sq_eVariationOn_Icc_le hf hh hg a b)

variable [TopologicalSpace ι]

/-- A function `g` with `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b`, with `f` and `h`
right-continuous, is right-continuous. -/
theorem isRightContinuous_of_sq_dist_le (hf : IsRightContinuous f) (hh : IsRightContinuous h)
    (hg : ∀ a b, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) :
    IsRightContinuous g := by
  intro a
  have h0 : Tendsto (fun x ↦ √((f x - f a) * (h x - h a))) (𝓝[>] a) (𝓝 0) := by
    simpa using (((hf a).sub_const (f a)).mul ((hh a).sub_const (h a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [dist_comm]
  exact Real.le_sqrt_of_sq_le (hg a x (le_of_lt hx))

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Cauchy–Schwarz inequality for the variation of a function

If the squared increments of a function `g` are bounded by the products of the increments of two
functions `f` and `h`, then so is the squared variation of `g`, by the Cauchy–Schwarz inequality
for finite sums. If `f` and `h` are real functions monotone on a set `s`, the hypothesis reads
`d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for all `a ≤ b` in `s`. Then `g` has locally bounded
variation on `s`, and its cumulative variation satisfies the same bound as `g`.

## Main results

* `eVariationOn.sq_le_mul`: `eVariationOn g s ^ 2 ≤ eVariationOn f s * eVariationOn h s`.
* `MonotoneOn.locallyBoundedVariationOn_of_sq_dist_le`: `g` has locally bounded variation on `s`.
* `MonotoneOn.sq_variationOnFromTo_sub_le`: the bound for the cumulative variation of `g`.
-/

public section

open Set
open scoped ENNReal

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

namespace MonotoneOn

variable {ι E : Type*} [LinearOrder ι] [PseudoMetricSpace E] {f h : ι → ℝ} {g : ι → E} {s : Set ι}

/-- If `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b` in `s`, with `f` and `h` monotone on
`s`, then the variation of `g` on `s ∩ [a, b]` satisfies the same bound. -/
theorem sq_eVariationOn_inter_Icc_le (hf : MonotoneOn f s) (hh : MonotoneOn h s)
    (hg : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a))
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    eVariationOn g (s ∩ Icc a b) ^ 2 ≤ ENNReal.ofReal ((f b - f a) * (h b - h a)) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge]
  rw [ENNReal.ofReal_mul (sub_nonneg.2 (hf ha hb hab)), ← hf.eVariationOn_eq ha hb,
    ← hh.eVariationOn_eq ha hb]
  refine eVariationOn.sq_le_mul fun x hx y hy hxy ↦ ?_
  have e {u : ι → ℝ} (hu : MonotoneOn u s) : edist (u x) (u y) = ENNReal.ofReal (u y - u x) := by
    rw [edist_comm, Real.edist_eq_ofReal_sub_of_le (hu hx.1 hy.1 hxy)]
  rw [e hf, e hh, edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
    ← ENNReal.ofReal_mul (sub_nonneg.2 (hf hx.1 hy.1 hxy))]
  exact ENNReal.ofReal_le_ofReal (hg x hx.1 y hy.1 hxy)

/-- A function `g` with `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b` in `s`, with `f` and
`h` monotone on `s`, has locally bounded variation on `s`. -/
theorem locallyBoundedVariationOn_of_sq_dist_le (hf : MonotoneOn f s) (hh : MonotoneOn h s)
    (hg : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a)) :
    LocallyBoundedVariationOn g s := by
  intro a b ha hb h0
  simpa [h0] using hf.sq_eVariationOn_inter_Icc_le hh hg ha hb

/-- If `d(g a, g b) ^ 2 ≤ (f b - f a) (h b - h a)` for `a ≤ b` in `s`, with `f` and `h` monotone on
`s`, then the cumulative variation of `g` on `s` from any base point in `s` satisfies the same
bound. -/
theorem sq_variationOnFromTo_sub_le (hf : MonotoneOn f s) (hh : MonotoneOn h s)
    (hg : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → dist (g a) (g b) ^ 2 ≤ (f b - f a) * (h b - h a))
    {x₀ a b : ι} (hx₀ : x₀ ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    (variationOnFromTo g s x₀ b - variationOnFromTo g s x₀ a) ^ 2 ≤
      (f b - f a) * (h b - h a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this hb ha (le_of_not_ge hab)]
  have hV := hf.locallyBoundedVariationOn_of_sq_dist_le hh hg
  rw [variationOnFromTo.sub_right hV hx₀ hb ha, variationOnFromTo.eq_of_le _ _ hab,
    ← ENNReal.toReal_pow]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (sub_nonneg.2 (hf ha hb hab)) (sub_nonneg.2 (hh ha hb hab)))
    (hf.sq_eVariationOn_inter_Icc_le hh hg ha hb)

end MonotoneOn

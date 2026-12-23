/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The jumps of a function are bounded by its variation

Let `g` be a function on a linear order, with values in an extended pseudometric space. The left
value of `g` at `s` is its limit along `atTop` on `Iio s`: the value at the predecessor of `s` if
there is one, and the limit from the left otherwise. This file bounds the sum of the distances
between the left value and the value of `g`, over the times of an interval `(a, b]`, by the
variation of `g` on `[a, b]` (`eVariationOn.tsum_edist_le_of_tendsto`). In particular, if a
function of bounded variation has a left value at every time of `(a, b]`, then its jumps in `(a, b]`
are absolutely summable.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace eVariationOn

variable {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {g g' : α → E} {a b : α}

/-- The sum of the sizes `edist (g' s) (g s)` of the jumps of `g` at finitely many times of
`(a, b]`, where `g' s` is the left value of `g` at `s`, is at most the variation of `g` on
`[a, b]`. -/
theorem sum_edist_le_of_tendsto (F : Finset α) (hF : ∀ s ∈ F, s ∈ Ioc a b)
    (hg' : ∀ s ∈ F, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s))) :
    ∑ s ∈ F, edist (g' s) (g s) ≤ eVariationOn g (Icc a b) := by
  induction F using Finset.induction_on_max generalizing b with
  | empty => simp
  | insert s F hlt ih =>
    obtain ⟨has, hsb⟩ := hF s (Finset.mem_insert_self s F)
    rw [Finset.sum_insert fun hs ↦ (hlt s hs).false]
    -- Split `[a, s]` at a time `x < s` beyond all of `F`, and let `x` increase to `s`.
    have : Nonempty (Iio s) := ⟨⟨a, has⟩⟩
    refine le_of_tendsto (((hg' s (Finset.mem_insert_self s F)).edist
      tendsto_const_nhds).add_const _) ?_
    have hev : ∀ᶠ x : Iio s in atTop, ∀ t ∈ F, t ≤ x :=
      (Finset.eventually_all F).2 fun t ht ↦ eventually_ge_atTop (⟨t, hlt t ht⟩ : Iio s)
    filter_upwards [hev, eventually_ge_atTop (⟨a, has⟩ : Iio s)] with x hx hax
    have hxs : (x : α) ≤ s := le_of_lt x.property
    calc edist (g x) (g s) + ∑ t ∈ F, edist (g' t) (g t)
      _ ≤ eVariationOn g (Icc x s) + eVariationOn g (Icc a x) := by
        gcongr
        · exact eVariationOn.edist_le g (left_mem_Icc.2 hxs) (right_mem_Icc.2 hxs)
        · exact ih (fun t ht ↦ ⟨(hF t (Finset.mem_insert_of_mem ht)).1, hx t ht⟩)
            fun t ht ↦ hg' t (Finset.mem_insert_of_mem ht)
      _ = eVariationOn g (Icc a s) := by
        simpa [add_comm] using eVariationOn.Icc_add_Icc g hax hxs (mem_univ (x : α))
      _ ≤ eVariationOn g (Icc a b) := eVariationOn.mono g (Icc_subset_Icc_right hsb)

/-- The sum of the sizes `edist (g' s) (g s)` of the jumps of `g` in `(a, b]`, where `g' s` is the
left value of `g` at `s`, is at most the variation of `g` on `[a, b]`. -/
theorem tsum_edist_le_of_tendsto
    (hg' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s))) :
    ∑' s : Ioc a b, edist (g' s) (g s) ≤ eVariationOn g (Icc a b) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hF : ∀ s ∈ F.map (Function.Embedding.subtype _), s ∈ Ioc a b := fun s hs ↦ by
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hs
    exact t.property
  simpa using sum_edist_le_of_tendsto _ hF fun s hs ↦ hg' s (hF s hs)

end eVariationOn

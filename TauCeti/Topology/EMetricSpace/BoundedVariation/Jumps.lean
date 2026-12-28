/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# The jumps of a function are bounded by its variation

The jumps of a function `f` on a linear order, taken over the times of `(a, b]`, add up to at most
the variation of `f` on `[a, b]`. In particular a function of bounded variation has absolutely
summable jumps. No continuity or completeness is assumed. A jump is the distance between the value
at `x` and a left value at `x`, for which there are two conventions.

* The left value is the limit of `f` along `atTop` on `Iio x`: the value at the predecessor of `x`
  if there is one, and the limit from the left otherwise. No topology on the order is needed. The
  bounds are `eVariationOn.sum_edist_le_of_tendsto` and `eVariationOn.tsum_edist_le_of_tendsto`.
* The left value is Mathlib's `Function.leftLim`, for the order topology. It is the value `f x`
  itself where `x` is isolated from the left or `f` has no left limit, so there is no jump there.
  The bounds are `eVariationOn.sum_edist_leftLim_le` and `eVariationOn.tsum_edist_leftLim_le`, and
  `BoundedVariationOn.summable_dist_leftLim` and `BoundedVariationOn.tsum_dist_leftLim_le` are the
  real-valued form, for a pseudometric target. They follow from the first convention, since the two
  left values agree wherever `Function.leftLim` gives a jump.

These bounds control the contribution of the jumps of a finite-variation path to sums of
products of increments, such as the discrete covariation of two càdlàg paths.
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

variable {α M : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {a b : α}

namespace eVariationOn

variable [PseudoEMetricSpace M]

/-- The jumps of a function at finitely many times of `(a, b]` add up to at most its variation on
`[a, b]`. -/
theorem sum_edist_leftLim_le (f : α → M) {F : Finset α} (hF : ∀ x ∈ F, x ∈ Ioc a b) :
    ∑ x ∈ F, edist (f x) (f.leftLim x) ≤ eVariationOn f (Icc a b) := by
  classical
  have hle := sum_edist_le_of_tendsto (g := f) (g' := f.leftLim) (b := b)
    (F.filter fun x ↦ f.leftLim x ≠ f x) (fun x hx ↦ hF x (Finset.mem_filter.1 hx).1)
    fun x hx ↦ ?_
  · simp_rw [edist_comm (f _)]
    refine (Finset.sum_filter_of_ne (p := fun x ↦ f.leftLim x ≠ f x)
      fun x _ hx h ↦ hx ?_).symm.trans_le hle
    rw [h, edist_self]
  -- Where `f.leftLim x ≠ f x`, the time `x` has no predecessor and `f` has a left limit.
  have hne := (Finset.mem_filter.1 hx).2
  have hbot : 𝓝[<] x ≠ ⊥ := fun h ↦ hne (leftLim_eq_of_eq_bot f h)
  have hpre : Order.IsSuccPrelimit x := by
    by_contra h
    exact hbot (nhdsLT_eq_bot_iff.2 (.inr (Order.not_isSuccPrelimit_iff.1 h)))
  have : (𝓝[<] x).NeBot := ⟨hbot⟩
  exact (tendsto_comp_coe_Iio_atTop hpre).2 <| tendsto_leftLim_of_tendsto <|
    not_not.1 fun h ↦ hne (leftLim_eq_of_not_tendsto f h)

/-- The jumps of a function in `(a, b]` add up to at most its variation on `[a, b]`. -/
theorem tsum_edist_leftLim_le (f : α → M) :
    ∑' x : Ioc a b, edist (f x) (f.leftLim x) ≤ eVariationOn f (Icc a b) := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
  have := Finset.sum_map F (Function.Embedding.subtype _) (fun x ↦ edist (f x) (f.leftLim x))
  rw [Function.Embedding.coe_subtype] at this
  rw [← this]
  refine sum_edist_leftLim_le f fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
  exact y.property

end eVariationOn

namespace BoundedVariationOn

variable [PseudoMetricSpace M] {f : α → M}

/-- The jumps of a function of bounded variation in `(a, b]` are summable. -/
theorem summable_dist_leftLim (hf : BoundedVariationOn f (Icc a b)) :
    Summable fun x : Ioc a b ↦ dist (f x) (f.leftLim x) := by
  simp only [dist_edist]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top hf (eVariationOn.tsum_edist_leftLim_le f))

/-- The jumps of a function of bounded variation in `(a, b]` add up to at most its variation on
`[a, b]`. -/
theorem tsum_dist_leftLim_le (hf : BoundedVariationOn f (Icc a b)) :
    ∑' x : Ioc a b, dist (f x) (f.leftLim x) ≤ (eVariationOn f (Icc a b)).toReal := by
  simp only [dist_edist]
  rw [← ENNReal.tsum_toReal_eq fun _ ↦ edist_ne_top _ _]
  exact ENNReal.toReal_mono hf (eVariationOn.tsum_edist_leftLim_le f)

end BoundedVariationOn

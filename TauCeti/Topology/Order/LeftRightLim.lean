/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Topology.Order.LeftRight
import TauCeti.Topology.Order.LimWithin

/-!
# One-sided limits under homeomorphisms, reflection, and right convergence

Mathlib's `Function.leftLim f a` is the limit of `f` strictly to the left of `a`, with the fallback
value `f a` when `a` is isolated on the left or no such limit exists, and `Function.rightLim` is its
mirror image. This file records how both behave under post-composition with a homeomorphism, under
the reflection `t ↦ -t` of an ordered additive group, along a right limit in a regular space, and
under lower or upper bounds on `(-∞, t]` or `(-∞, T]`. All these identities hold unconditionally:
the fallback cases match and no càdlàg hypothesis is required. Post-composition with a map that is
only continuous at the one-sided limit is covered when that limit exists. A bound on the distance
between two functions passes to their left limits at a point where both have a limit from the left.
Precomposition by an order isomorphism also preserves both one-sided limits, without any separation
hypothesis on the target.
The file also computes limits from the left of functions stopped at a constant and the left limits
and jumps of a step function, at times which are not isolated on the left, and shows that `f ∘ g`
has a left limit at `t` when `g` is monotone, tends to `a` at `t` from the left with `g s ≤ a` for
`s < t`, and `f` has a left limit at `a`.

## Main results

* `TauCeti.leftLim_eq_of_map_eq` and `TauCeti.rightLim_eq_of_map_eq`: a one-sided limit depends only
  on the value at the point and on the image filter of the one-sided neighbourhoods, also for
  functions on different orders.
* `OrderIso.leftLim_comp` and `OrderIso.rightLim_comp`: one-sided limits commute with
  precomposition by an order isomorphism.
* `ContinuousAt.leftLim_comp` and `ContinuousAt.rightLim_comp`: existing one-sided limits commute
  with post-composition by a map continuous at them, with values in a Hausdorff space.
* `TauCeti.leftLim_mul` and `TauCeti.rightLim_mul`: in a Hausdorff space with a continuous
  multiplication, existing one-sided limits are multiplicative, with the additive versions
  `TauCeti.leftLim_add` and `TauCeti.rightLim_add`.
* `Homeomorph.leftLim_comp` and `Homeomorph.rightLim_comp`: one-sided limits commute with
  post-composition by a homeomorphism.
* `TauCeti.leftLim_comp_neg` and `TauCeti.rightLim_comp_neg`: reflecting the variable exchanges
  the left and right limits.
* `Filter.Tendsto.inseparable_leftLim` and `Filter.Tendsto.inseparable_rightLim`: in a preregular
  (R₁) space, a one-sided limit in the sense of Mathlib is inseparable from every limit on that
  side, provided the point is not isolated on that side.
* `TauCeti.leftLim_sub` and `TauCeti.rightLim_sub`: one-sided limits of a difference of functions
  which have a limit on that side.
* `Filter.Tendsto.leftLim_nhdsGT`: if `f` converges from the right at `x` in a regular space, its
  strict left limit also converges from the right to the same limit.
* `Filter.Tendsto.comp_min_const_of_forall_lt`: the limit of a function stopped at a constant, along
  times `< t` which eventually pass every `u < t`.
* `Filter.Tendsto.comp_min_const_nhdsLT`: the limit from the left of a function stopped at a
  constant.
* `Monotone.iSup_comp_eq_leftLim` and `Monotone.iInf_comp_eq_rightLim`: a one-sided limit of a
  monotone function at `a` is the supremum, or infimum, of its values along any family of points
  strictly on that side of `a` which converges to `a`.
* `Monotone.exists_tendsto_comp_nhdsLT`: if `g` is monotone with `g s → a` as `s ↑ t` and
  `g s ≤ a` for `s < t`, and `f` has a left limit at `a`, then `f ∘ g` has a left limit at `t`.
* `TauCeti.leftLim_ite_le`: the left limits of a step function; at its jump, this is the value
  before the step.
* `TauCeti.ite_le_sub_leftLim`: the only jump of a step function is the one at its jump time.
* `TauCeti.leftLim_congr`: the strict left limit at `t` reads the function on `(-∞, t]` only.
* `TauCeti.leftLim_congr_of_lt`: when it is a limit, it reads the function on `(-∞, t)` only.
* `CovBy.tendsto_coe_Iio_atTop`: if `t` covers `s`, every function tends to its value at `s` along
  the points strictly before `t`.
* `TauCeti.le_leftLim_of_eventually_le`: a lower bound on `(-∞, t]` near `t` is preserved by
  `Function.leftLim`, in any preorder with closed upper rays.
* `TauCeti.leftLim_le_of_forall_le` and `TauCeti.upperBounds_image_Iic_subset_leftLim`: upper bounds
  on `(-∞, t]` or `(-∞, T]` are preserved by `Function.leftLim` in any preorder with closed lower
  rays.
* `TauCeti.edist_leftLim_le` and `TauCeti.dist_leftLim_le`: a bound on the distance between two
  functions on `(-∞, t]` near `t` is preserved by `Function.leftLim`, if both have a limit from the
  left at `t`.
-/

public section

open Filter Topology Function
open scoped ENNReal

variable {α β γ : Type*}

/-- If `t` covers `s`, then `s` is the greatest point strictly before `t`, so every function tends
to its value at `s` along the points strictly before `t`. -/
theorem CovBy.tendsto_coe_Iio_atTop [LinearOrder α] [TopologicalSpace β] {s t : α} (h : s ⋖ t)
    (f : α → β) : Tendsto (fun x : Set.Iio t ↦ f x) atTop (𝓝 (f s)) := by
  have hs : IsTop (⟨s, h.lt⟩ : Set.Iio t) := fun x ↦ h.le_of_lt x.property
  rw [atTop_eq_pure_of_isTop hs]
  exact tendsto_pure_nhds (fun x : Set.Iio t ↦ f x) _

/-- The strict left limit at a point depends only on the value there and on the image filter of the
left neighbourhoods, even for functions on different orders and in the fallback cases. -/
@[to_dual /-- The strict right limit at a point depends only on the value there and on the image
filter of the right neighbourhoods, even for functions on different orders and in the fallback
cases. -/]
theorem TauCeti.leftLim_eq_of_map_eq [LinearOrder α] [hα : TopologicalSpace α] [OrderTopology α]
    [LinearOrder β] [hβ : TopologicalSpace β] [OrderTopology β] [TopologicalSpace γ] {f : α → γ}
    {g : β → γ} {a : α} {b : β} (hmap : map f (𝓝[<] a) = map g (𝓝[<] b)) (h : f a = g b) :
    leftLim f a = leftLim g b := by
  -- `Function.leftLim` is defined through the order topology `Preorder.topology α`.
  obtain rfl : hα = Preorder.topology α := OrderTopology.topology_eq_generate_intervals
  obtain rfl : hβ = Preorder.topology β := OrderTopology.topology_eq_generate_intervals
  let _ : TopologicalSpace α := Preorder.topology α
  let _ : TopologicalSpace β := Preorder.topology β
  have hbot : 𝓝[<] a = ⊥ ↔ 𝓝[<] b = ⊥ := by rw [← map_eq_bot_iff (m := f), hmap, map_eq_bot_iff]
  simp only [leftLim, Tendsto, limUnder, hmap, h]
  split_ifs <;> simp_all

namespace OrderIso

variable [LinearOrder α] [LinearOrder β] [TopologicalSpace γ]

/-- **The left limit commutes with precomposition by an order isomorphism**:
`leftLim (f ∘ e) a = leftLim f (e a)`. -/
@[to_dual /-- **The right limit commutes with precomposition by an order isomorphism**:
`rightLim (f ∘ e) a = rightLim f (e a)`. -/]
theorem leftLim_comp (e : α ≃o β) (f : β → γ) (a : α) :
    leftLim (f ∘ e) a = leftLim f (e a) := by
  let _ : TopologicalSpace α := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  let _ : TopologicalSpace β := Preorder.topology β
  have : OrderTopology β := ⟨rfl⟩
  have hmap : map e (𝓝[<] a) = 𝓝[<] (e a) := by
    simpa only [OrderIso.coe_toHomeomorph, e.image_Iio] using
      e.toHomeomorph.isEmbedding.map_nhdsWithin_eq (Set.Iio a) a
  exact TauCeti.leftLim_eq_of_map_eq (by rw [← hmap, map_map]) rfl

end OrderIso

variable [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [TopologicalSpace β] [TopologicalSpace γ]

/-- **The left limit commutes with a map continuous at it**: if `f` has a limit from the left at `a`
and `g`, with values in a Hausdorff space, is continuous at `leftLim f a`, then
`leftLim (g ∘ f) a = g (leftLim f a)`. If `a` is isolated on the left, both sides are `g (f a)`. -/
@[to_dual /-- **The right limit commutes with a map continuous at it**: if `f` has a limit from the
right at `a` and `g`, with values in a Hausdorff space, is continuous at `rightLim f a`, then
`rightLim (g ∘ f) a = g (rightLim f a)`. If `a` is isolated on the right, both sides are
`g (f a)`. -/]
theorem ContinuousAt.leftLim_comp [T2Space γ] {g : β → γ} {f : α → β} {a : α}
    (hg : ContinuousAt g (leftLim f a)) (hf : ∃ y, Tendsto f (𝓝[<] a) (𝓝 y)) :
    leftLim (g ∘ f) a = g (leftLim f a) := by
  rcases eq_or_neBot (𝓝[<] a) with h | h
  · rw [leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h, comp_apply]
  · exact leftLim_eq_of_tendsto (hg.tendsto.comp (tendsto_leftLim_of_tendsto hf))

/-- In a Hausdorff space, the left limit of a product is the product of the left limits, if these
exist. If `a` is isolated on the left, both sides are `f a * g a`. -/
@[to_dual /-- In a Hausdorff space, the right limit of a product is the product of the right limits,
if these exist. If `a` is isolated on the right, both sides are `f a * g a`. -/,
to_additive /-- In a Hausdorff space, the left limit of a sum is the sum of the left limits, if
these exist. If `a` is isolated on the left, both sides are `f a + g a`. -/]
theorem TauCeti.leftLim_mul [T2Space β] [Mul β] [ContinuousMul β] {f g : α → β} {a : α}
    (hf : ∃ y, Tendsto f (𝓝[<] a) (𝓝 y)) (hg : ∃ y, Tendsto g (𝓝[<] a) (𝓝 y)) :
    leftLim (f * g) a = leftLim f a * leftLim g a := by
  rcases eq_or_neBot (𝓝[<] a) with h | h
  · simp only [leftLim_eq_of_eq_bot _ h, Pi.mul_apply]
  · exact leftLim_eq_of_tendsto
      ((tendsto_leftLim_of_tendsto hf).mul (tendsto_leftLim_of_tendsto hg))

attribute [to_additive /-- In a Hausdorff space, the right limit of a sum is the sum of the right
limits, if these exist. If `a` is isolated on the right, both sides are `f a + g a`. -/]
  TauCeti.rightLim_mul

namespace Homeomorph

variable [T2Space γ]

/-- **The left limit commutes with a homeomorphism**: `leftLim (e ∘ f) a = e (leftLim f a)`,
including when the left limit of `f` does not exist and both sides take the fallback value. -/
theorem leftLim_comp (e : β ≃ₜ γ) (f : α → β) (a : α) :
    leftLim (fun x => e (f x)) a = e (leftLim f a) := by
  by_cases hex : ∃ y, Tendsto f (𝓝[<] a) (𝓝 y)
  · exact e.continuous.continuousAt.leftLim_comp hex
  · rw [leftLim_eq_of_not_tendsto _ hex, leftLim_eq_of_not_tendsto]
    rintro ⟨z, hz⟩
    exact hex ⟨e.symm z, by
      simpa [Function.comp_def] using (e.symm.continuous.tendsto z).comp hz⟩

/-- **The right limit commutes with a homeomorphism**: `rightLim (e ∘ f) a = e (rightLim f a)`,
including when the right limit of `f` does not exist and both sides take the fallback value. -/
theorem rightLim_comp (e : β ≃ₜ γ) (f : α → β) (a : α) :
    rightLim (fun x => e (f x)) a = e (rightLim f a) := by
  by_cases hex : ∃ y, Tendsto f (𝓝[>] a) (𝓝 y)
  · exact e.continuous.continuousAt.rightLim_comp hex
  · rw [rightLim_eq_of_not_tendsto _ hex, rightLim_eq_of_not_tendsto]
    rintro ⟨z, hz⟩
    exact hex ⟨e.symm z, by
      simpa [Function.comp_def] using (e.symm.continuous.tendsto z).comp hz⟩

end Homeomorph

namespace TauCeti

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] [TopologicalSpace H]
  [OrderTopology H] [ContinuousNeg H] [T2Space β]

/-- **Reflection exchanges the one-sided limits**: the left limit of `t ↦ f (-t)` at `a` is the
right limit of `f` at `-a`, including in the fallback cases. -/
theorem leftLim_comp_neg (f : H → β) (a : H) :
    leftLim (fun t => f (-t)) a = rightLim f (-a) := by
  have hmap : map Neg.neg (𝓝[<] a) = 𝓝[>] (-a) := Filter.neg_nhdsLT
  have htend (y : β) :
      Tendsto (fun t => f (-t)) (𝓝[<] a) (𝓝 y) ↔ Tendsto f (𝓝[>] (-a)) (𝓝 y) := by
    rw [← hmap, tendsto_map'_iff]
    rfl
  rcases eq_or_neBot (𝓝[<] a) with h | h
  · have h' : 𝓝[>] (-a) = ⊥ := by rw [← hmap, h, map_bot]
    rw [leftLim_eq_of_eq_bot _ h, rightLim_eq_of_eq_bot _ h']
  have : (𝓝[>] (-a)).NeBot := hmap ▸ h.map _
  by_cases hex : ∃ y, Tendsto f (𝓝[>] (-a)) (𝓝 y)
  · obtain ⟨y, hy⟩ := hex
    rw [rightLim_eq_of_tendsto hy, leftLim_eq_of_tendsto ((htend y).mpr hy)]
  · rw [rightLim_eq_of_not_tendsto _ hex, leftLim_eq_of_not_tendsto]
    exact fun ⟨y, hy⟩ => hex ⟨y, (htend y).mp hy⟩

/-- **Reflection exchanges the one-sided limits**: the right limit of `t ↦ f (-t)` at `a` is the
left limit of `f` at `-a`, including in the fallback cases. -/
theorem rightLim_comp_neg (f : H → β) (a : H) :
    rightLim (fun t => f (-t)) a = leftLim f (-a) := by
  simpa only [neg_neg] using (leftLim_comp_neg (fun t => f (-t)) (-a)).symm

end TauCeti

/-- In a preregular space, `f.leftLim a` is inseparable from every limit of `f` from the left at
`a`, provided `a` is not isolated on the left. In a Hausdorff space the two are equal:
`leftLim_eq_of_tendsto`. -/
@[to_dual /-- In a preregular space, `f.rightLim a` is inseparable from every limit of `f` from the
right at `a`, provided `a` is not isolated on the right. In a Hausdorff space the two are equal:
`rightLim_eq_of_tendsto`. -/]
theorem Filter.Tendsto.inseparable_leftLim {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [R1Space Y] {f : X → Y} {a : X} {y : Y}
    [(𝓝[<] a).NeBot] (h : Tendsto f (𝓝[<] a) (𝓝 y)) : Inseparable (f.leftLim a) y :=
  tendsto_nhds_unique_inseparable (tendsto_leftLim_of_tendsto ⟨y, h⟩) h

/-- If `f` and `g` have a limit from the left at `a`, then the left limit of their difference is the
difference of their left limits. The point `a` may be isolated on the left. -/
@[to_dual /-- If `f` and `g` have a limit from the right at `a`, then the right limit of their
difference is the difference of their right limits. The point `a` may be isolated on the right. -/]
theorem TauCeti.leftLim_sub {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace Y] [T2Space Y] [Sub Y] [ContinuousSub Y] {f g : X → Y} {a : X}
    (hf : ∃ y, Tendsto f (𝓝[<] a) (𝓝 y)) (hg : ∃ y, Tendsto g (𝓝[<] a) (𝓝 y)) :
    leftLim (f - g) a = leftLim f a - leftLim g a := by
  obtain ha | ha := eq_or_neBot (𝓝[<] a)
  · simp [leftLim_eq_of_eq_bot _ ha]
  · exact leftLim_eq_of_tendsto
      ((tendsto_leftLim_of_tendsto hf).sub (tendsto_leftLim_of_tendsto hg))

section RightConvergence

open Set

/-- Along times approaching `x` strictly from the right, if `f` converges to `y` in a regular
space, then its strict left limit `f.leftLim` also converges to `y`. -/
theorem Filter.Tendsto.leftLim_nhdsGT {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [TopologicalSpace Y] [RegularSpace Y] {f : X → Y} {x : X} {y : Y}
    (h : Tendsto f (𝓝[>] x) (𝓝 y)) :
    Tendsto f.leftLim (𝓝[>] x) (𝓝 y) := by
  rw [← univ_inter (Ioi x)] at h ⊢
  simpa only [TauCeti.leftLimWithin_univ] using h.leftLimWithin_nhdsWithin_inter_Ioi

namespace TauCeti

/-- The strict left limit at `t` reads the function on `(-∞, t]` only: two functions that agree
there have the same left limit at `t`, including in the fallback cases. -/
theorem leftLim_congr {X Y : Type*} [LinearOrder X] [TopologicalSpace Y] {f g : X → Y} {t : X}
    (h : EqOn f g (Iic t)) : f.leftLim t = g.leftLim t := by
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  exact leftLim_eq_of_map_eq (map_congr (eventuallyEq_of_mem self_mem_nhdsWithin
    fun _ hu ↦ h (le_of_lt hu))) (h (mem_Iic.2 le_rfl))

/-- A lower bound on `g` near `t` on `(-∞, t]` bounds its strict left limit at `t` from below, in
any preorder with closed upper rays. No càdlàg hypothesis is required. -/
theorem le_leftLim_of_eventually_le {X α : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [Preorder α] [TopologicalSpace α] [ClosedIciTopology α]
    {g : X → α} {t : X} {c : α} (hg : ∀ᶠ s in 𝓝[≤] t, c ≤ g s) : c ≤ g.leftLim t :=
  isClosed_Ici.mem_of_mapClusterPt (mapClusterPt_leftLim g t) hg

/-- At a point `t` which is not isolated on the left, two functions which agree strictly before `t`
and have a limit from the left at `t` have the same strict left limit at `t`. No separation
hypothesis is needed on the target. -/
theorem leftLim_congr_of_lt {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace Y] {f g : X → Y} {t : X} [ht : (𝓝[<] t).NeBot]
    (hf : ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) (h : EqOn f g (Iio t)) : f.leftLim t = g.leftLim t := by
  have hmap : map f (𝓝[<] t) = map g (𝓝[<] t) :=
    map_congr (eventuallyEq_of_mem self_mem_nhdsWithin h)
  have hg : ∃ l, Tendsto g (𝓝[<] t) (𝓝 l) := by simpa only [Tendsto, hmap] using hf
  -- `Function.leftLim` is defined through the order topology `Preorder.topology X`.
  rw [‹OrderTopology X›.topology_eq_generate_intervals] at ht hf hg hmap
  simp only [leftLim, neBot_iff.1 ht, hf, hg, not_true_eq_false, or_self, ↓reduceIte, limUnder,
    hmap]

/-- An upper bound on `g` over `(-∞, t]` is preserved by its strict left limit at `t`, in any
preorder with closed lower rays. No càdlàg hypothesis is required. -/
theorem leftLim_le_of_forall_le {X α : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [Preorder α] [TopologicalSpace α] [ClosedIicTopology α]
    {g : X → α} {t : X} {c : α} (hg : ∀ s ≤ t, g s ≤ c) :
    g.leftLim t ≤ c :=
  isClosed_Iic.mem_of_mapClusterPt (mapClusterPt_leftLim g t) <|
    eventually_nhdsWithin_of_forall hg

/-- Every upper bound of `g` on `(-∞, T]` is also an upper bound of `g.leftLim` on `(-∞, T]`, in
any preorder with closed lower rays. No càdlàg hypothesis is required. -/
theorem upperBounds_image_Iic_subset_leftLim {X α : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [Preorder α] [TopologicalSpace α] [ClosedIicTopology α]
    (g : X → α) (T : X) :
    upperBounds (g '' Iic T) ⊆ upperBounds (g.leftLim '' Iic T) := by
  rintro c hc _ ⟨t, ht, rfl⟩
  exact leftLim_le_of_forall_le fun s hs => hc ⟨s, hs.trans ht, rfl⟩

/-- If `f` and `g` have limits from the left at `t`, a bound on their extended distance on
`(-∞, t]` near `t` also bounds the extended distance between their strict left limits at `t`. The
value at `t` matters only when `t` is isolated on the left. -/
theorem edist_leftLim_le {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [PseudoEMetricSpace E] {f g : X → E} {t : X} {C : ℝ≥0∞}
    (hf : ∃ a, Tendsto f (𝓝[<] t) (𝓝 a)) (hg : ∃ a, Tendsto g (𝓝[<] t) (𝓝 a))
    (h : ∀ᶠ s in 𝓝[≤] t, edist (f s) (g s) ≤ C) : edist (f.leftLim t) (g.leftLim t) ≤ C := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot]
    exact h.self_of_nhdsWithin self_mem_Iic
  · exact le_of_tendsto ((tendsto_leftLim_of_tendsto hf).edist (tendsto_leftLim_of_tendsto hg))
      (h.filter_mono (nhdsWithin_mono t Iio_subset_Iic_self))

/-- If `f` and `g` have limits from the left at `t`, a bound on their distance on `(-∞, t]` near `t`
also bounds the distance between their strict left limits at `t`. The value at `t` matters only when
`t` is isolated on the left. -/
theorem dist_leftLim_le {X E : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    [PseudoMetricSpace E] {f g : X → E} {t : X} {C : ℝ}
    (hf : ∃ a, Tendsto f (𝓝[<] t) (𝓝 a)) (hg : ∃ a, Tendsto g (𝓝[<] t) (𝓝 a))
    (h : ∀ᶠ s in 𝓝[≤] t, dist (f s) (g s) ≤ C) : dist (f.leftLim t) (g.leftLim t) ≤ C := by
  have hC : 0 ≤ C := dist_nonneg.trans (h.self_of_nhdsWithin self_mem_Iic)
  simp only [← edist_le_ofReal hC] at h ⊢
  exact edist_leftLim_le hf hg h

end TauCeti

end RightConvergence

/-- Along times `g a < t` which eventually pass every `u < t`, a path stopped at the constant time
`u` tends to the value `f u` if `u < t`, and to the limit `l` of `f` along these times if `t ≤ u`.
The times `g a` may stay at the predecessor of `t`, when there is one. -/
theorem Filter.Tendsto.comp_min_const_of_forall_lt {α X Y : Type*} [LinearOrder X]
    [TopologicalSpace Y] {k : Filter α} {g : α → X} {f : X → Y} {t : X} {l : Y}
    (hf : Tendsto (fun a ↦ f (g a)) k (𝓝 l)) (hgt : ∀ᶠ a in k, g a < t)
    (hg : ∀ u < t, ∀ᶠ a in k, u ≤ g a) (u : X) :
    Tendsto (fun a ↦ f (min (g a) u)) k (𝓝 (if t ≤ u then l else f u)) := by
  split_ifs with htu
  · refine hf.congr' ?_
    filter_upwards [hgt] with a ha
    rw [min_eq_left (ha.trans_le htu).le]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg u (lt_of_not_ge htu)] with a ha
    rw [min_eq_right ha]

/-- Along times increasing strictly to `t`, a path stopped at the constant time `u` tends to the
value `f u` if `u < t`, and to the left limit `l` of `f` at `t` if `t ≤ u`. -/
theorem Filter.Tendsto.comp_min_const_nhdsLT {X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [ClosedIicTopology X] [TopologicalSpace Y] {f : X → Y} {t : X} {l : Y}
    (hf : Tendsto f (𝓝[<] t) (𝓝 l)) (u : X) :
    Tendsto (fun s ↦ f (min s u)) (𝓝[<] t) (𝓝 (if t ≤ u then l else f u)) :=
  hf.comp_min_const_of_forall_lt self_mem_nhdsWithin
    (fun _ hu ↦ mem_of_superset (Ioo_mem_nhdsLT hu) fun _ hs ↦ hs.1.le) u

/-- The left limit of a monotone function `f` at `a` is the supremum of the values of `f` along any
family of points `u i < a` which converges to `a`. -/
@[to_dual /-- The right limit of a monotone function `f` at `a` is the infimum of the values of `f`
along any family of points `u i > a` which converges to `a`. -/]
theorem Monotone.iSup_comp_eq_leftLim {ι X Y : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [ConditionallyCompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : X → Y} (hf : Monotone f) {l : Filter ι} [l.NeBot] {u : ι → X} {a : X}
    (hua : ∀ i, u i < a) (hu : Tendsto u l (𝓝 a)) : ⨆ i, f (u i) = leftLim f a :=
  iSup_eq_of_forall_le_of_tendsto (fun i ↦ hf.le_leftLim (hua i)) <|
    (hf.tendsto_leftLim a).comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (.of_forall hua)

/-- Let `g` be monotone with `g s → a` as `s ↑ t` and `g s ≤ a` for `s < t`. If `f` has a left limit
at `a`, then `f ∘ g` has a left limit at `t`. -/
theorem Monotone.exists_tendsto_comp_nhdsLT {α β Y : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [PartialOrder β] [TopologicalSpace β] [TopologicalSpace Y]
    {f : β → Y} {g : α → β} (hg : Monotone g) {t : α} {a : β} (hga : Tendsto g (𝓝[<] t) (𝓝 a))
    (hle : ∀ s < t, g s ≤ a) (hf : ∃ l, Tendsto f (𝓝[<] a) (𝓝 l)) :
    ∃ l, Tendsto (f ∘ g) (𝓝[<] t) (𝓝 l) := by
  by_cases h : ∃ s < t, g s = a
  · -- `g` is constant just before `t`.
    obtain ⟨s, hst, hs⟩ := h
    refine ⟨f a, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hst] with u hu
    exact congrArg f ((hs ▸ hg hu.1.le).antisymm (hle u hu.2))
  · push Not at h
    obtain ⟨l, hl⟩ := hf
    exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨hga, eventually_nhdsWithin_of_forall fun s hs ↦
      (hle s hs).lt_of_ne (h s hs)⟩)⟩

namespace TauCeti

/-- The left limit at `t` of a single step at time `a` is the value after the step if `a < t`, and
the value before the step otherwise, in particular at the jump time `t = a`. -/
@[simp] theorem leftLim_ite_le {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [TopologicalSpace E] [T2Space E] (a t : ι) [(𝓝[<] t).NeBot] (x y : E) :
    leftLim (fun s ↦ if a ≤ s then x else y) t = if a < t then x else y := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_nhdsLT_mem_Iic_iff t a] with s hs
  simp only [Set.mem_Iic, Set.mem_Iio] at hs
  simp only [hs]

/-- The only jump of a single step from `y` to `x` at time `a` is that of size `x - y` at `a`. -/
theorem ite_le_sub_leftLim {ι E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [TopologicalSpace E] [T2Space E] [AddGroup E] (a t : ι) [(𝓝[<] t).NeBot] (x y : E) :
    (if a ≤ t then x else y) - leftLim (fun s ↦ if a ≤ s then x else y) t =
      if t = a then x - y else 0 := by
  rw [leftLim_ite_le]
  rcases lt_trichotomy t a with h | rfl | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp
  · simp [h, h.le, h.ne']

end TauCeti

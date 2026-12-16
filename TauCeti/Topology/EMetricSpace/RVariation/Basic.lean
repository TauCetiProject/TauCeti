/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.MulAction

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The `r`-variation of a function

For a function `f : α → E` from a linear order to a space with an extended distance, and an
exponent `r : ℝ≥0∞`, the `r`-variation `rEVariationOn r f s` of `f` on a set `s` is

* for `0 < r < ∞`, the supremum over finite monotone sequences `u` in `s` of
  `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹`;
* for `r = ∞`, the oscillation `⨆ x y ∈ s, edist (f x) (f y)`;
* for `r = 0`, the supremum over monotone sequences `t` in `s` of the number of indices `i` with
  `edist (f (t (i + 1))) (f (t i)) ≠ 0`. In an extended metric space these are the indices at
  which the value of `f` changes; for a general `EDist` a point can have nonzero distance to
  itself, so even a constant function can have infinite `0`-variation.

It takes values in `ℝ≥0∞`, so that it is defined for every function. When `E` carries Mathlib's
`[TopologicalSpace E] [WeakPseudoEMetricSpace E]`, which `eVariationOn` requires, the `1`-variation
is the total variation `eVariationOn`. The definition generalizes the `p`-variation of rough path
theory (Lyons–Caruana–Lévy, *Differential Equations Driven by Rough Paths*, Definition 1.5, p. 4),
which is given there for `1 ≤ p < ∞` and paths on an interval, to every exponent `r : ℝ≥0∞`, every
linear order `α` and every `EDist` on `E`.
The definition, its name and the antitonicity in `r` follow Mathlib PR #38055
(`rEVariationOn`).

## Main definitions and results

* `TauCeti.rEVariationOn r f s`: the `r`-variation of `f` on `s`.
* `TauCeti.rEVariationOn_zero`, `TauCeti.rEVariationOn_top`,
  `TauCeti.rEVariationOn_of_ne_zero_of_ne_top`: the three cases of the definition.
* `TauCeti.rEVariationOn.sum_le`: for `0 < r < ∞`, the powered sum
  `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹` of the first `n` increments along a
  monotone sequence `u` in `s` is bounded by the `r`-variation.
* `TauCeti.rEVariationOn_le_iff`: for `0 < r < ∞`, the `r`-variation is at most `C` if and only
  if every such powered sum along a monotone sequence in `s` is at most `C`.
* `TauCeti.rEVariationOn.mono`: the `r`-variation is monotone in the set.
* `TauCeti.rEVariationOn_domRestrict`: the `r`-variation of `f` on `s` is the `r`-variation of the
  restriction of `f` to the subtype `s`.
* `TauCeti.rEVariationOn_const`: the `r`-variation of a constant function vanishes.
* `TauCeti.rEVariationOn_one`: for `[TopologicalSpace E] [WeakPseudoEMetricSpace E]`, the
  `1`-variation is `eVariationOn`.
* `TauCeti.rEVariationOn_anti`: the `r`-variation is antitone in `r ∈ (0, ∞)`; this
  generalizes Lyons–Caruana–Lévy, Lemma 1.6(2), pp. 4–5, stated there for `1 ≤ r` and paths on
  an interval.
* `TauCeti.rEVariationOn_le_eVariationOn`: for `[TopologicalSpace E] [WeakPseudoEMetricSpace E]`
  and every `1 ≤ r`, including the oscillation case `r = ∞`, the `r`-variation is at most the
  total variation.
* `TauCeti.rEVariationOn_inv_le_of_holderOnWith`: an `α`-Hölder path with constant `C` on
  `[a, b]`, `α > 0`, has `1/α`-variation at most `C (b - a) ^ α`.
* `TauCeti.rEVariationOn.edist_le`: for `r ≠ 0`, the distance between two values of `f` on `s` is at
  most the `r`-variation of `f` on `s`.
* `TauCeti.rEVariationOn_le_of_tendsto`: a common variation bound passes to pointwise limits.
* `TauCeti.rEVariationOn.sub_le`, `TauCeti.rEVariationOn.add_le`: for finite `p ≥ 1`, the
  `p`-variation of a difference and of a sum is bounded by the sum of the two variations.
* `TauCeti.rEVariationOn_neg`: the `r`-variation is invariant under negation.
* `TauCeti.rEVariationOn_const_smul`: for `r ≠ 0`, the `r`-variation is absolutely homogeneous.
* `TauCeti.rEVariationOn.edist_le_edist_add`: for `r ≠ 0`, two paths are uniformly close on `s` when
  they are close at one point of `s` and the `r`-variation of their difference on `s` is small.

## Implementation notes

The definition, `rEVariationOn_zero`, `rEVariationOn_top`, `rEVariationOn_of_ne_zero_of_ne_top`,
`rEVariationOn.sum_le`, `rEVariationOn_le_iff`, `rEVariationOn.mono`, `rEVariationOn_domRestrict`
and `rEVariationOn_anti` need only an extended distance `[EDist E]` on `E`. The two comparisons with
`eVariationOn`, `rEVariationOn_one` and `rEVariationOn_le_eVariationOn`, take
`[TopologicalSpace E] [WeakPseudoEMetricSpace E]`, the instances of `eVariationOn`.
-/

public section

open scoped ENNReal

namespace TauCeti

section EDist

variable {α E : Type*} [LinearOrder α] [EDist E]

/-- The `r`-variation of `f` on `s`, in `ℝ≥0∞`. For `0 < r < ∞` it is the supremum over finite
monotone sequences `u` in `s` of `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹`; at
`r = ⊤` it is the oscillation `⨆ x y ∈ s, edist (f x) (f y)`, and at `r = 0` the supremum over
monotone sequences `t` in `s` of the number of indices `i` with
`edist (f (t (i + 1))) (f (t i)) ≠ 0` (in an extended metric space, the indices at which the
value of `f` changes). -/
noncomputable def rEVariationOn (r : ℝ≥0∞) (f : α → E) (s : Set α) : ℝ≥0∞ :=
  if r = 0 then ⨆ p : { t : ℕ → α // Monotone t ∧ ∀ i, t i ∈ s },
    ((Function.support fun i : ℕ ↦ edist (f (p.val (i + 1))) (f (p.val i))).encard : ℝ≥0∞)
  else if r = ⊤ then ⨆ j : s × s, edist (f j.1) (f j.2)
  else ⨆ p : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
    (∑ i ∈ Finset.range p.1, edist (f (p.2.val (i + 1))) (f (p.2.val i)) ^ r.toReal) ^ r.toReal⁻¹

/-- The `0`-variation is the supremum over monotone sequences `t` in `s` of the number of indices
`i` with `edist (f (t (i + 1))) (f (t i)) ≠ 0`. -/
theorem rEVariationOn_zero (f : α → E) (s : Set α) :
    rEVariationOn 0 f s = ⨆ p : { t : ℕ → α // Monotone t ∧ ∀ i, t i ∈ s },
      ((Function.support fun i : ℕ ↦ edist (f (p.val (i + 1))) (f (p.val i))).encard : ℝ≥0∞) := by
  simp [rEVariationOn]

/-- The `⊤`-variation is the oscillation `⨆ x y ∈ s, edist (f x) (f y)`. -/
theorem rEVariationOn_top (f : α → E) (s : Set α) :
    rEVariationOn ⊤ f s = ⨆ j : s × s, edist (f j.1) (f j.2) := by
  simp [rEVariationOn]

/-- For `0 < r < ∞`, the `r`-variation is the supremum over finite monotone sequences `u` in `s`
of the powered sum `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹` of the first `n`
increments of `f` along `u`. -/
theorem rEVariationOn_of_ne_zero_of_ne_top {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    (s : Set α) :
    rEVariationOn r f s = ⨆ p : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
      (∑ i ∈ Finset.range p.1, edist (f (p.2.val (i + 1))) (f (p.2.val i)) ^ r.toReal) ^
        r.toReal⁻¹ := by
  simp [rEVariationOn, hr, hr']

/-- For `0 < r < ∞`, the powered sum `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹` of
the first `n` increments of `f` along a monotone sequence `u` in `s` is at most the
`r`-variation of `f` on `s`. -/
theorem rEVariationOn.sum_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E) {s : Set α}
    (n : ℕ) {u : ℕ → α} (hu : Monotone u) (us : ∀ i, u i ∈ s) :
    (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r.toReal) ^ r.toReal⁻¹ ≤
      rEVariationOn r f s := by
  rw [rEVariationOn_of_ne_zero_of_ne_top hr hr']
  exact le_iSup_of_le (n, ⟨u, hu, us⟩) le_rfl

/-- For `0 < r < ∞`, the `r`-variation of `f` on `s` is at most `C` if and only if the powered
sum `(∑ i < n, edist (f (u (i + 1))) (f (u i)) ^ r) ^ r⁻¹` of the first `n` increments of `f`
along every monotone sequence `u` in `s` is at most `C`, for every `n`. -/
theorem rEVariationOn_le_iff {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {f : α → E} {s : Set α}
    {C : ℝ≥0∞} :
    rEVariationOn r f s ≤ C ↔ ∀ (n : ℕ) (u : ℕ → α), Monotone u → (∀ i, u i ∈ s) →
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r.toReal) ^ r.toReal⁻¹ ≤ C := by
  rw [rEVariationOn_of_ne_zero_of_ne_top hr hr', iSup_le_iff]
  exact ⟨fun h n u hu us ↦ h (n, ⟨u, hu, us⟩),
    fun h p ↦ h p.1 p.2.val p.2.property.1 p.2.property.2⟩

/-- The `r`-variation is monotone in the set. -/
theorem rEVariationOn.mono (r : ℝ≥0∞) (f : α → E) {s t : Set α} (hst : t ⊆ s) :
    rEVariationOn r f t ≤ rEVariationOn r f s := by
  unfold rEVariationOn
  split_ifs
  · exact iSup_le fun p ↦ le_iSup_of_le ⟨p.val, p.property.1, fun i ↦ hst (p.property.2 i)⟩ le_rfl
  · exact iSup_le fun j ↦
      le_iSup_of_le (⟨⟨j.1, hst j.1.property⟩, ⟨j.2, hst j.2.property⟩⟩ : s × s) le_rfl
  · exact iSup_le fun p ↦
      le_iSup_of_le (p.1, ⟨p.2.val, p.2.property.1, fun i ↦ hst (p.2.property.2 i)⟩) le_rfl

/-- The `r`-variation of `f` on `s` is the `r`-variation of the restriction of `f` to the subtype
`s`. -/
@[simp]
theorem rEVariationOn_domRestrict (r : ℝ≥0∞) (f : α → E) (s : Set α) :
    rEVariationOn r (s.domRestrict f) Set.univ = rEVariationOn r f s := by
  unfold rEVariationOn
  split_ifs
  · exact le_antisymm
      (iSup_le fun p ↦ le_iSup_of_le ⟨fun i ↦ p.val i, p.property.1, fun i ↦ (p.val i).property⟩
        le_rfl)
      (iSup_le fun p ↦ le_iSup_of_le ⟨fun i ↦ ⟨p.val i, p.property.2 i⟩, p.property.1,
        fun _ ↦ Set.mem_univ _⟩ le_rfl)
  · exact le_antisymm (iSup_le fun j ↦ le_iSup_of_le (j.1.val, j.2.val) le_rfl)
      (iSup_le fun j ↦ le_iSup_of_le (⟨j.1, Set.mem_univ _⟩, ⟨j.2, Set.mem_univ _⟩) le_rfl)
  · exact le_antisymm
      (iSup_le fun p ↦ le_iSup_of_le
        (p.1, ⟨fun i ↦ p.2.val i, p.2.property.1, fun i ↦ (p.2.val i).property⟩) le_rfl)
      (iSup_le fun p ↦ le_iSup_of_le
        (p.1, ⟨fun i ↦ ⟨p.2.val i, p.2.property.2 i⟩, p.2.property.1, fun _ ↦ Set.mem_univ _⟩)
        le_rfl)

/-- **Monotonicity in the exponent.** For `0 < r ≤ r' < ∞`, the `r'`-variation is at most the
`r`-variation. This generalizes Lyons–Caruana–Lévy, Lemma 1.6(2), pp. 4–5, which is stated
for `1 ≤ r` and paths on an interval. -/
theorem rEVariationOn_anti {r r' : ℝ≥0∞} (hr : r ≠ 0) (hrr' : r ≤ r') (hr' : r' ≠ ⊤)
    (f : α → E) (s : Set α) : rEVariationOn r' f s ≤ rEVariationOn r f s := by
  have hr'0 : r' ≠ 0 := (pos_iff_ne_zero.2 hr |>.trans_le hrr').ne'
  have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top hr' hrr'
  rw [rEVariationOn_le_iff hr'0 hr']
  intro n u hu us
  -- The powered sum `(∑ i, a i ^ r) ^ r⁻¹` of a finite family is antitone in `r > 0`.
  have h := ENNReal.rpow_sum_rpow_le (Finset.range n)
    (fun i ↦ edist (f (u (i + 1))) (f (u i))) (ENNReal.toReal_pos hr hrtop)
    (ENNReal.toReal_mono hr' hrr')
  rw [one_div, one_div] at h
  exact h.trans (rEVariationOn.sum_le hr hrtop f n hu us)

end EDist

section WeakPseudoEMetricSpace

variable {α E : Type*} [LinearOrder α] [TopologicalSpace E] [WeakPseudoEMetricSpace E]

/-- The `1`-variation is Mathlib's total variation `eVariationOn`. -/
@[simp]
theorem rEVariationOn_one (f : α → E) (s : Set α) : rEVariationOn 1 f s = eVariationOn f s := by
  simp [rEVariationOn, eVariationOn]

/-- For `1 ≤ r`, the `r`-variation is at most the total variation `eVariationOn`. -/
theorem rEVariationOn_le_eVariationOn {r : ℝ≥0∞} (hr : 1 ≤ r) (f : α → E) (s : Set α) :
    rEVariationOn r f s ≤ eVariationOn f s := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top]
    exact iSup_le fun j ↦ eVariationOn.edist_le f j.1.property j.2.property
  · exact rEVariationOn_one f s ▸ rEVariationOn_anti one_ne_zero hr hr' f s

end WeakPseudoEMetricSpace

open Set
open Filter Topology
open scoped NNReal

/-- The `r`-variation of a constant function vanishes. -/
@[simp]
theorem rEVariationOn_const {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] (r : ℝ≥0∞)
    (c : E) (s : Set α) : rEVariationOn r (fun _ ↦ c) s = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [rEVariationOn_zero]
  rcases eq_or_ne r ⊤ with rfl | hr'
  · simp [rEVariationOn_top]
  · simp [rEVariationOn_of_ne_zero_of_ne_top hr hr', ENNReal.toReal_pos hr hr']

/-- For `r ≠ 0`, the distance between two values of `f` on `s` is at most the `r`-variation of `f`
on `s`. -/
theorem rEVariationOn.edist_le {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] {r : ℝ≥0∞}
    (hr : r ≠ 0) (f : α → E) {s : Set α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    edist (f x) (f y) ≤ rEVariationOn r f s := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top]
    exact le_iSup_of_le (⟨x, hx⟩, ⟨y, hy⟩) le_rfl
  wlog hxy : y ≤ x generalizing x y
  · rw [edist_comm]
    exact this hy hx (le_of_not_ge hxy)
  have hr0 : r.toReal ≠ 0 := (ENNReal.toReal_pos hr hr').ne'
  -- The sequence `y, x, x, …` has one nonzero increment.
  have h := rEVariationOn.sum_le hr hr' f 1 (u := fun i ↦ if i = 0 then y else x)
    (fun i j hij ↦ by dsimp only; split_ifs <;> first | exact le_rfl | exact hxy | omega)
    (fun i ↦ by split_ifs <;> assumption)
  simpa [ENNReal.rpow_rpow_inv hr0] using h

/-- For `r ≠ 0`, a bound on variation passes to a pointwise limit. In particular, bounded families
of paths cannot acquire larger variation in the limit. -/
theorem rEVariationOn_le_of_tendsto {α E ι : Type*} [LinearOrder α] [PseudoEMetricSpace E]
    {l : Filter ι} [NeBot l] {r : ℝ≥0∞} (hr : r ≠ 0)
    {f : ι → α → E} {g : α → E} {s : Set α} {C : ℝ≥0∞}
    (hlim : ∀ x ∈ s, Tendsto (fun i ↦ f i x) l (𝓝 (g x)))
    (hbound : ∀ᶠ i in l, rEVariationOn r (f i) s ≤ C) : rEVariationOn r g s ≤ C := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top]
    exact iSup_le fun j ↦ le_of_tendsto ((hlim _ j.1.property).edist (hlim _ j.2.property))
      (hbound.mono fun i hi ↦ (rEVariationOn.edist_le hr _ j.1.property j.2.property).trans hi)
  rw [rEVariationOn_le_iff hr hr']
  intro n u hu hus
  have hsum := tendsto_finsetSum (Finset.range n) fun j _ ↦
    ((hlim _ (hus (j + 1))).edist (hlim _ (hus j))).ennrpow_const r.toReal
  apply le_of_tendsto (hsum.ennrpow_const r.toReal⁻¹)
  filter_upwards [hbound] with i hi
  exact (rEVariationOn.sum_le hr hr' (f i) n hu hus).trans hi

/-- The variation of the difference of two paths is at most the sum of their variations,
for every finite exponent at least one. -/
theorem rEVariationOn.sub_le {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {p : ℝ≥0} (hp : 1 ≤ p) (f g : α → E) (s : Set α) :
    rEVariationOn (p : ℝ≥0∞) (fun x ↦ f x - g x) s ≤
      rEVariationOn (p : ℝ≥0∞) f s + rEVariationOn (p : ℝ≥0∞) g s := by
  have hp' : (1 : ℝ) ≤ p := hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp'
  have hr : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [rEVariationOn_le_iff hr ENNReal.coe_ne_top]
  intro n u hu hus
  simp only [ENNReal.coe_toReal]
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1)) - g (u (i + 1)))
          (f (u i) - g (u i)) ^ (p : ℝ)) ^ (p : ℝ)⁻¹
      ≤ (∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) +
          edist (g (u (i + 1))) (g (u i))) ^ (p : ℝ)) ^ (p : ℝ)⁻¹ := by
        gcongr with i _
        exact edist_vsub_vsub_le (f (u (i + 1))) (g (u (i + 1))) (f (u i)) (g (u i))
    _ ≤ (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ (p : ℝ)) ^ (p : ℝ)⁻¹ +
        (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ (p : ℝ)) ^ (p : ℝ)⁻¹ := by
      simpa only [one_div] using ENNReal.Lp_add_le (Finset.range n)
        (fun i ↦ edist (f (u (i + 1))) (f (u i)))
        (fun i ↦ edist (g (u (i + 1))) (g (u i))) hp'
    _ ≤ _ := add_le_add (rEVariationOn.sum_le hr ENNReal.coe_ne_top f n hu hus)
      (rEVariationOn.sum_le hr ENNReal.coe_ne_top g n hu hus)

/-- The `r`-variation is invariant under negation. -/
@[simp]
theorem rEVariationOn_neg {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E] (r : ℝ≥0∞)
    (f : α → E) (s : Set α) : rEVariationOn r (fun x ↦ -f x) s = rEVariationOn r f s := by
  simp only [rEVariationOn, edist_neg_neg]

/-- For finite `p ≥ 1`, the `p`-variation of a sum is bounded by the sum of the variations. -/
theorem rEVariationOn.add_le {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {p : ℝ≥0} (hp : 1 ≤ p) (f g : α → E) (s : Set α) :
    rEVariationOn p (fun x ↦ f x + g x) s ≤ rEVariationOn p f s + rEVariationOn p g s := by
  simpa using rEVariationOn.sub_le hp f (fun x ↦ -g x) s

/-- For `r ≠ 0` the `r`-variation is absolutely homogeneous: `V_r(c f; s) = ‖c‖ V_r(f; s)`. -/
theorem rEVariationOn_const_smul {α E 𝕜 : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E] {r : ℝ≥0∞} (hr : r ≠ 0) (c : 𝕜)
    (f : α → E) (s : Set α) :
    rEVariationOn r (fun x ↦ c • f x) s = ‖c‖₊ * rEVariationOn r f s := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · simp only [rEVariationOn_top, edist_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_iSup]
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  simp only [rEVariationOn_of_ne_zero_of_ne_top hr hr', edist_smul₀, ENNReal.smul_def,
    smul_eq_mul, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ENNReal.rpow_rpow_inv hr0.ne']

/-- For `r ≠ 0`, the distance between two paths at a point of `s` is at most their distance at a
base point `a ∈ s` plus the `r`-variation of their difference on `s`. Hence paths that are close for
`edist (f a) (g a) + rEVariationOn r (f - g) s` are uniformly close on `s`. -/
theorem rEVariationOn.edist_le_edist_add {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {r : ℝ≥0∞} (hr : r ≠ 0) (f g : α → E) {s : Set α} {a x : α} (ha : a ∈ s) (hx : x ∈ s) :
    edist (f x) (g x) ≤ edist (f a) (g a) + rEVariationOn r (fun y ↦ f y - g y) s := by
  calc edist (f x) (g x) = edist (f x - g x) 0 := by simp [eDist_eq_eNorm_sub]
    _ ≤ edist (f x - g x) (f a - g a) + edist (f a - g a) 0 := edist_triangle _ _ _
    _ ≤ rEVariationOn r (fun y ↦ f y - g y) s + edist (f a) (g a) :=
      add_le_add (rEVariationOn.edist_le hr (fun y ↦ f y - g y) hx ha)
        (by simp [eDist_eq_eNorm_sub])
    _ = edist (f a) (g a) + rEVariationOn r (fun y ↦ f y - g y) s := add_comm _ _

/-- **Hölder paths have finite variation.** An `α`-Hölder path `X` with constant `C` on `[a, b]`,
`α > 0`, has `1/α`-variation on `[a, b]` at most `C (b - a) ^ α`. -/
theorem rEVariationOn_inv_le_of_holderOnWith {E : Type*} [PseudoEMetricSpace E] {a b : ℝ}
    {C α : ℝ≥0} (hα : 0 < α) {X : ℝ → E} (hX : HolderOnWith C α X (Icc a b)) :
    rEVariationOn ((α⁻¹ : ℝ≥0) : ℝ≥0∞) X (Icc a b) ≤ C * ENNReal.ofReal ((b - a) ^ (α : ℝ)) := by
  have hα' : (0 : ℝ) < α := hα
  have hr0 : ((α⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simpa using hα.ne'
  have hreal : ((α⁻¹ : ℝ≥0) : ℝ≥0∞).toReal = (α : ℝ)⁻¹ := by simp
  rw [rEVariationOn_le_iff hr0 ENNReal.coe_ne_top]
  intro n u hu us
  rw [hreal, inv_inv]
  have hab : a ≤ b := (us 0).1.trans (us 0).2
  have hstep (i : ℕ) : 0 ≤ u (i + 1) - u i := sub_nonneg.2 (hu (Nat.le_succ i))
  have hterm (i : ℕ) : edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹ ≤
      (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u (i + 1) - u i) := by
    calc edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹
        ≤ ((C : ℝ≥0∞) * edist (u (i + 1)) (u i) ^ (α : ℝ)) ^ (α : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow (hX _ (us _) _ (us _)) (inv_nonneg.2 hα'.le)
      _ = (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * edist (u (i + 1)) (u i) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα'.le), ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hα'.ne', ENNReal.rpow_one]
      _ = _ := by rw [edist_dist, Real.dist_eq, abs_of_nonneg (hstep i)]
  have hsum : ∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹ ≤
      (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (b - a) := by
    calc ∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹
        ≤ ∑ i ∈ Finset.range n, (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u (i + 1) - u i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (u n - u 0) := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hstep i,
            Finset.sum_range_sub u]
      _ ≤ _ := by
          gcongr _ * ENNReal.ofReal ?_
          linarith [(us n).2, (us 0).1]
  calc (∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ (α : ℝ)⁻¹) ^ (α : ℝ)
      ≤ ((C : ℝ≥0∞) ^ (α : ℝ)⁻¹ * ENNReal.ofReal (b - a)) ^ (α : ℝ) :=
        ENNReal.rpow_le_rpow hsum hα'.le
    _ = C * ENNReal.ofReal ((b - a) ^ (α : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα'.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα'.ne',
          ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) hα'.le]

end TauCeti

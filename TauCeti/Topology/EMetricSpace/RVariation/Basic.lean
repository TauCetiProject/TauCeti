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
* `TauCeti.rEVariationOn_rpow_eq_iSup`, `TauCeti.rEVariationOn.sum_rpow_le`,
  `TauCeti.rEVariationOn_rpow_le_iff`: for `0 < r < ∞`, the `r`-th power of the `r`-variation as
  the supremum of increment `r`-th power sums.
* `TauCeti.rEVariationOn.mono`, `TauCeti.rEVariationOn.eq_of_eqOn`, `TauCeti.rEVariationOn.empty`,
  `TauCeti.rEVariationOn.subsingleton`: monotonicity in the set, congruence, and vanishing on the
  empty set and on subsingletons.
* `TauCeti.rEVariationOn_domRestrict`: the `r`-variation of `f` on `s` is the `r`-variation of the
  restriction of `f` to the subtype `s`.
* `TauCeti.rEVariationOn_const`, `TauCeti.rEVariationOn_zero_fun`: the `r`-variation of a
  constant function, in particular of the zero function, vanishes.
* `TauCeti.rEVariationOn_one`: for `[TopologicalSpace E] [WeakPseudoEMetricSpace E]`, the
  `1`-variation is `eVariationOn`.
* `TauCeti.rEVariationOn_anti`: the `r`-variation is antitone in `r ∈ (0, ∞)`; this
  generalizes Lyons–Caruana–Lévy, Lemma 1.6(2), pp. 4–5, stated there for `1 ≤ r` and paths on
  an interval.
* `TauCeti.rEVariationOn.rpow_add_le_union`, `TauCeti.rEVariationOn.rpow_Icc_add_Icc_le`: for
  `0 < r < ∞`, superadditivity of the `r`-th power of the `r`-variation.
* `TauCeti.rEVariationOn.comp_eq_of_monotoneOn`, `TauCeti.rEVariationOn.comp_eq_of_antitoneOn`,
  `TauCeti.rEVariationOn.comp_ofDual`: invariance of the `r`-variation under monotone and antitone
  reparametrizations: the `r`-variation of `f ∘ φ` on `t` is the `r`-variation of `f` on `φ '' t`.
* `TauCeti.rEVariationOn_le_eVariationOn`: for `[TopologicalSpace E] [WeakPseudoEMetricSpace E]`
  and every `1 ≤ r`, including the oscillation case `r = ∞`, the `r`-variation is at most the
  total variation.
* `TauCeti.rEVariationOn.edist_le_of_le`, `TauCeti.rEVariationOn.edist_le`,
  `TauCeti.rEVariationOn_top_le`: for `r ≠ 0`, the distance between two ordered values of `f` on
  `s` (between any two values in a weak extended pseudometric space), and the oscillation of `f`
  on `s`, are at most the `r`-variation of `f` on `s`.
* `TauCeti.rEVariationOn_le_of_tendsto`: a common variation bound passes to pointwise limits.
* `TauCeti.rEVariationOn.sub_le`, `TauCeti.rEVariationOn.add_le`: for finite `p ≥ 1`, the
  `p`-variation of a difference and of a sum is bounded by the sum of the two variations.
* `TauCeti.rEVariationOn_neg`: the `r`-variation is invariant under negation.
* `TauCeti.rEVariationOn_const_smul`: for `r ≠ 0`, the `r`-variation is absolutely homogeneous.
* `TauCeti.rEVariationOn.edist_le_edist_add`: for `r ≠ 0`, two paths are uniformly close on `s` when
  they are close at one point of `s` and the `r`-variation of their difference on `s` is small.

## Implementation notes

The definition, `rEVariationOn_zero`, `rEVariationOn_top`, `rEVariationOn_of_ne_zero_of_ne_top`,
`rEVariationOn.sum_le`, `rEVariationOn_le_iff`, `rEVariationOn_rpow_eq_iSup`, `rEVariationOn.mono`,
`rEVariationOn_domRestrict`, `rEVariationOn.rpow_add_le_union`,
`rEVariationOn.comp_eq_of_monotoneOn`, `rEVariationOn_anti` and the bound
`rEVariationOn.edist_le_of_le` of the distance between two ordered values need only an extended
distance `[EDist E]` on `E`. `rEVariationOn.subsingleton` additionally needs the distance to
vanish on the diagonal (`edist_self`), and `rEVariationOn.edist_le`, `rEVariationOn_top_le` and the
reparametrization by antitone maps need its symmetry (`edist_comm`); these and the two comparisons
with `eVariationOn`, `rEVariationOn_one` and `rEVariationOn_le_eVariationOn`, take
`[TopologicalSpace E] [WeakPseudoEMetricSpace E]`, the instances of `eVariationOn`.

The proofs of `rEVariationOn.rpow_add_le_union`, `rEVariationOn.comp_le_of_antitoneOn`,
`rEVariationOn.comp_eq_of_monotoneOn`, `rEVariationOn.comp_eq_of_antitoneOn` and
`rEVariationOn.comp_ofDual` follow Mathlib's proofs of `eVariationOn.add_le_union`,
`eVariationOn.comp_le_of_antitoneOn`, `eVariationOn.comp_eq_of_monotoneOn`,
`eVariationOn.comp_eq_of_antitoneOn` and `eVariationOn.comp_ofDual`.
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

/-- For `0 < r < ∞`, the `r`-th power of the `r`-variation is the supremum over finite monotone
sequences in `s` of the sum of `r`-th powers of increments. -/
theorem rEVariationOn_rpow_eq_iSup {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E) (s : Set α) :
    rEVariationOn r f s ^ r.toReal =
      ⨆ p : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
        ∑ i ∈ Finset.range p.1, edist (f (p.2.val (i + 1))) (f (p.2.val i)) ^ r.toReal := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  rw [rEVariationOn_of_ne_zero_of_ne_top hr hr', ENNReal.iSup_rpow_of_pos hrpos]
  refine iSup_congr fun p ↦ ?_
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hrpos.ne', ENNReal.rpow_one]

/-- For `0 < r < ∞`, the sum of `r`-th powers of the first `n` increments of `f` along a monotone
sequence `u` in `s` is at most the `r`-th power of the `r`-variation of `f` on `s`. -/
theorem rEVariationOn.sum_rpow_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E) {s : Set α}
    (n : ℕ) {u : ℕ → α} (hu : Monotone u) (us : ∀ i, u i ∈ s) :
    ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r.toReal ≤
      rEVariationOn r f s ^ r.toReal := by
  rw [rEVariationOn_rpow_eq_iSup hr hr']
  exact le_iSup_of_le (n, ⟨u, hu, us⟩) le_rfl

/-- For `0 < r < ∞`, the `r`-th power of the `r`-variation of `f` on `s` is at most `C` if and only
if the sum of `r`-th powers of increments along every finite monotone sequence in `s` is at most
`C`. -/
theorem rEVariationOn_rpow_le_iff {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) {f : α → E} {s : Set α}
    {C : ℝ≥0∞} :
    rEVariationOn r f s ^ r.toReal ≤ C ↔ ∀ (n : ℕ) (u : ℕ → α), Monotone u → (∀ i, u i ∈ s) →
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r.toReal ≤ C := by
  rw [rEVariationOn_rpow_eq_iSup hr hr', iSup_le_iff]
  exact ⟨fun h n u hu us ↦ h (n, ⟨u, hu, us⟩),
    fun h p ↦ h p.1 p.2.val p.2.property.1 p.2.property.2⟩

/-- The `r`-variation depends only on the values of `f` on `s`. -/
theorem rEVariationOn.eq_of_eqOn (r : ℝ≥0∞) {f g : α → E} {s : Set α} (h : Set.EqOn f g s) :
    rEVariationOn r f s = rEVariationOn r g s := by
  unfold rEVariationOn
  split_ifs
  · refine iSup_congr fun p ↦ ?_
    simp_rw [h (p.property.2 _)]
  · refine iSup_congr fun j ↦ ?_
    rw [h j.1.property, h j.2.property]
  · refine iSup_congr fun p ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h (p.2.property.2 _), h (p.2.property.2 _)]

/-- The `r`-variation on the empty set is `0`. -/
@[simp]
theorem rEVariationOn.empty (r : ℝ≥0∞) (f : α → E) : rEVariationOn r f ∅ = 0 := by
  unfold rEVariationOn
  split_ifs
  · exact le_antisymm (iSup_le fun p ↦ (p.property.2 0).elim) bot_le
  · exact le_antisymm (iSup_le fun j ↦ j.1.property.elim) bot_le
  · exact le_antisymm (iSup_le fun p ↦ (p.2.property.2 0).elim) bot_le

/-- For `r ≠ 0`, the `r`-variation on `s` dominates `edist (f y) (f x)` for ordered `x ≤ y` in `s`.
-/
theorem rEVariationOn.edist_le_of_le {r : ℝ≥0∞} (hr : r ≠ 0) (f : α → E) {s : Set α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) : edist (f y) (f x) ≤ rEVariationOn r f s := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top]
    exact le_iSup_of_le (⟨y, hy⟩, ⟨x, hx⟩) le_rfl
  · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
    let u : ℕ → α := fun i ↦ if i = 0 then x else y
    have hu : Monotone u := fun i j hij ↦ by
      dsimp [u]
      split_ifs <;> first | exact le_rfl | exact hxy | omega
    have hus : ∀ i, u i ∈ s := fun i ↦ by dsimp [u]; split_ifs <;> assumption
    have h := rEVariationOn.sum_le hr hr' f 1 hu hus
    simpa [u, ← ENNReal.rpow_mul, hrpos.ne'] using h

/-- **Superadditivity of the `r`-th power of the `r`-variation.** If every point of `s` is at most
every point of `t`, then the sum of the `r`-th powers of the `r`-variations on `s` and `t` is at
most the `r`-th power of the `r`-variation on `s ∪ t`, for `0 < r < ∞`. -/
theorem rEVariationOn.rpow_add_le_union {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s t : Set α} (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    rEVariationOn r f s ^ r.toReal + rEVariationOn r f t ^ r.toReal ≤
      rEVariationOn r f (s ∪ t) ^ r.toReal := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  by_cases hs : s = ∅
  · simp [hs, ENNReal.zero_rpow_of_pos hrpos]
  by_cases ht : t = ∅
  · simp [ht, ENNReal.zero_rpow_of_pos hrpos]
  obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.1 hs
  obtain ⟨y₀, hy₀⟩ := Set.ne_empty_iff_nonempty.1 ht
  have : Nonempty (ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s }) :=
    ⟨(0, ⟨fun _ ↦ x₀, monotone_const, fun _ ↦ hx₀⟩)⟩
  have : Nonempty (ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ t }) :=
    ⟨(0, ⟨fun _ ↦ y₀, monotone_const, fun _ ↦ hy₀⟩)⟩
  rw [rEVariationOn_rpow_eq_iSup hr hr' f s, rEVariationOn_rpow_eq_iSup hr hr' f t]
  refine ENNReal.iSup_add_iSup_le ?_
  rintro ⟨n, ⟨u, hu, us⟩⟩ ⟨m, ⟨v, hv, vt⟩⟩
  let w : ℕ → α := fun i ↦ if i ≤ n then u i else v (i - (n + 1))
  have hw : Monotone w := fun i j hij ↦ by
    dsimp only [w]; split_ifs with hi hj hj
    · exact hu hij
    · exact h _ (us i) _ (vt _)
    · omega
    · exact hv (by omega)
  have hws : ∀ i, w i ∈ s ∪ t := fun i ↦ by
    dsimp only [w]; split_ifs; exacts [Or.inl (us i), Or.inr (vt _)]
  have h1 : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ r.toReal =
      ∑ i ∈ Finset.range n, edist (f (w (i + 1))) (f (w i)) ^ r.toReal :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [w, hi.le, Nat.succ_le_of_lt hi]
  have h2 : ∑ i ∈ Finset.range m, edist (f (v (i + 1))) (f (v i)) ^ r.toReal =
      ∑ i ∈ Finset.Ico (n + 1) (n + 1 + m), edist (f (w (i + 1))) (f (w i)) ^ r.toReal := by
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1' : ¬(n + 1 + i ≤ n) := by omega
    have h2' : ¬(n + 1 + i + 1 ≤ n) := by omega
    have e2' : n + 1 + i + 1 - (n + 1) = i + 1 := by omega
    simp [w, h1', h2', e2']
  rw [h1, h2, ← Finset.sum_union (Finset.disjoint_left.2 fun i h₁ h₂ ↦ by
    rw [Finset.mem_range] at h₁; rw [Finset.mem_Ico] at h₂; omega)]
  refine (Finset.sum_le_sum_of_subset fun i hi ↦ ?_).trans
    (rEVariationOn.sum_rpow_le hr hr' f (n + 1 + m) hw hws)
  simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega

/-- Superadditivity of the `r`-th power of the `r`-variation on adjacent closed intervals, for
`0 < r < ∞`. -/
theorem rEVariationOn.rpow_Icc_add_Icc_le {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ⊤) (f : α → E)
    {s u t : α} (hsu : s ≤ u) (hut : u ≤ t) :
    rEVariationOn r f (Set.Icc s u) ^ r.toReal + rEVariationOn r f (Set.Icc u t) ^ r.toReal ≤
      rEVariationOn r f (Set.Icc s t) ^ r.toReal := by
  rw [← Set.Icc_union_Icc_eq_Icc hsu hut]
  exact rEVariationOn.rpow_add_le_union hr hr' f fun _ hx _ hy ↦ hx.2.trans hy.1

/-- Precomposing with a monotone map cannot increase the `r`-variation. -/
theorem rEVariationOn.comp_le_of_monotoneOn {β : Type*} [LinearOrder β] (r : ℝ≥0∞) (f : α → E)
    {s : Set α} {t : Set β} (φ : β → α) (hφ : MonotoneOn φ t) (φst : Set.MapsTo φ t s) :
    rEVariationOn r (f ∘ φ) t ≤ rEVariationOn r f s := by
  unfold rEVariationOn
  split_ifs
  · refine iSup_le fun p ↦ le_iSup_of_le
      ⟨φ ∘ p.val, fun i j hij ↦ hφ (p.property.2 i) (p.property.2 j) (p.property.1 hij),
        fun i ↦ φst (p.property.2 i)⟩ le_rfl
  · refine iSup_le fun j ↦ le_iSup_of_le (⟨φ j.1.val, φst j.1.property⟩,
      ⟨φ j.2.val, φst j.2.property⟩) le_rfl
  · refine iSup_le fun p ↦ le_iSup_of_le (p.1, ⟨φ ∘ p.2.val,
      fun i j hij ↦ hφ (p.2.property.2 i) (p.2.property.2 j) (p.2.property.1 hij),
      fun i ↦ φst (p.2.property.2 i)⟩) le_rfl

/-- **Reparametrization invariance**: if `φ` is monotone on `t`, the `r`-variation of `f ∘ φ` on
`t` equals the `r`-variation of `f` on the image `φ '' t` (Lyons–Caruana–Lévy, Lemma 1.6,
pp. 4–5). -/
theorem rEVariationOn.comp_eq_of_monotoneOn {β : Type*} [LinearOrder β] (r : ℝ≥0∞) (f : α → E)
    {t : Set β} (φ : β → α) (hφ : MonotoneOn φ t) :
    rEVariationOn r (f ∘ φ) t = rEVariationOn r f (φ '' t) := by
  refine le_antisymm (rEVariationOn.comp_le_of_monotoneOn r f φ hφ (Set.mapsTo_image φ t)) ?_
  cases isEmpty_or_nonempty β
  · simp [Set.eq_empty_of_isEmpty]
  let ψ := φ.invFunOn t
  have ψφs : Set.EqOn (φ ∘ ψ) id (φ '' t) := (Set.surjOn_image φ t).rightInvOn_invFunOn
  have ψts : Set.MapsTo ψ (φ '' t) t := (Set.surjOn_image φ t).mapsTo_invFunOn
  have hψ : MonotoneOn ψ (φ '' t) := Function.monotoneOn_of_rightInvOn_of_mapsTo hφ ψφs ψts
  have hfg : Set.EqOn ((f ∘ φ) ∘ ψ) f (φ '' t) := fun x hx ↦ congrArg f (ψφs hx)
  rw [← rEVariationOn.eq_of_eqOn r hfg]
  exact rEVariationOn.comp_le_of_monotoneOn r (f ∘ φ) ψ hψ ψts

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

/-- The `r`-variation on a subsingleton set is `0`. -/
@[simp]
theorem rEVariationOn.subsingleton (r : ℝ≥0∞) (f : α → E) {s : Set α} (hs : s.Subsingleton) :
    rEVariationOn r f s = 0 := by
  unfold rEVariationOn
  split_ifs with hr hr'
  · refine le_antisymm (iSup_le fun p ↦ ?_) bot_le
    have hsup : (Function.support fun i : ℕ ↦ edist (f (p.val (i + 1))) (f (p.val i))) = ∅ := by
      ext i; simp [hs (p.property.2 (i + 1)) (p.property.2 i)]
    simp [hsup]
  · refine le_antisymm (iSup_le fun j ↦ ?_) bot_le
    simp [hs j.1.property j.2.property]
  · have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr hr'
    refine le_antisymm (iSup_le fun p ↦ ?_) bot_le
    have hsum :
        ∑ i ∈ Finset.range p.1, edist (f (p.2.val (i + 1))) (f (p.2.val i)) ^ r.toReal = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hs (p.2.property.2 (i + 1)) (p.2.property.2 i), edist_self,
          ENNReal.zero_rpow_of_pos hrpos]
    rw [hsum, ENNReal.zero_rpow_of_pos (inv_pos.2 hrpos)]

/-- Any finite subset of jump indices of a monotone sequence composed with an antitone map has
cardinality bounded by the `0`-variation on the image set. -/
private theorem card_le_rEVariationOn_zero_of_antitoneOn {β : Type*} [LinearOrder β] (f : α → E)
    {s : Set α} {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t) (φst : Set.MapsTo φ t s)
    {u : ℕ → β} (hu : Monotone u) (ut : ∀ i, u i ∈ t) {F : Finset ℕ}
    (hF : ∀ i ∈ F, edist (f (φ (u (i + 1)))) (f (φ (u i))) ≠ 0) :
    (F.card : ℝ≥0∞) ≤ rEVariationOn 0 f s := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp
  set M := F.max' hne + 1
  -- Reading `u` backwards through `φ` gives a monotone sequence: `i ↦ M - i` is antitone.
  let v : ℕ → α := fun i ↦ φ (u (M - i))
  have hv : Monotone v := fun i j hij ↦ hφ (ut _) (ut _) (hu (Nat.sub_le_sub_left hij M))
  have hvs : ∀ i, v i ∈ s := fun i ↦ φst (ut _)
  have hinj : Set.InjOn (fun j ↦ M - 1 - j) (F : Set ℕ) := fun a ha b hb hab ↦ by
    dsimp only at hab
    have haM : a ≤ M - 1 := F.le_max' a ha
    have hbM : b ≤ M - 1 := F.le_max' b hb
    omega
  have hsub : (F.image (fun j ↦ M - 1 - j) : Set ℕ) ⊆
      Function.support fun i : ℕ ↦ edist (f (v (i + 1))) (f (v i)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hjM : j ≤ M - 1 := F.le_max' j hj
    have e3 : M - (M - 1 - j + 1) = j := by omega
    have e4 : M - (M - 1 - j) = j + 1 := by omega
    simp only [Function.mem_support, v, e3, e4]
    rw [edist_comm]
    exact hF j hj
  calc (F.card : ℝ≥0∞) = ((F.image (fun j ↦ M - 1 - j)).card : ℝ≥0∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ = (((F.image (fun j ↦ M - 1 - j) : Set ℕ).encard : ℕ∞) : ℝ≥0∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard]; norm_cast
    _ ≤ (((Function.support fun i : ℕ ↦ edist (f (v (i + 1))) (f (v i))).encard : ℕ∞) :
        ℝ≥0∞) := by gcongr
    _ ≤ rEVariationOn 0 f s := by
        rw [rEVariationOn_zero]
        exact le_iSup_of_le ⟨v, hv, hvs⟩ le_rfl

/-- Precomposing with an antitone map cannot increase the `0`-variation (jump count). -/
private theorem comp_le_of_antitoneOn_zero {β : Type*} [LinearOrder β] (f : α → E)
    {s : Set α} {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t) (φst : Set.MapsTo φ t s) :
    rEVariationOn 0 (f ∘ φ) t ≤ rEVariationOn 0 f s := by
  rw [rEVariationOn_zero]
  refine iSup_le fun p ↦ ?_
  simp only [Function.comp_apply]
  set S := Function.support fun i : ℕ ↦ edist (f (φ (p.val (i + 1)))) (f (φ (p.val i)))
  by_cases hSf : S.Finite
  · rw [← hSf.coe_toFinset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    exact card_le_rEVariationOn_zero_of_antitoneOn f φ hφ φst p.property.1 p.property.2
      fun i hi ↦ hSf.mem_toFinset.1 hi
  · rw [Set.Infinite.encard_eq hSf, ENat.toENNReal_top]
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (rEVariationOn 0 f s).toReal
    obtain ⟨F, hFS, hcard⟩ := Set.Infinite.exists_subset_card_eq hSf N
    have hle : (N : ℝ≥0∞) ≤ rEVariationOn 0 f s :=
      hcard ▸ card_le_rEVariationOn_zero_of_antitoneOn f φ hφ φst p.property.1 p.property.2
        fun i hi ↦ hFS hi
    have hreal : (N : ℝ) ≤ (rEVariationOn 0 f s).toReal := by
      simpa using ENNReal.toReal_mono hlt.ne hle
    linarith

/-- Precomposing with an antitone map cannot increase the `r`-variation. -/
theorem rEVariationOn.comp_le_of_antitoneOn {β : Type*} [LinearOrder β] (r : ℝ≥0∞) (f : α → E)
    {s : Set α} {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t) (φst : Set.MapsTo φ t s) :
    rEVariationOn r (f ∘ φ) t ≤ rEVariationOn r f s := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact comp_le_of_antitoneOn_zero f φ hφ φst
  rcases eq_or_ne r ⊤ with rfl | hr'
  · rw [rEVariationOn_top, rEVariationOn_top]
    exact iSup_le fun j ↦ le_iSup_of_le (⟨φ j.1.val, φst j.1.property⟩,
      ⟨φ j.2.val, φst j.2.property⟩) le_rfl
  · rw [rEVariationOn_le_iff hr0 hr']
    intro n u hu ut
    -- Reading `u` backwards through `φ` gives a monotone sequence: `i ↦ n - i` is antitone.
    let v : ℕ → α := fun i ↦ φ (u (n - i))
    have hv : Monotone v := fun i j hij ↦ hφ (ut _) (ut _) (hu (Nat.sub_le_sub_left hij n))
    have hvs : ∀ i, v i ∈ s := fun i ↦ φst (ut _)
    refine le_trans (le_of_eq ?_) (rEVariationOn.sum_le hr0 hr' f n hv hvs)
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have e1 : n - (i + 1) = n - 1 - i := by omega
    have e2 : n - i = n - 1 - i + 1 := by omega
    simp only [v, e1, e2, Function.comp_apply, edist_comm]

/-- If `φ` is antitone on `t`, the `r`-variation of `f ∘ φ` on `t` equals the `r`-variation of `f`
on the image `φ '' t`. -/
theorem rEVariationOn.comp_eq_of_antitoneOn {β : Type*} [LinearOrder β] (r : ℝ≥0∞) (f : α → E)
    {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t) :
    rEVariationOn r (f ∘ φ) t = rEVariationOn r f (φ '' t) := by
  refine le_antisymm (rEVariationOn.comp_le_of_antitoneOn r f φ hφ (Set.mapsTo_image φ t)) ?_
  cases isEmpty_or_nonempty β
  · simp [Set.eq_empty_of_isEmpty]
  let ψ := φ.invFunOn t
  have ψφs : Set.EqOn (φ ∘ ψ) id (φ '' t) := (Set.surjOn_image φ t).rightInvOn_invFunOn
  have ψts : Set.MapsTo ψ (φ '' t) t := (Set.surjOn_image φ t).mapsTo_invFunOn
  have hψ : AntitoneOn ψ (φ '' t) := Function.antitoneOn_of_rightInvOn_of_mapsTo hφ ψφs ψts
  have hfg : Set.EqOn ((f ∘ φ) ∘ ψ) f (φ '' t) := fun x hx ↦ congrArg f (ψφs hx)
  rw [← rEVariationOn.eq_of_eqOn r hfg]
  exact rEVariationOn.comp_le_of_antitoneOn r (f ∘ φ) ψ hψ ψts

/-- Reversing the order on the domain preserves the `r`-variation. -/
@[simp]
theorem rEVariationOn.comp_ofDual (r : ℝ≥0∞) (f : α → E) (s : Set α) :
    rEVariationOn r (f ∘ OrderDual.ofDual) (OrderDual.ofDual ⁻¹' s) = rEVariationOn r f s := by
  simpa [Equiv.image_preimage] using
    rEVariationOn.comp_eq_of_antitoneOn r f OrderDual.ofDual (t := OrderDual.ofDual ⁻¹' s)
      fun _ _ _ _ h ↦ h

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

/-- The `r`-variation of the zero function vanishes. -/
@[simp]
theorem rEVariationOn_zero_fun {α E : Type*} [LinearOrder α] [PseudoEMetricSpace E] [Zero E]
    (r : ℝ≥0∞) (s : Set α) : rEVariationOn r (0 : α → E) s = 0 := by
  rw [Pi.zero_def]
  exact rEVariationOn_const r 0 s

/-- For `r ≠ 0`, the distance between two values of `f` on `s` is at most the `r`-variation of `f`
on `s`. -/
theorem rEVariationOn.edist_le {α E : Type*} [LinearOrder α] [TopologicalSpace E]
    [WeakPseudoEMetricSpace E] {r : ℝ≥0∞}
    (hr : r ≠ 0) (f : α → E) {s : Set α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    edist (f x) (f y) ≤ rEVariationOn r f s := by
  rcases le_total x y with hxy | hyx
  · rw [edist_comm]
    exact rEVariationOn.edist_le_of_le hr f hx hy hxy
  · exact rEVariationOn.edist_le_of_le hr f hy hx hyx

/-- For `r ≠ 0`, the oscillation (`⊤`-variation) is at most the `r`-variation. -/
theorem rEVariationOn_top_le {α E : Type*} [LinearOrder α] [TopologicalSpace E]
    [WeakPseudoEMetricSpace E] {r : ℝ≥0∞}
    (hr : r ≠ 0) (f : α → E) (s : Set α) :
    rEVariationOn ⊤ f s ≤ rEVariationOn r f s := by
  rw [rEVariationOn_top]
  exact iSup_le fun j ↦ rEVariationOn.edist_le hr f j.1.property j.2.property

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
    rEVariationOn (p : ℝ≥0∞) (f - g) s ≤
      rEVariationOn (p : ℝ≥0∞) f s + rEVariationOn (p : ℝ≥0∞) g s := by
  have hp' : (1 : ℝ) ≤ p := hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp'
  have hr : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [rEVariationOn_le_iff hr ENNReal.coe_ne_top]
  intro n u hu hus
  simp only [ENNReal.coe_toReal, Pi.sub_apply]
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
    (f : α → E) (s : Set α) : rEVariationOn r (-f) s = rEVariationOn r f s := by
  simp only [rEVariationOn, Pi.neg_apply, edist_neg_neg]

/-- For finite `p ≥ 1`, the `p`-variation of a sum is bounded by the sum of the variations. -/
theorem rEVariationOn.add_le {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {p : ℝ≥0} (hp : 1 ≤ p) (f g : α → E) (s : Set α) :
    rEVariationOn p (f + g) s ≤ rEVariationOn p f s + rEVariationOn p g s := by
  simpa using rEVariationOn.sub_le hp f (-g) s

/-- For `r ≠ 0` the `r`-variation is absolutely homogeneous: `V_r(c f; s) = ‖c‖ V_r(f; s)`. -/
@[simp]
theorem rEVariationOn_const_smul {α E 𝕜 : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    [SeminormedRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E] {r : ℝ≥0∞} (hr : r ≠ 0) (c : 𝕜)
    (f : α → E) (s : Set α) :
    rEVariationOn r (c • f) s = ‖c‖₊ * rEVariationOn r f s := by
  rcases eq_or_ne r ⊤ with rfl | hr'
  · simp only [rEVariationOn_top, Pi.smul_apply, edist_smul₀, ENNReal.smul_def, smul_eq_mul,
      ENNReal.mul_iSup]
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos hr hr'
  simp only [rEVariationOn_of_ne_zero_of_ne_top hr hr', Pi.smul_apply, edist_smul₀,
    ENNReal.smul_def,
    smul_eq_mul, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← Finset.mul_sum]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ENNReal.rpow_rpow_inv hr0.ne']

/-- For `r ≠ 0`, the distance between two paths at a point of `s` is at most their distance at a
base point `a ∈ s` plus the `r`-variation of their difference on `s`. Hence paths that are close for
`edist (f a) (g a) + rEVariationOn r (f - g) s` are uniformly close on `s`. -/
theorem rEVariationOn.edist_le_edist_add {α E : Type*} [LinearOrder α] [SeminormedAddCommGroup E]
    {r : ℝ≥0∞} (hr : r ≠ 0) (f g : α → E) {s : Set α} {a x : α} (ha : a ∈ s) (hx : x ∈ s) :
    edist (f x) (g x) ≤ edist (f a) (g a) + rEVariationOn r (f - g) s := by
  calc edist (f x) (g x) = edist ((f - g) x) 0 := by simp [eDist_eq_eNorm_sub]
    _ ≤ edist ((f - g) x) ((f - g) a) + edist ((f - g) a) 0 := edist_triangle _ _ _
    _ ≤ rEVariationOn r (f - g) s + edist (f a) (g a) :=
      add_le_add (rEVariationOn.edist_le hr (f - g) hx ha) (by simp [eDist_eq_eNorm_sub])
    _ = edist (f a) (g a) + rEVariationOn r (f - g) s := add_comm _ _

end TauCeti

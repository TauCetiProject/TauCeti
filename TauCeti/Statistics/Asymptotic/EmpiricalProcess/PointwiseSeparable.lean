/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Analysis.InnerProductSpace.Reproducing
import Mathlib.Topology.Sequences

/-!
# Pointwise separable classes of functions

A class of functions `f : T → X → Y` indexed by `T` is pointwise separable when a countable
subfamily approximates every member pointwise: for every `t` there is a sequence `s j` in a fixed
countable set `T₀ ⊆ T` with `f (s j) x → f t x` at every `x`. This is the sufficient measurability
condition of empirical process theory: suprema over the class are suprema over the countable
subfamily `T₀`, so they are measurable whenever the members are, and the expectations and
probabilities of uniform deviations over the class make sense without outer integrals.

## Main definitions

* `TauCeti.IsPointwiseSeparable f`: a countable subfamily of `f` approximates every member
  pointwise along a sequence.

## Main results

* `TauCeti.IsPointwiseSeparable.exists_countable_iSup_eq`: the pointwise supremum over a pointwise
  separable class is the supremum over a single countable subfamily.
* `TauCeti.IsPointwiseSeparable.measurable_iSup`: the pointwise supremum of a pointwise separable
  class of measurable functions is measurable.
* `TauCeti.IsPointwiseSeparable.of_forall_tendsto`, `TauCeti.IsPointwiseSeparable.comp`: pointwise
  separability passes to classes built from the members by operations preserving pointwise limits,
  such as composing with continuous maps (a loss applied to a score) and reparametrizing the
  points.
* `TauCeti.isPointwiseSeparable_of_countable`: every class indexed by a countable type is
  pointwise separable.
* `TauCeti.isPointwiseSeparable_of_continuous`: a class indexed by a separable Fréchet–Urysohn
  space (for instance a separable metric space) whose members depend continuously on the index at
  every point is pointwise separable.
* `RKHS.isPointwiseSeparable_coe`: every set of functions of a reproducing kernel Hilbert space with
  continuous kernel sections on a separable space, such as a closed ball, is pointwise separable.
* `TauCeti.isPointwiseSeparable_indicator_Iic`: the half-line indicators `1_{(-∞, t]}`, `t ∈ ℝ`,
  are pointwise separable; `TauCeti.not_isPointwiseSeparable_indicator_singleton`: the singleton
  indicators of an uncountable type are not.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, the
  measurability condition stated after Theorem 19.14, p. 274.
-/

public section

open Filter Set Topology TopologicalSpace

namespace TauCeti

variable {T X Y : Type*} [TopologicalSpace Y]

/-- A class of functions `f : T → X → Y` is *pointwise separable* when some countable subfamily
approximates every member pointwise: there is a countable `T₀ ⊆ T` such that each `f t` is the
pointwise limit of `f (s j)` for a sequence `s` in `T₀`. -/
def IsPointwiseSeparable (f : T → X → Y) : Prop :=
  ∃ T₀ : Set T, T₀.Countable ∧ ∀ t, ∃ s : ℕ → T, (∀ j, s j ∈ T₀) ∧
    ∀ x, Tendsto (fun j ↦ f (s j) x) atTop (𝓝 (f t x))

/-- Unfolding `TauCeti.IsPointwiseSeparable`: a countable `T₀ ⊆ T` such that every member is the
pointwise limit of members indexed by a sequence in `T₀`. -/
theorem isPointwiseSeparable_iff {f : T → X → Y} :
    IsPointwiseSeparable f ↔ ∃ T₀ : Set T, T₀.Countable ∧ ∀ t, ∃ s : ℕ → T, (∀ j, s j ∈ T₀) ∧
      ∀ x, Tendsto (fun j ↦ f (s j) x) atTop (𝓝 (f t x)) :=
  Iff.rfl

/-- Pointwise separability passes from `f` to any class `g` on the same index set whose members
converge pointwise along every sequence of indices along which the members of `f` do. -/
theorem IsPointwiseSeparable.of_forall_tendsto {Z W : Type*} [TopologicalSpace W]
    {f : T → X → Y} (hf : IsPointwiseSeparable f) {g : T → Z → W}
    (hg : ∀ (s : ℕ → T) (t : T), (∀ x, Tendsto (fun j ↦ f (s j) x) atTop (𝓝 (f t x))) →
      ∀ z, Tendsto (fun j ↦ g (s j) z) atTop (𝓝 (g t z))) :
    IsPointwiseSeparable g := by
  obtain ⟨T₀, hT₀, hs⟩ := hf
  refine ⟨T₀, hT₀, fun t ↦ ?_⟩
  obtain ⟨s, hsT₀, hst⟩ := hs t
  exact ⟨s, hsT₀, hg s t hst⟩

/-- Composing the members of a pointwise separable class with maps `g z` continuous in the value,
after reparametrizing the points by `φ`, gives a pointwise separable class. For example a loss
`(x, y) ↦ ℓ y (h x)` with `ℓ y` continuous, over a pointwise separable class of scores `h`. -/
theorem IsPointwiseSeparable.comp {Z W : Type*} [TopologicalSpace W] {f : T → X → Y}
    (hf : IsPointwiseSeparable f) {g : Z → Y → W} (hg : ∀ z, Continuous (g z)) (φ : Z → X) :
    IsPointwiseSeparable fun t z ↦ g z (f t (φ z)) :=
  hf.of_forall_tendsto fun _ _ hst z ↦ ((hg z).tendsto _).comp (hst (φ z))

/-- Every class indexed by a countable type is pointwise separable. -/
theorem isPointwiseSeparable_of_countable [Countable T] (f : T → X → Y) :
    IsPointwiseSeparable f :=
  ⟨univ, countable_univ, fun t ↦ ⟨fun _ ↦ t, fun _ ↦ mem_univ t, fun _ ↦ tendsto_const_nhds⟩⟩

/-- A class indexed by a separable Fréchet–Urysohn space, for instance a separable metric space,
whose members depend continuously on the index at every point is pointwise separable. -/
theorem isPointwiseSeparable_of_continuous [TopologicalSpace T] [SeparableSpace T]
    [FrechetUrysohnSpace T] {f : T → X → Y} (hf : ∀ x, Continuous fun t ↦ f t x) :
    IsPointwiseSeparable f := by
  obtain ⟨D, hD, hDdense⟩ := exists_countable_dense T
  refine ⟨D, hD, fun t ↦ ?_⟩
  obtain ⟨s, hsD, hst⟩ := mem_closure_iff_seq_limit.1 (hDdense.closure_eq ▸ mem_univ t)
  exact ⟨s, hsD, fun x ↦ ((hf x).tendsto t).comp hst⟩

section iSup

variable [ConditionallyCompleteLinearOrder Y] {f : T → X → Y}

/-- The pointwise supremum over a pointwise separable class is the supremum over one countable
subfamily, the same at every point. -/
theorem IsPointwiseSeparable.exists_countable_iSup_eq [ClosedIicTopology Y]
    (hf : IsPointwiseSeparable f) :
    ∃ T₀ : Set T, T₀.Countable ∧ ∀ x, ⨆ t, f t x = ⨆ t : T₀, f t x := by
  obtain ⟨T₀, hT₀, hs⟩ := hf
  refine ⟨T₀, hT₀, fun x ↦ ?_⟩
  rw [← sSup_range, ← sSup_range]
  -- The values over `T₀` lie among all values, and every value is a limit of values over `T₀`.
  have hAB : range (fun t : T₀ ↦ f t x) ⊆ range fun t ↦ f t x := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  have hBA : range (fun t ↦ f t x) ⊆ closure (range fun t : T₀ ↦ f t x) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hsT₀, hst⟩ := hs t
    exact mem_closure_of_tendsto (hst x) (Eventually.of_forall fun j ↦ ⟨⟨s j, hsT₀ j⟩, rfl⟩)
  by_cases hbdd : BddAbove (range fun t : T₀ ↦ f t x)
  · rcases (range fun t : T₀ ↦ f t x).eq_empty_or_nonempty with hA | hA
    · rw [hA, closure_empty, subset_empty_iff] at hBA
      rw [hA, hBA]
    · exact ((isLUB_iff_of_subset_of_subset_closure hAB hBA).1
        (isLUB_csSup hA hbdd)).sSup_eq
  · rw [csSup_of_not_bddAbove hbdd, csSup_of_not_bddAbove fun hB ↦ hbdd (hB.mono hAB)]

/-- The pointwise supremum of a pointwise separable class of measurable functions is measurable. -/
theorem IsPointwiseSeparable.measurable_iSup [MeasurableSpace X] [OrderTopology Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (hf : IsPointwiseSeparable f)
    (hm : ∀ t, Measurable (f t)) : Measurable fun x ↦ ⨆ t, f t x := by
  obtain ⟨T₀, hT₀, heq⟩ := hf.exists_countable_iSup_eq
  have := hT₀.to_subtype
  simp_rw [heq]
  exact Measurable.iSup fun t ↦ hm t

end iSup

/-- The half-line indicators `1_{(-∞, t]}`, `t ∈ ℝ`, are pointwise separable: the indicator at `t`
is the pointwise limit of the indicators at rationals decreasing to `t`. -/
theorem isPointwiseSeparable_indicator_Iic :
    IsPointwiseSeparable fun (t x : ℝ) ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x := by
  refine ⟨range ((↑) : ℚ → ℝ), countable_range _, fun t ↦ ?_⟩
  choose q hq using fun j : ℕ ↦
    exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (n := j)))
  have hqt : Tendsto (fun j ↦ (q j : ℝ)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun j ↦ (hq j).1.le) (fun j ↦ (hq j).2.le)
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  refine ⟨fun j ↦ q j, fun j ↦ mem_range_self _, fun x ↦ ?_⟩
  dsimp only
  rcases le_or_gt x t with hxt | hxt
  · have hx : ∀ j, x ∈ Iic (q j : ℝ) := fun j ↦ hxt.trans (hq j).1.le
    simp only [indicator_of_mem (hx _), indicator_of_mem (show x ∈ Iic t from hxt)]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem (show x ∉ Iic t from not_le.2 hxt)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hqt.eventually (gt_mem_nhds hxt)] with j hj
    rw [indicator_of_notMem (show x ∉ Iic (q j : ℝ) from not_le.2 hj)]

/-- The singleton indicators `1_{{t}}` of an uncountable type are not pointwise separable: at a
point `t` outside a countable `T₀`, every indicator of a point of `T₀` vanishes, while the indicator
of `{t}` is `1` there. -/
theorem not_isPointwiseSeparable_indicator_singleton [Uncountable T] :
    ¬IsPointwiseSeparable fun (t x : T) ↦ ({t} : Set T).indicator (fun _ ↦ (1 : ℝ)) x := by
  rintro ⟨T₀, hT₀, hs⟩
  obtain ⟨t, ht⟩ : ∃ t, t ∉ T₀ := by
    by_contra! h
    exact not_countable (countable_univ_iff.1 (hT₀.mono fun t _ ↦ h t))
  obtain ⟨s, hsT₀, hst⟩ := hs t
  have hzero : ∀ j, ({s j} : Set T).indicator (fun _ ↦ (1 : ℝ)) t = 0 := fun j ↦
    indicator_of_notMem (fun h ↦ ht (by rw [mem_singleton_iff.1 h]; exact hsT₀ j)) _
  have := tendsto_nhds_unique (hst t) (by simpa only [hzero] using tendsto_const_nhds)
  simp at this

end TauCeti

namespace RKHS

open TauCeti

variable {𝕜 H X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [RKHS 𝕜 H X V] [TopologicalSpace X] [SeparableSpace X] [SeparableSpace V]

/-- In a reproducing kernel Hilbert space on a separable space, with values in a separable space
and kernel sections `x ↦ kerFun H x v` continuous in `x`, every set of functions of the space is
a pointwise separable class. For a scalar kernel, continuity of `(x, y) ↦ kernel H x y` suffices
(`RKHS.continuous_kernel_iff_continuous_kerFun`). -/
theorem isPointwiseSeparable_coe (h : ∀ v, Continuous fun x ↦ kerFun H x v) (s : Set H) :
    IsPointwiseSeparable fun (f : s) (x : X) ↦ (f : H) x := by
  have := separableSpace_of_continuous_kerFun h
  have : SeparableSpace s := (IsSeparable.of_separableSpace s).separableSpace
  exact isPointwiseSeparable_of_continuous fun x ↦
    (continuous_eval_const x).comp continuous_subtypeVal

end RKHS

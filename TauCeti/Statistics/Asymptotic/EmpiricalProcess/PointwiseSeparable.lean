/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import TauCeti.Statistics.Samples.EmpiricalMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.IndicatorConstPointwise
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Order.IsLUB

/-!
# Pointwise separable classes of functions

A class of functions `f : T → X → Y` indexed by `T` is pointwise separable when a countable
subfamily approximates every member pointwise: for every `t` there is a sequence `s j` in a fixed
countable set `T₀ ⊆ T` with `f (s j) x → f t x` at every `x`. This is the sufficient measurability
condition of empirical process theory: for real-valued classes, suprema over the class are suprema
over the countable subfamily `T₀`, so they are measurable whenever the members are, and the
expectations and probabilities of uniform deviations over the class make sense without outer
integrals. The same holds for values in any conditionally complete linear order whose half-lines
`(-∞, a]` are closed (for measurability: with its order topology, second countable and Borel).

## Main definitions

* `TauCeti.IsPointwiseSeparable f`: a countable subfamily of `f` approximates every member
  pointwise along a sequence.

## Main results

* `TauCeti.IsPointwiseSeparable.exists_countable_iSup_eq`: the pointwise supremum over a pointwise
  separable class of real-valued functions, or more generally of functions valued in a
  conditionally complete linear order with closed half-lines `(-∞, a]`, is the supremum over a
  single countable subfamily.
* `TauCeti.IsPointwiseSeparable.measurable_iSup`: the pointwise supremum of a pointwise separable
  class of measurable real-valued functions, or more generally of measurable functions valued in a
  conditionally complete linear order with a second-countable order topology and its Borel
  σ-algebra, is measurable.
* `TauCeti.IsPointwiseSeparable.of_forall_tendsto`, `TauCeti.IsPointwiseSeparable.comp`: pointwise
  separability passes to classes built from the members by operations preserving pointwise limits,
  such as composing with continuous maps (a loss applied to a score) and reparametrizing the
  points.
* `TauCeti.IsPointwiseSeparable.empiricalMean_sub_integral`: the deviations `P_n f_t - P f_t` of a
  pointwise separable class with an integrable envelope form a pointwise separable class on the
  samples.
* `TauCeti.IsPointwiseSeparable.measurable_iSup_empiricalMean_sub_empiricalMean` and
  `TauCeti.IsPointwiseSeparable.measurable_iSup_empiricalMean_sub_integral`: measurability of
  the supremum of differences between empirical means on two samples, or between empirical
  means and population means under an integrable envelope.
* `TauCeti.isPointwiseSeparable_of_countable`: every class indexed by a countable type is
  pointwise separable.
* `TauCeti.isPointwiseSeparable_of_continuous`: a class indexed by a separable Fréchet–Urysohn
  space (for instance a separable metric space) whose members depend continuously on the index at
  every point is pointwise separable.
* `RKHS.isPointwiseSeparable_coe`: every set of functions of a separable reproducing kernel Hilbert
  space, such as a closed ball, is pointwise separable. The space is separable when its domain and
  its value space are separable and its kernel sections are continuous
  (`RKHS.separableSpace_of_continuous_kerFun`).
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

open MeasureTheory in
/-- For a pointwise separable class of `P`-a.e. strongly measurable functions with a `P`-integrable
envelope, the deviations `z ↦ P_n f_t (z) - ∫ f t ∂P` of the empirical means from the means form a
pointwise separable class of functions of the sample. -/
theorem IsPointwiseSeparable.empiricalMean_sub_integral {n : ℕ} [MeasurableSpace X] {f : T → X → ℝ}
    (hsep : IsPointwiseSeparable f) {P : Measure X} (hf : ∀ t, AEStronglyMeasurable (f t) P)
    {F : X → ℝ} (hF : Integrable F P) (hfF : ∀ t, ∀ᵐ w ∂P, |f t w| ≤ F w) :
    IsPointwiseSeparable fun t (z : Fin n → X) ↦ empiricalMean (f t) z - ∫ w, f t w ∂P :=
  hsep.of_forall_tendsto fun s _ h z ↦ (tendsto_empiricalMean fun i ↦ h (z i)).sub
    (tendsto_integral_of_dominated_convergence F (fun j ↦ hf (s j)) hF
      (fun j ↦ by simpa only [Real.norm_eq_abs] using hfF (s j)) (ae_of_all _ h))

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

/-- The pointwise supremum over a pointwise separable class, with values in a conditionally
complete linear order whose half-lines `(-∞, a]` are closed (such as `ℝ`), is the supremum over one
countable subfamily, the same at every point. Unbounded and empty suprema are included. -/
theorem IsPointwiseSeparable.exists_countable_iSup_eq [ClosedIicTopology Y]
    (hf : IsPointwiseSeparable f) :
    ∃ T₀ : Set T, T₀.Countable ∧ ∀ x, ⨆ t, f t x = ⨆ t : T₀, f t x := by
  obtain ⟨T₀, hT₀, hs⟩ := hf
  refine ⟨T₀, hT₀, fun x ↦ ?_⟩
  rw [← sSup_range, ← sSup_range]
  -- The values over `T₀` lie among all values, and every value is a limit of values over `T₀`.
  refine csSup_eq_of_subset_of_subset_closure
    (range_comp_subset_range ((↑) : T₀ → T) fun t ↦ f t x) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨s, hsT₀, hst⟩ := hs t
  exact mem_closure_of_tendsto (hst x) (Eventually.of_forall fun j ↦ ⟨⟨s j, hsT₀ j⟩, rfl⟩)

/-- The pointwise supremum of a pointwise separable class of measurable functions is measurable,
for values in a conditionally complete linear order with a second-countable order topology and its
Borel σ-algebra, such as `ℝ`. -/
theorem IsPointwiseSeparable.measurable_iSup [MeasurableSpace X] [OrderTopology Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (hf : IsPointwiseSeparable f)
    (hm : ∀ t, Measurable (f t)) : Measurable fun x ↦ ⨆ t, f t x := by
  obtain ⟨T₀, hT₀, heq⟩ := hf.exists_countable_iSup_eq
  have := hT₀.to_subtype
  simp_rw [heq]
  exact Measurable.iSup fun t ↦ hm t

end iSup

/-- For a pointwise separable class of measurable functions, the supremum of differences of
empirical means on two samples is measurable in the pair of samples. -/
theorem IsPointwiseSeparable.measurable_iSup_empiricalMean_sub_empiricalMean {n m : ℕ}
    [MeasurableSpace X] {f : T → X → ℝ} (hsep : IsPointwiseSeparable f)
    (hf : ∀ t, Measurable (f t)) :
    Measurable fun q : (Fin n → X) × (Fin m → X) ↦
      ⨆ t, (empiricalMean (f t) q.1 - empiricalMean (f t) q.2) := by
  have hsep' : IsPointwiseSeparable fun t (q : (Fin n → X) × (Fin m → X)) ↦
      empiricalMean (f t) q.1 - empiricalMean (f t) q.2 :=
    hsep.of_forall_tendsto fun _ _ h q ↦
      (tendsto_empiricalMean fun i ↦ h (q.1 i)).sub (tendsto_empiricalMean fun i ↦ h (q.2 i))
  exact hsep'.measurable_iSup fun t ↦ ((measurable_empiricalMean (hf t)).comp measurable_fst).sub
    ((measurable_empiricalMean (hf t)).comp measurable_snd)

open MeasureTheory in
/-- For a pointwise separable class of measurable functions with an integrable envelope, the
supremum of deviations of empirical means from population means is measurable in the sample. -/
theorem IsPointwiseSeparable.measurable_iSup_empiricalMean_sub_integral {n : ℕ}
    [MeasurableSpace X] {f : T → X → ℝ} (hsep : IsPointwiseSeparable f) {P : Measure X}
    (hf : ∀ t, Measurable (f t)) {F : X → ℝ} (hF : Integrable F P)
    (hfF : ∀ t, ∀ᵐ w ∂P, |f t w| ≤ F w) :
    Measurable fun z : Fin n → X ↦ ⨆ t, (empiricalMean (f t) z - ∫ w, f t w ∂P) :=
  (hsep.empiricalMean_sub_integral (fun t ↦ (hf t).aestronglyMeasurable) hF hfF).measurable_iSup
    fun t ↦ (measurable_empiricalMean (hf t)).sub_const _

/-- The half-line indicators `1_{(-∞, t]}`, `t ∈ ℝ`, are pointwise separable: the indicator at `t`
is the pointwise limit of the indicators at rationals decreasing to `t`. -/
theorem isPointwiseSeparable_indicator_Iic :
    IsPointwiseSeparable fun (t x : ℝ) ↦ (Iic t).indicator (fun _ ↦ (1 : ℝ)) x := by
  refine ⟨range ((↑) : ℚ → ℝ), countable_range _, fun t ↦ ?_⟩
  obtain ⟨q, -, hq, hqt⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  refine ⟨fun j ↦ q j, fun j ↦ mem_range_self _, fun x ↦ ?_⟩
  refine (tendsto_indicator_const_apply_iff_eventually _ (1 : ℝ) x).2 ?_
  rcases le_or_gt x t with hxt | hxt
  · exact .of_forall fun j ↦ iff_of_true (mem_Iic.2 (hxt.trans (hq j).le)) (mem_Iic.2 hxt)
  · filter_upwards [hqt.eventually (gt_mem_nhds hxt)] with j hj
    exact iff_of_false (mt mem_Iic.1 (not_le.2 hj)) (mt mem_Iic.1 (not_le.2 hxt))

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
  obtain ⟨j, hj⟩ := ((tendsto_indicator_const_apply_iff_eventually _ (1 : ℝ) t).1 (hst t)).exists
  exact ht (by rw [mem_singleton_iff.1 (hj.2 (mem_singleton t))]; exact hsT₀ j)

end TauCeti

namespace RKHS

open TauCeti

variable {𝕜 H X V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X V] [SeparableSpace H]

/-- In a separable reproducing kernel Hilbert space, every set of functions of the space is a
pointwise separable class: norm convergence implies pointwise convergence. The space is separable
when its domain and its value space are separable and its kernel sections `x ↦ kerFun H x v` are
continuous (`RKHS.separableSpace_of_continuous_kerFun`). -/
theorem isPointwiseSeparable_coe (s : Set H) :
    IsPointwiseSeparable fun (f : s) (x : X) ↦ (f : H) x := by
  have : SeparableSpace s := (IsSeparable.of_separableSpace s).separableSpace
  exact isPointwiseSeparable_of_continuous fun x ↦
    (continuous_eval_const x).comp continuous_subtypeVal

end RKHS

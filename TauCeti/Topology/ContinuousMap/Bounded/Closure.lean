/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Order.Interval.Set.Infinite

/-!
# Closure and bounded continuous functions

A bounded continuous function on `closure s` is controlled by its values on `s`, which is dense in
`closure s`. So the uniform distance of two such functions is at most any bound on their pointwise
distances on `s` (`BoundedContinuousFunction.dist_le_of_forall_mem`).

Conversely, a function Hölder with a positive exponent on a bounded set `s` of a pseudometric
space, with values in a complete metric space, extends to a bounded continuous function on
`closure s` with the same Hölder constant and exponent
(`HolderOnWith.exists_holderWith_boundedContinuousFunction`). The extension is Mathlib's
`extendFrom s f` (`HolderOnWith.extendFrom_closure`), and the Hölder bound on the bounded set
`closure s` bounds it.

For the uniform closure of the finitely supported bounded continuous functions, see
`BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite`
and its sequence specialization
`BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_atTop`.
-/

public section

open Set Filter
open scoped BoundedContinuousFunction NNReal Topology

/-- A bounded continuous family is in the uniform closure of the finitely supported families
if and only if it tends to zero along the cofinite filter. -/
theorem BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite
    {I β : Type*} [TopologicalSpace I] [PseudoMetricSpace β] [Zero β] (f : I →ᵇ β) :
    f ∈ closure {g : I →ᵇ β | Function.HasFiniteSupport g} ↔ Tendsto f cofinite (𝓝 0) := by
  classical
  rw [Metric.mem_closure_iff, Metric.tendsto_nhds]
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨g, hg, hfg⟩ := hf ε hε
    filter_upwards [tendsto_pure.mp (tendsto_cofinite_pure_iff.mpr hg)] with i hi
    exact hi ▸ (BoundedContinuousFunction.dist_coe_le_dist i).trans_lt hfg
  · let d : I → ℝ := fun i ↦ dist (f i) 0
    have hfinite : {i | ¬d i < ε / 2}.Finite := eventually_cofinite.mp (hf _ (half_pos hε))
    obtain ⟨r, hr, hnot⟩ := (Ioo_infinite (half_lt_self hε)).exists_notMem_finite (hfinite.image d)
    have hne (i : I) : d i ≠ r := fun hi ↦ hnot ⟨i, not_lt.mpr (hi ▸ hr.1.le), hi⟩
    let s := d ⁻¹' Ioi r
    have heq : s = d ⁻¹' Ici r := Set.ext fun i ↦ (Ne.symm (hne i)).le_iff_lt.symm
    have hd : Continuous d := f.continuous.dist continuous_const
    have hs : IsClopen s := ⟨heq.symm ▸ isClosed_Ici.preimage hd, isOpen_Ioi.preimage hd⟩
    have hfin : (s.indicator f).HasFiniteSupport :=
      hfinite.subset fun i hi ↦ not_lt.mpr (hr.1.trans (support_indicator_subset hi)).le
    obtain ⟨g, hcoe⟩ : ∃ g : I →ᵇ β, (g : I → β) = s.indicator f := by
      have hrange : range (s.indicator f) ⊆ insert 0 (range f) := by
        rintro x ⟨i, rfl⟩
        by_cases hi : i ∈ s <;> simp [hi]
      obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp ((f.isBounded_range.insert 0).subset hrange)
      exact ⟨BoundedContinuousFunction.mkOfBound
        ⟨s.indicator f, hs.continuous_indicator f.continuous⟩ C hC,
        BoundedContinuousFunction.mkOfBound_coe.trans (ContinuousMap.coe_mk _ _)⟩
    refine ⟨g, by simpa only [mem_ofPred_eq, hcoe] using hfin, ?_⟩
    have hr₀ : 0 ≤ r := (half_pos hε).le.trans hr.1.le
    refine ((BoundedContinuousFunction.dist_le hr₀).mpr fun i ↦ ?_).trans_lt hr.2
    rw [congrFun hcoe i]
    by_cases hi : i ∈ s
    · simpa only [indicator_of_mem hi, dist_self] using hr₀
    · simpa only [indicator_of_notMem hi] using (not_lt.mp hi : d i ≤ r)

/-- A bounded sequence is in the uniform closure of the finitely supported sequences if and only
if it tends to zero along `atTop`. -/
theorem BoundedContinuousFunction.mem_closure_setOf_hasFiniteSupport_iff_tendsto_atTop
    {β : Type*} [PseudoMetricSpace β] [Zero β] (f : ℕ →ᵇ β) :
    f ∈ closure {g : ℕ →ᵇ β | Function.HasFiniteSupport g} ↔ Tendsto f atTop (𝓝 0) := by
  simpa only [Nat.cofinite_eq_atTop] using f.mem_closure_setOf_hasFiniteSupport_iff_tendsto_cofinite

/-- Two bounded continuous functions on `closure s` whose values at each point of `s` are within
`c` of each other are within `c` of each other in the uniform distance. -/
theorem BoundedContinuousFunction.dist_le_of_forall_mem {X β : Type*} [TopologicalSpace X]
    [PseudoMetricSpace β] {s : Set X} (f g : closure s →ᵇ β) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x (hx : x ∈ s), dist (f ⟨x, subset_closure hx⟩) (g ⟨x, subset_closure hx⟩) ≤ c) :
    dist f g ≤ c := by
  refine (dist_le hc).2 fun x => ?_
  have hd : Dense (Subtype.val ⁻¹' s : Set (closure s)) := Subtype.dense_iff.2 <| by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 subset_closure]
  have hC : IsClosed {y : closure s | dist (f y) (g y) ≤ c} :=
    isClosed_le (f.continuous.dist g.continuous) continuous_const
  have hsC : (Subtype.val ⁻¹' s : Set (closure s)) ⊆ {y | dist (f y) (g y) ≤ c} :=
    fun y hy => h y hy
  exact closure_minimal hsC hC (hd x)

/-- **Hölder functions on a bounded set extend to bounded continuous functions on its closure.**
A function `α`-Hölder with constant `C` on a bounded set `s`, `α > 0`, with values in a complete
metric space, agrees on `s` with a bounded continuous function on `closure s` that is `α`-Hölder
with constant `C`. -/
theorem HolderOnWith.exists_holderWith_boundedContinuousFunction {X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y] {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hr : 0 < r) (hs : Bornology.IsBounded s) :
    ∃ u : closure s →ᵇ Y, HolderWith C r u ∧ ∀ x (hx : x ∈ s), u ⟨x, subset_closure hx⟩ = f x := by
  obtain ⟨heq, hcl⟩ := hf.extendFrom_closure hr
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (hcl.isBounded_image hs.closure)
  exact ⟨.mkOfBound ⟨_, (hcl.continuousOn hr).domRestrict⟩ D fun x y =>
    hD (mem_image_of_mem _ x.property) (mem_image_of_mem _ y.property), hcl.holderWith,
    fun x hx => heq hx⟩

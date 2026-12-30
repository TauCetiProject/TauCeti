/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.UnitInterval

/-!
# The difference of two maps in a chart

Let `f, g : P → X` be continuous maps, and `φ` an open partial homeomorphism from `X` to a normed
space, such as a chart of a manifold. The **chart difference** `φ.chartDifference f g x₀`, given by
`q ↦ φ⁻¹ (φ (f q) - φ (g q) + φ x₀)`, is the coordinate difference of `f` and `g`, translated by
`φ x₀` and read back in `X`. It is defined on the open set `φ.chartDifferenceDomain f g x₀`, and for
`x₀` in the source of `φ` it takes the value `x₀` exactly at the coincidences of `f` and `g`, the
points `q` with `f q = g q` (`OpenPartialHomeomorph.chartDifference_eq_iff`).

Near a coincidence `p` with `f p = g p = x₀`, the map `(f, g)` into `X × X` is homotopic to
`(d, x₀)`, where `d` is the chart difference, through maps meeting the diagonal only at the
coincidences (`OpenPartialHomeomorph.exists_homotopy_chartDifference`).

## Main definitions

* `OpenPartialHomeomorph.chartDifferenceDomain`: the open set on which the chart difference is
  defined.
* `OpenPartialHomeomorph.chartDifference`: the difference of two maps in a chart, read back in the
  manifold.

## Main results

* `OpenPartialHomeomorph.chartDifference_eq_iff`: the chart difference takes the value `x₀` exactly
  at the coincidences.
* `OpenPartialHomeomorph.exists_homotopy_chartDifference`: `(f, g)` is homotopic to `(d, x₀)` near a
  coincidence.
-/

public section

noncomputable section

open Set Topology TopologicalSpace

namespace OpenPartialHomeomorph

variable {P X E : Type*} [TopologicalSpace P] [TopologicalSpace X] [NormedAddCommGroup E]
  (φ : OpenPartialHomeomorph X E) (f g : C(P, X)) (x₀ : X)

/-- The open set of points `q` at which `f` and `g` both take values in the source of the chart `φ`
and the coordinate difference `φ (f q) - φ (g q)`, translated by `φ x₀`, lies in its target. -/
def chartDifferenceDomain : Opens P where
  carrier := (f ⁻¹' φ.source ∩ g ⁻¹' φ.source) ∩
    (fun q ↦ φ (f q) - φ (g q) + φ x₀) ⁻¹' φ.target
  is_open' := ContinuousOn.isOpen_inter_preimage
    (((φ.continuousOn.comp f.continuous.continuousOn inter_subset_left).sub
      (φ.continuousOn.comp g.continuous.continuousOn inter_subset_right)).add continuousOn_const)
    ((φ.open_source.preimage f.continuous).inter (φ.open_source.preimage g.continuous))
    φ.open_target

variable {φ f g x₀} in
/-- Membership in the domain of the chart difference. -/
@[simp]
theorem mem_chartDifferenceDomain {q : P} : q ∈ φ.chartDifferenceDomain f g x₀ ↔
    f q ∈ φ.source ∧ g q ∈ φ.source ∧ φ (f q) - φ (g q) + φ x₀ ∈ φ.target :=
  and_assoc

/-- **The chart difference** of two maps `f` and `g` into `X`: the coordinate difference
`φ (f q) - φ (g q)`, translated by `φ x₀` and read back in `X`. For `x₀` in the source of `φ`, it
takes the value `x₀` exactly at the coincidences of `f` and `g`
(`OpenPartialHomeomorph.chartDifference_eq_iff`). -/
def chartDifference : C(φ.chartDifferenceDomain f g x₀, X) where
  toFun q := φ.symm (φ (f q) - φ (g q) + φ x₀)
  continuous_toFun := by
    have h (q : φ.chartDifferenceDomain f g x₀) := mem_chartDifferenceDomain.1 q.property
    exact φ.symm.continuousOn.comp_continuous (((φ.continuousOn.comp_continuous
      (f.continuous.comp continuous_subtypeVal) fun q ↦ (h q).1).sub
      (φ.continuousOn.comp_continuous (g.continuous.comp continuous_subtypeVal) fun q ↦
        (h q).2.1)).add continuous_const) fun q ↦ (h q).2.2

/-- The value of the chart difference at a point of its domain. -/
@[simp]
theorem chartDifference_apply (q : φ.chartDifferenceDomain f g x₀) :
    φ.chartDifference f g x₀ q = φ.symm (φ (f q) - φ (g q) + φ x₀) :=
  (rfl)

variable {φ f g x₀}

/-- A coincidence of `f` and `g` with value in the source of `φ` lies in the domain of their chart
difference based at that value. -/
theorem mem_chartDifferenceDomain_of_eq {p : P} (hf : f p ∈ φ.source) (h : f p = g p) :
    p ∈ φ.chartDifferenceDomain f g (f p) :=
  mem_chartDifferenceDomain.2 ⟨hf, h ▸ hf, by simpa [h] using φ.map_source (h ▸ hf)⟩

/-- The chart difference takes the value `x₀` exactly at the coincidences of `f` and `g`. -/
theorem chartDifference_eq_iff (hx₀ : x₀ ∈ φ.source) (q : φ.chartDifferenceDomain f g x₀) :
    φ.chartDifference f g x₀ q = x₀ ↔ f q = g q := by
  obtain ⟨hfq, hgq, ht⟩ := mem_chartDifferenceDomain.1 q.property
  rw [chartDifference_apply, eq_comm, φ.eq_symm_apply hx₀ ht, right_eq_add, sub_eq_zero,
    φ.injOn.eq_iff hfq hgq]

/-- **Straightening the second map.** Near a coincidence `p` of `f` and `g` with value `x₀`, the map
`(f, g)` into `X × X` is homotopic to `(d, x₀)`, for `d` the chart difference of `f` and `g`. The
homotopy subtracts `t (φ (g q) - φ x₀)` from both coordinates. It meets the diagonal only at the
coincidences of `f` and `g`, and it fixes `p`. -/
theorem exists_homotopy_chartDifference [NormedSpace ℝ E] {p : P} (hf : f p = x₀) (hg : g p = x₀)
    (hx₀ : x₀ ∈ φ.source) :
    ∃ (W : Opens P) (hW : W ≤ φ.chartDifferenceDomain f g x₀) (F : C(unitInterval × W, X × X)),
      p ∈ W ∧ (∀ q, F (0, q) = (f q, g q)) ∧
        (∀ q, F (1, q) = (φ.chartDifference f g x₀ ⟨q, hW q.property⟩, x₀)) ∧
        (∀ t q, (F (t, q)).1 = (F (t, q)).2 ↔ f q = g q) ∧
          ∀ t (q : W), (q : P) = p → F (t, q) = (x₀, x₀) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx₀)
  let near (k : C(P, X)) : Set P :=
    k ⁻¹' φ.source ∩ (fun q ↦ φ (k q)) ⁻¹' Metric.ball (φ x₀) (r / 2)
  have hnear (k : C(P, X)) : IsOpen (near k) := ContinuousOn.isOpen_inter_preimage
    (φ.continuousOn.comp k.continuous.continuousOn fun _ h ↦ h)
    (φ.open_source.preimage k.continuous) Metric.isOpen_ball
  let W : Opens P := ⟨near f ∩ near g, (hnear f).inter (hnear g)⟩
  have hseg {u v : E} (hu : u ∈ Metric.ball (φ x₀) (r / 2)) (hv : v ∈ Metric.ball (φ x₀) (r / 2))
      (t : unitInterval) : u - (t : ℝ) • (v - φ x₀) ∈ φ.target := by
    refine hball ?_
    rw [mem_ball_iff_norm] at hu hv ⊢
    calc ‖u - (t : ℝ) • (v - φ x₀) - φ x₀‖ = ‖(u - φ x₀) - (t : ℝ) • (v - φ x₀)‖ := by
          congr 1; abel
      _ ≤ ‖u - φ x₀‖ + ‖(t : ℝ) • (v - φ x₀)‖ := norm_sub_le _ _
      _ ≤ ‖u - φ x₀‖ + ‖v - φ x₀‖ := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg t.property.1]
          exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
      _ < r := by linarith
  have hφf : Continuous fun q : W ↦ φ (f q) :=
    φ.continuousOn.comp_continuous (f.continuous.comp continuous_subtypeVal) fun q ↦ q.property.1.1
  have hφg : Continuous fun q : W ↦ φ (g q) :=
    φ.continuousOn.comp_continuous (g.continuous.comp continuous_subtypeVal) fun q ↦ q.property.2.1
  have hsmul : Continuous fun z : unitInterval × W ↦ (z.1 : ℝ) • (φ (g z.2) - φ x₀) :=
    (continuous_subtypeVal.comp continuous_fst).smul
      ((hφg.comp continuous_snd).sub continuous_const)
  refine ⟨W, fun q hq ↦ mem_chartDifferenceDomain.2 ⟨hq.1.1, hq.2.1, ?_⟩,
    ⟨fun z ↦ (φ.symm (φ (f z.2) - (z.1 : ℝ) • (φ (g z.2) - φ x₀)),
      φ.symm (φ (g z.2) - (z.1 : ℝ) • (φ (g z.2) - φ x₀))), ?_⟩, ?_, fun q ↦ ?_, fun q ↦ ?_,
      fun t q ↦ ?_, fun t q hq ↦ ?_⟩
  · simpa [sub_add] using hseg hq.1.2 hq.2.2 1
  · exact .prodMk (φ.symm.continuousOn.comp_continuous ((hφf.comp continuous_snd).sub hsmul)
        fun z ↦ hseg z.2.property.1.2 z.2.property.2.2 z.1)
      (φ.symm.continuousOn.comp_continuous ((hφg.comp continuous_snd).sub hsmul)
        fun z ↦ hseg z.2.property.2.2 z.2.property.2.2 z.1)
  · have h (k : C(P, X)) (hk : k p = x₀) : p ∈ near k :=
      ⟨by simpa [hk] using hx₀, by simpa [hk] using half_pos hr⟩
    exact ⟨h f hf, h g hg⟩
  · simp [φ.left_inv q.property.1.1, φ.left_inv q.property.2.1]
  · simp [sub_add, φ.left_inv hx₀]
  · have h₁ := hseg q.property.1.2 q.property.2.2 t
    have h₂ := hseg q.property.2.2 q.property.2.2 t
    simp only [ContinuousMap.coe_mk]
    rw [φ.symm.injOn.eq_iff h₁ h₂, sub_left_inj, φ.injOn.eq_iff q.property.1.1 q.property.2.1]
  · simp [hq, hf, hg, φ.left_inv hx₀]

end OpenPartialHomeomorph

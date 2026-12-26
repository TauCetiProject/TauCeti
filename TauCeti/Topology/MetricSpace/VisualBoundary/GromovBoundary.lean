/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Isometry
public import TauCeti.Topology.MetricSpace.VisualBoundary.Basic

/-!
# From the visual boundary to the Gromov boundary

Along a geodesic ray `ρ` the Gromov products are `(ρ s | ρ t)_(ρ 0) = min s t`. So a geodesic ray
converges at infinity, and asymptotic rays are equivalent at infinity. This defines a map from the
visual boundary of a pseudometric space to its Gromov boundary, which sends the class of `ρ` to the
class of the sequence `n ↦ ρ n`. The map commutes with the maps induced by isometries.

Suppose that the space is Gromov hyperbolic. Then `ρ t` converges in the Gromov bordification to the
image of the class of `ρ`, and the map of boundaries is injective: rays that are equivalent at
infinity are asymptotic. No completeness or properness is needed for this. Surjectivity, which does
need such hypotheses, is not treated here.

## Main definitions

* `Metric.VisualBoundary.toGromovBoundary`: the map from the visual boundary to the Gromov boundary.

## Main results

* `Isometry.convergesAtInfinity_comp`: a geodesic ray converges at infinity along every sequence of
  times that tends to infinity.
* `Metric.VisualBoundary.tendsto_ofSpace_toGromovBoundary`: in a Gromov hyperbolic space, a geodesic
  ray converges in the bordification to the boundary point that it defines.
* `Metric.VisualBoundary.toGromovBoundary_injective`: for a Gromov hyperbolic space, the map from
  the visual boundary to the Gromov boundary is injective.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Exercise 11.102 and Lemma 11.103.
-/

public section

open Filter Metric TauCeti Topology
open scoped NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {ρ σ : ℝ≥0 → X} {f : X → Y}
  {u : ℕ → ℝ≥0}

/-- The Gromov product of two points of a geodesic ray, based at the origin of the ray, is the
smaller of the two times. -/
theorem Isometry.gromovProduct_apply_zero (hρ : Isometry ρ) (s t : ℝ≥0) :
    gromovProduct (ρ 0) (ρ s) (ρ t) = min (s : ℝ) t := by
  rw [hρ.gromovProduct_eq, ← NNReal.isometry_coe.gromovProduct_eq, gromovProduct_real,
    NNReal.coe_zero]
  grind [s.coe_nonneg, t.coe_nonneg]

/-- A geodesic ray converges at infinity along every sequence of times that tends to infinity. -/
theorem Isometry.convergesAtInfinity_comp (hρ : Isometry ρ) (hu : Tendsto u atTop atTop) :
    ConvergesAtInfinity (ρ ∘ u) := by
  refine (convergesAtInfinity_iff (ρ 0)).2 ?_
  simp only [Function.comp_apply, hρ.gromovProduct_apply_zero]
  rw [← prod_atTop_atTop_eq]
  exact tendsto_inf_atTop _ (NNReal.tendsto_coe_atTop.2 (hu.comp tendsto_fst))
    (NNReal.tendsto_coe_atTop.2 (hu.comp tendsto_snd))

/-- A geodesic ray defines a sequence `n ↦ ρ n` that converges at infinity. -/
theorem Isometry.convergesAtInfinity_natCast (hρ : Isometry ρ) :
    ConvergesAtInfinity fun n : ℕ ↦ ρ n :=
  hρ.convergesAtInfinity_comp tendsto_natCast_atTop_atTop

namespace Metric

/-- Asymptotic geodesic rays are equivalent at infinity along every sequence of times that tends to
infinity. -/
theorem AsymptoticRays.equivalentAtInfinity_comp (h : AsymptoticRays ρ σ) (hρ : Isometry ρ)
    (hσ : Isometry σ) (hu : Tendsto u atTop atTop) : EquivalentAtInfinity (ρ ∘ u) (σ ∘ u) :=
  let ⟨C, hC⟩ := coarselyClose_iff.1 ((asymptoticRays_iff_coarselyClose hρ hσ).1 h)
  (hρ.convergesAtInfinity_comp hu).equivalentAtInfinity_of_coarselyClose
    (coarselyClose_iff.2 ⟨C, hC.comp_right u⟩)

/-- In a Gromov hyperbolic space, two geodesic rays are asymptotic if and only if the sequences
`n ↦ ρ n` and `n ↦ σ n` are equivalent at infinity. -/
theorem IsGromovHyperbolic.asymptoticRays_iff_equivalentAtInfinity (h : IsGromovHyperbolic X)
    (hρ : Isometry ρ) (hσ : Isometry σ) :
    AsymptoticRays ρ σ ↔ EquivalentAtInfinity (fun n : ℕ ↦ ρ n) fun n : ℕ ↦ σ n := by
  refine ⟨fun h ↦ h.equivalentAtInfinity_comp hρ hσ tendsto_natCast_atTop_atTop, fun hρσ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := isGromovHyperbolic_iff.1 h
  refine CoarselyClose.asymptoticRays
    (coarselyClose_iff.2 ⟨3 * dist (ρ 0) (σ 0) + 4 * δ, closeWith_iff.2 fun t ↦ ?_⟩)
  -- Compare `ρ t` with `σ t` through `ρ n` and `σ n`, for `n ≥ t` with `(ρ n | σ n) ≥ t`.
  obtain ⟨n, hn, htn⟩ := ((hρσ.tendsto (ρ 0)).eventually_ge_atTop (t : ℝ) |>.and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop t)).exists
  have hmin := hδ.min_min_gromovProduct_sub_le (ρ t) (ρ n) (σ n) (σ t) (ρ 0)
  have h₁ := hρ.gromovProduct_apply_zero t n
  have h₂ := hσ.gromovProduct_apply_zero n t
  rw [min_eq_left (NNReal.coe_le_coe.2 htn)] at h₁
  rw [min_eq_right (NNReal.coe_le_coe.2 htn)] at h₂
  have h₃ := gromovProduct_le_dist_add_gromovProduct (σ 0) (ρ 0) (σ n) (σ t)
  have h₄ := gromovProduct_eq (ρ 0) (ρ t) (σ t)
  have h₅ := dist_triangle (ρ 0) (σ 0) (σ t)
  have h₆ := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hρ⟩) t
  have h₇ := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hσ⟩) t
  grind [dist_comm, dist_nonneg]

namespace VisualBoundary

/-- The map from the visual boundary to the Gromov boundary. It sends the class of a geodesic ray
`ρ` to the class of the sequence `n ↦ ρ n`. -/
def toGromovBoundary : VisualBoundary X → GromovBoundary X :=
  lift (fun ρ hρ ↦ .mk (fun n : ℕ ↦ ρ n) hρ.convergesAtInfinity_natCast) fun _ _ hρ hσ h ↦
    GromovBoundary.mk_eq_mk (h.equivalentAtInfinity_comp hρ hσ tendsto_natCast_atTop_atTop)

@[simp]
theorem toGromovBoundary_mk (hρ : Isometry ρ) :
    toGromovBoundary (mk ρ hρ) = .mk (fun n : ℕ ↦ ρ n) hρ.convergesAtInfinity_natCast :=
  lift_mk ..

/-- The boundary point defined by a geodesic ray may be computed along any sequence of times that
tends to infinity. -/
theorem toGromovBoundary_mk_eq_mk_comp (hρ : Isometry ρ) (hu : Tendsto u atTop atTop) :
    toGromovBoundary (mk ρ hρ) = .mk (ρ ∘ u) (hρ.convergesAtInfinity_comp hu) := by
  rw [toGromovBoundary_mk]
  refine GromovBoundary.mk_eq_mk ((equivalentAtInfinity_iff (ρ 0)).2 ?_)
  simp only [Function.comp_apply, hρ.gromovProduct_apply_zero]
  exact tendsto_inf_atTop _ (NNReal.tendsto_coe_atTop.2 tendsto_natCast_atTop_atTop)
    (NNReal.tendsto_coe_atTop.2 hu)

/-- The maps induced by an isometry on the visual and the Gromov boundary correspond to one
another. -/
@[simp]
theorem toGromovBoundary_map (hf : Isometry f) (ξ : VisualBoundary X) :
    toGromovBoundary (ξ.map f hf) = (toGromovBoundary ξ).map f hf := by
  cases ξ with | mk ρ hρ => simp [Function.comp_def]

/-- The map from the visual to the Gromov boundary is equivariant for isometric actions. -/
@[to_additive (attr := simp)
/-- The map from the visual to the Gromov boundary is equivariant for isometric additive
actions. -/]
theorem toGromovBoundary_smul {M : Type*} [SMul M X] [IsIsometricSMul M X] (m : M)
    (ξ : VisualBoundary X) : toGromovBoundary (m • ξ) = m • toGromovBoundary ξ := by
  rw [smul_def, toGromovBoundary_map, GromovBoundary.smul_def]

/-- In a Gromov hyperbolic space, the map from the visual boundary to the Gromov boundary is
injective. -/
theorem toGromovBoundary_injective (h : IsGromovHyperbolic X) :
    Function.Injective (toGromovBoundary (X := X)) := fun ξ η hξη ↦ by
  cases ξ with | mk ρ hρ
  cases η with | mk σ hσ
  rw [toGromovBoundary_mk, toGromovBoundary_mk, GromovBoundary.mk_eq_mk_iff h] at hξη
  exact mk_eq_mk_iff.2 ((h.asymptoticRays_iff_equivalentAtInfinity hρ hσ).2 hξη)

/-- In a Gromov hyperbolic space, a geodesic ray converges in the Gromov bordification to the
boundary point that it defines. -/
theorem tendsto_ofSpace_toGromovBoundary (h : IsGromovHyperbolic X) (hρ : Isometry ρ) :
    Tendsto (fun t ↦ GromovBordification.ofSpace (ρ t)) atTop
      (𝓝 (.ofBoundary (toGromovBoundary (mk ρ hρ)))) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  rw [toGromovBoundary_mk_eq_mk_comp hρ hu]
  exact (GromovBordification.tendsto_ofSpace_nhds_iff h).2
    (GromovBordification.isRepresentedBy_mk (hρ.convergesAtInfinity_comp hu))

end VisualBoundary

end Metric

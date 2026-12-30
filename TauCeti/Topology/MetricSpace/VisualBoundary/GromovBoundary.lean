/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.Hyperbolic.Boundary.Real
public import TauCeti.Topology.MetricSpace.VisualBoundary.Basic

/-!
# From the visual boundary to the Gromov boundary

Along a geodesic ray `ρ` the Gromov products are `(ρ s | ρ t)_(ρ 0) = min s t`. So a geodesic ray
converges at infinity, and asymptotic rays are equivalent at infinity. This defines a map from the
visual boundary of a pseudometric space to its Gromov boundary, which sends the class of `ρ` to the
class of the sequence `n ↦ ρ n`. The map commutes with the maps induced by isometries.

Suppose that the space is Gromov hyperbolic. Then `ρ t` converges in the Gromov bordification to the
image of the class of `ρ`, and the map of boundaries is injective: rays that are equivalent at
infinity are asymptotic. No completeness or properness is needed for this. The map is also
surjective if the space is proper, geodesic and Gromov hyperbolic; this is not proved here.

## Main definitions

* `Metric.VisualBoundary.toGromovBoundary`: the map from the visual boundary to the Gromov boundary.

## Main results

* `Metric.IsGromovHyperbolic.asymptoticRays_iff_equivalentAtInfinity`: in a Gromov hyperbolic space,
  geodesic rays are asymptotic if and only if they are equivalent at infinity.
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
  {u v : ℕ → ℝ≥0}

namespace Metric

/-- Asymptotic geodesic rays are equivalent at infinity along any two sequences of times that tend
to infinity. -/
theorem AsymptoticRays.equivalentAtInfinity_comp (h : AsymptoticRays ρ σ) (hρ : Isometry ρ)
    (hσ : Isometry σ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    EquivalentAtInfinity (ρ ∘ u) (σ ∘ v) :=
  let ⟨C, hC⟩ := coarselyClose_iff.1 ((asymptoticRays_iff_coarselyClose hρ hσ).1 h)
  (hρ.equivalentAtInfinity_comp_of_tendsto_atTop hu hv).trans_coarselyClose
    (coarselyClose_iff.2 ⟨C, hC.comp_right v⟩)

/-- In a Gromov hyperbolic space, two geodesic rays are asymptotic if and only if they are
equivalent at infinity along two given sequences of times that tend to infinity. -/
theorem IsGromovHyperbolic.asymptoticRays_iff_equivalentAtInfinity (h : IsGromovHyperbolic X)
    (hρ : Isometry ρ) (hσ : Isometry σ) (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    AsymptoticRays ρ σ ↔ EquivalentAtInfinity (ρ ∘ u) (σ ∘ v) := by
  refine ⟨fun h ↦ h.equivalentAtInfinity_comp hρ hσ hu hv, fun hρσ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := isGromovHyperbolic_iff.1 h
  refine CoarselyClose.asymptoticRays
    (coarselyClose_iff.2 ⟨3 * dist (ρ 0) (σ 0) + 4 * δ, closeWith_iff.2 fun t ↦ ?_⟩)
  -- Compare `ρ t` with `σ t` through `ρ (u n)` and `σ (v n)`, for `n` with `u n ≥ t`, `v n ≥ t`
  -- and `(ρ (u n) | σ (v n)) ≥ t`.
  obtain ⟨n, hn, hun, hvn⟩ := ((hρσ.tendsto (ρ 0)).eventually_ge_atTop (t : ℝ) |>.and
    ((hu.eventually_ge_atTop t).and (hv.eventually_ge_atTop t))).exists
  rw [Function.comp_apply, Function.comp_apply] at hn
  have hmin := hδ.min_min_gromovProduct_sub_le (ρ t) (ρ (u n)) (σ (v n)) (σ t) (ρ 0)
  have h₁ := hρ.gromovProduct_nnreal_apply_zero t (u n)
  have h₂ := hσ.gromovProduct_nnreal_apply_zero (v n) t
  rw [min_eq_left (NNReal.coe_le_coe.2 hun)] at h₁
  rw [min_eq_right (NNReal.coe_le_coe.2 hvn)] at h₂
  have h₃ := gromovProduct_le_dist_add_gromovProduct (σ 0) (ρ 0) (σ (v n)) (σ t)
  have h₄ := gromovProduct_eq (ρ 0) (ρ t) (σ t)
  have h₅ := dist_triangle (ρ 0) (σ 0) (σ t)
  have h₆ := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hρ⟩) t
  have h₇ := dist_apply_of_mem_basedMinimizingRays (mem_basedMinimizingRays.2 ⟨rfl, hσ⟩) t
  grind [dist_comm, dist_nonneg]

namespace VisualBoundary

/-- The map from the visual boundary to the Gromov boundary. It sends the class of a geodesic ray
`ρ` to the class of the sequence `n ↦ ρ n`. -/
def toGromovBoundary : VisualBoundary X → GromovBoundary X :=
  lift (fun ρ hρ ↦ .mk (fun n : ℕ ↦ ρ n) hρ.convergesAtInfinity_nnreal_natCast) fun _ _ hρ hσ h ↦
    GromovBoundary.mk_eq_mk (h.equivalentAtInfinity_comp hρ hσ tendsto_natCast_atTop_atTop
      tendsto_natCast_atTop_atTop)

@[simp]
theorem toGromovBoundary_mk (hρ : Isometry ρ) :
    toGromovBoundary (mk ρ hρ) = .mk (fun n : ℕ ↦ ρ n) hρ.convergesAtInfinity_nnreal_natCast :=
  lift_mk ..

/-- The boundary point defined by a geodesic ray may be computed along any sequence of times that
tends to infinity. -/
theorem toGromovBoundary_mk_eq_mk_comp (hρ : Isometry ρ) (hu : Tendsto u atTop atTop) :
    toGromovBoundary (mk ρ hρ) = .mk (ρ ∘ u) (hρ.convergesAtInfinity_comp_of_tendsto_atTop hu) := by
  rw [toGromovBoundary_mk]
  exact GromovBoundary.mk_eq_mk ((AsymptoticRays.refl ρ).equivalentAtInfinity_comp hρ hρ
    tendsto_natCast_atTop_atTop hu)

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
  exact mk_eq_mk_iff.2 ((h.asymptoticRays_iff_equivalentAtInfinity hρ hσ tendsto_natCast_atTop_atTop
    tendsto_natCast_atTop_atTop).2 hξη)

/-- In a Gromov hyperbolic space, a geodesic ray converges in the Gromov bordification to the
boundary point that it defines. -/
theorem tendsto_ofSpace_toGromovBoundary (h : IsGromovHyperbolic X) (hρ : Isometry ρ) :
    Tendsto (fun t ↦ GromovBordification.ofSpace (ρ t)) atTop
      (𝓝 (.ofBoundary (toGromovBoundary (mk ρ hρ)))) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  rw [toGromovBoundary_mk_eq_mk_comp hρ hu]
  exact (GromovBordification.tendsto_ofSpace_nhds_iff h).2
    (GromovBordification.isRepresentedBy_mk (hρ.convergesAtInfinity_comp_of_tendsto_atTop hu))

end VisualBoundary

end Metric

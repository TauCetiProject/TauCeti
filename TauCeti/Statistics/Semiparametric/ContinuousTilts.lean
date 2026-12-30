/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.ModelPaths
import TauCeti.MeasureTheory.Function.L2Space.MeanZero.Density

/-!
# The path family of bounded continuous tilts

Let `P` be a probability measure on a topological space and `𝓜` a model. If every bounded tilt
`dP_t = (1 + t g) dP` in a bounded continuous direction `g` with `∫ g dP = 0` lies in `𝓜` for all
small `t ≥ 0`, these tilts form a path family `TauCeti.PathFamily.continuousTilts` in `𝓜`. Models
defined by regularity of a density are often preserved by continuous tilts and not by all bounded
measurable ones.

## Main results

* `TauCeti.PathFamily.continuousTilts`: the path family, with its paths
  (`TauCeti.PathFamily.continuousTilts_path`) and its scores
  (`TauCeti.PathFamily.continuousTilts_score`).
* `TauCeti.PathFamily.toSubmodule_tangentSpace_continuousTilts`: on a normal space whose
  σ-algebra contains the open sets and for a weakly regular `P`, the tangent space of this family is
  all of `L²₀(P)`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
  pp. 362–365.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace TauCeti.PathFamily

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {P : Measure X}
  [IsProbabilityMeasure P] {𝓜 : Set (Measure X)}

/-- The path family of the bounded tilts `dP_t = (1 + t g) dP` in all bounded continuous directions
`g` with `∫ g dP = 0`, cut off with the bound `‖g‖`, in a model `𝓜` that contains each of these
tilts for all small `t ≥ 0`. -/
def continuousTilts [OpensMeasurableSpace X]
    (h : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂P = 0 → ∀ᶠ t in 𝓝[≥] 0, P.tiltPath g ‖g‖ t ∈ 𝓜) :
    PathFamily 𝓜 P P {g : X →ᵇ ℝ // ∫ x, g x ∂P = 0} where
  path g := P.tiltPath g.val ‖g.val‖
  score g := (MemLp.of_bound (p := 2) g.val.continuous.aestronglyMeasurable ‖g.val‖
    (ae_of_all P g.val.norm_coe_le_norm)).toLp g.val
  isProbabilityMeasure g := Measure.isProbabilityMeasure_tiltPath
    g.val.continuous.aestronglyMeasurable (ae_of_all _ g.val.norm_coe_le_norm) g.property
  path_zero _ := Measure.tiltPath_zero_right ..
  eventually_mem g := h g.val g.property
  hasPathScore g := (Measure.hasPathScore_tiltPath g.val.continuous.aestronglyMeasurable
    (ae_of_all _ g.val.norm_coe_le_norm)).congr_ae <| by
      rw [Measure.tiltPath_zero_right]
      exact (MemLp.coeFn_toLp _).symm

@[simp]
theorem continuousTilts_path [OpensMeasurableSpace X]
    (h : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂P = 0 → ∀ᶠ t in 𝓝[≥] 0, P.tiltPath g ‖g‖ t ∈ 𝓜)
    (g : {g : X →ᵇ ℝ // ∫ x, g x ∂P = 0}) (t : ℝ) :
    (continuousTilts h).path g t = P.tiltPath g.val ‖g.val‖ t :=
  (rfl)

/-- The score of the tilt in the direction `g` is the class of `g`. -/
theorem continuousTilts_score [OpensMeasurableSpace X]
    (h : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂P = 0 → ∀ᶠ t in 𝓝[≥] 0, P.tiltPath g ‖g‖ t ∈ 𝓜)
    (g : {g : X →ᵇ ℝ // ∫ x, g x ∂P = 0}) : (continuousTilts h).score g =ᵐ[P] g.val :=
  MemLp.coeFn_toLp (MemLp.of_bound g.val.continuous.aestronglyMeasurable ‖g.val‖
    (ae_of_all P g.val.norm_coe_le_norm))

/-- **The tangent space of the bounded continuous tilts.** On a normal space whose
σ-algebra contains the open sets and for a weakly regular probability measure `P`, the scores of the
bounded continuous tilts are dense in `L²₀(P)`, so their tangent space is all of `L²₀(P)`. -/
@[simp]
theorem toSubmodule_tangentSpace_continuousTilts [OpensMeasurableSpace X] [NormalSpace X]
    [P.WeaklyRegular]
    (h : ∀ g : X →ᵇ ℝ, ∫ x, g x ∂P = 0 → ∀ᶠ t in 𝓝[≥] 0, P.tiltPath g ‖g‖ t ∈ 𝓜) :
    (continuousTilts h).tangentSpace.toSubmodule = P.meanZeroL2 ℝ := by
  refine le_antisymm (tangentSpace_le_meanZeroL2 _) fun u hu ↦ ?_
  refine closure_minimal ?_ (ClosedSubmodule.isClosed _)
    (P.meanZeroL2_subset_closure_boundedContinuous ℝ (E := ℝ) hu)
  rintro v ⟨hv, g, hvg⟩
  have hg : ∫ x, g x ∂P = 0 :=
    (integral_congr_ae hvg).symm.trans (Measure.mem_meanZeroL2_iff.mp hv)
  have hs : (continuousTilts h).score ⟨g, hg⟩ = v :=
    Lp.ext ((continuousTilts_score h ⟨g, hg⟩).trans hvg.symm)
  exact hs ▸ score_mem_tangentSpace _ _

end TauCeti.PathFamily

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Semiparametric.PathScore.Basic
public import TauCeti.Statistics.Semiparametric.ScoreSpace
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# Families of differentiable paths in a statistical model

A `TauCeti.PathFamily` consists of probability paths through the same law, each differentiable
in quadratic mean from the right and locally in the model. The closed span of their scores
is the tangent space used to define pathwise derivatives and efficiency bounds. The choice of
paths is part of the data, so different families in the same model can give different bounds.

The bounded tilts `TauCeti.PathFamily.boundedTilts` in given mean-zero directions form such a
family in the model of all probability measures; when the directions include every essentially
bounded element of `L²₀(P)`, its tangent space is all of `L²₀(P)`
(`TauCeti.PathFamily.toSubmodule_tangentSpace_boundedTilts`). The tilts in all bounded measurable
mean-zero directions form the family `TauCeti.PathFamily.nonparametricTilts` in the model of all
measures, with tangent space `L²₀(P)`
(`TauCeti.PathFamily.toSubmodule_tangentSpace_nonparametricTilts`).

See A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §25.3,
pp. 362–365, for tangent sets of chosen submodels.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] {𝓜 : Set (Measure X)} {P ν : Measure X}

/-- An indexed family of differentiable probability paths through `P`. Each path locally takes
values in the model `𝓜` on the right of zero, including zero itself. The common reference
measure `ν` is σ-finite and dominates every law on every path. -/
structure PathFamily (𝓜 : Set (Measure X)) (P ν : Measure X) [SigmaFinite ν] (ι : Type*) where
  /-- The indexed paths of measures. -/
  path : ι → ℝ → Measure X
  /-- The scores at the base law, as almost-everywhere equivalence classes. -/
  score : ι → Lp ℝ 2 P
  /-- Every measure on a path is a probability measure. -/
  isProbabilityMeasure : ∀ i t, IsProbabilityMeasure (path i t)
  /-- The common law at zero. -/
  path_zero : ∀ i, path i 0 = P
  /-- Each path is in the model for all sufficiently small nonnegative parameters. -/
  eventually_mem : ∀ i, ∀ᶠ t in 𝓝[≥] 0, path i t ∈ 𝓜
  /-- Right differentiability in quadratic mean, with the given score. -/
  hasPathScore : ∀ i, Measure.HasPathScore ν (path i) (score i)

attribute [instance] PathFamily.isProbabilityMeasure
attribute [simp] PathFamily.path_zero

namespace PathFamily

variable [SigmaFinite ν] {F G : PathFamily 𝓜 P ν ι}

/-- Two path families are equal if their paths agree at every index and parameter value. -/
@[ext]
theorem ext (h : ∀ i t, F.path i t = G.path i t) : F = G := by
  have hp (i : ι) : F.path i = G.path i := funext (h i)
  have hs : F.score = G.score := by
    funext i
    apply Lp.ext
    have hg : Measure.HasPathScore ν (F.path i) (G.score i) := hp i ▸ G.hasPathScore i
    simpa only [F.path_zero] using (F.hasPathScore i).ae_eq hg
  have hpath := funext hp
  cases F
  cases G
  simp_all

/-- An index witnesses that the base law is a probability measure. -/
theorem isProbabilityMeasure_base (F : PathFamily 𝓜 P ν ι) (i : ι) : IsProbabilityMeasure P :=
  F.path_zero i ▸ F.isProbabilityMeasure i 0

/-- An index witnesses that the base law belongs to the model. -/
theorem base_mem (F : PathFamily 𝓜 P ν ι) (i : ι) : P ∈ 𝓜 := by
  have h := mem_of_mem_nhdsWithin (self_mem_Ici : (0 : ℝ) ∈ Ici 0) (F.eventually_mem i)
  simpa only [F.path_zero, mem_ofPred_eq] using h

/-- Every path score has integral zero under the base law. -/
theorem integral_score_eq_zero (F : PathFamily 𝓜 P ν ι) (i : ι) :
    ∫ x, F.score i x ∂P = 0 := by
  simpa only [F.path_zero] using (F.hasPathScore i).integral_eq_zero

/-- The tangent space of a family is the closed linear span of its scores. -/
def tangentSpace (F : PathFamily 𝓜 P ν ι) : ClosedSubmodule ℝ (Lp ℝ 2 P) :=
  P.tangentSpace (range F.score)

theorem tangentSpace_def (F : PathFamily 𝓜 P ν ι) :
    F.tangentSpace = P.tangentSpace (range F.score) :=
  (rfl)

/-- Every score belongs to the tangent space of its family. -/
@[simp]
theorem score_mem_tangentSpace (F : PathFamily 𝓜 P ν ι) (i : ι) :
    F.score i ∈ F.tangentSpace := by
  rw [tangentSpace_def]
  exact Measure.mem_tangentSpace_of_mem (mem_range_self i)

/-- The tangent space of a family of probability paths is contained in the mean-zero subspace. -/
theorem tangentSpace_le_meanZeroL2 [IsFiniteMeasure P] (F : PathFamily 𝓜 P ν ι) :
    F.tangentSpace.toSubmodule ≤ P.meanZeroL2 ℝ := by
  rw [tangentSpace_def]
  apply Measure.tangentSpace_le_meanZeroL2
  rintro _ ⟨i, rfl⟩
  exact Measure.mem_meanZeroL2_iff.mpr (F.integral_score_eq_zero i)

/-- The probability paths given by bounded tilts in the supplied mean-zero directions, in the
model of all probability measures. The bounds may vary with the direction. -/
def boundedTilts (P : Measure X) [IsProbabilityMeasure P] (g : ι → Lp ℝ 2 P) (C : ι → ℝ)
    (hC : ∀ i, ∀ᵐ x ∂P, |g i x| ≤ C i) (hmean : ∀ i, ∫ x, g i x ∂P = 0) :
    PathFamily {Q | IsProbabilityMeasure Q} P P ι where
  path i := P.tiltPath (g i) (C i)
  score := g
  isProbabilityMeasure i :=
    Measure.isProbabilityMeasure_tiltPath (Lp.aestronglyMeasurable (g i)) (hC i) (hmean i)
  path_zero _ := Measure.tiltPath_zero_right ..
  eventually_mem i := Eventually.of_forall
    (Measure.isProbabilityMeasure_tiltPath (Lp.aestronglyMeasurable (g i)) (hC i) (hmean i))
  hasPathScore i := Measure.hasPathScore_tiltPath (Lp.aestronglyMeasurable (g i)) (hC i)

@[simp]
theorem boundedTilts_path (P : Measure X) [IsProbabilityMeasure P] (g : ι → Lp ℝ 2 P)
    (C : ι → ℝ) (hC : ∀ i, ∀ᵐ x ∂P, |g i x| ≤ C i) (hmean : ∀ i, ∫ x, g i x ∂P = 0)
    (i : ι) (t : ℝ) :
    (boundedTilts P g C hC hmean).path i t = P.tiltPath (g i) (C i) t :=
  (rfl)

@[simp]
theorem boundedTilts_score (P : Measure X) [IsProbabilityMeasure P] (g : ι → Lp ℝ 2 P)
    (C : ι → ℝ) (hC : ∀ i, ∀ᵐ x ∂P, |g i x| ≤ C i) (hmean : ∀ i, ∫ x, g i x ∂P = 0)
    (i : ι) :
    (boundedTilts P g C hC hmean).score i = g i :=
  (rfl)

/-- **The nonparametric tangent space.** If the directions of the bounded tilts include every
essentially bounded element of `L²₀(P)`, the tangent space of the bounded tilts is all of
`L²₀(P)`, since the bounded mean-zero elements are dense in it. -/
theorem toSubmodule_tangentSpace_boundedTilts (P : Measure X) [IsProbabilityMeasure P]
    (g : ι → Lp ℝ 2 P) (C : ι → ℝ) (hC : ∀ i, ∀ᵐ x ∂P, |g i x| ≤ C i)
    (hmean : ∀ i, ∫ x, g i x ∂P = 0)
    (hg : ∀ u ∈ P.meanZeroL2 ℝ, (∃ c, ∀ᵐ x ∂P, |u x| ≤ c) → u ∈ range g) :
    (boundedTilts P g C hC hmean).tangentSpace.toSubmodule = P.meanZeroL2 ℝ := by
  refine le_antisymm (tangentSpace_le_meanZeroL2 _) fun u hu ↦ ?_
  refine closure_minimal ?_ (ClosedSubmodule.isClosed _)
    (P.meanZeroL2_subset_closure_bounded ℝ (E := ℝ) hu)
  rintro v ⟨hv, c, hc⟩
  obtain ⟨i, rfl⟩ := hg v hv ⟨c, by simpa using hc⟩
  exact score_mem_tangentSpace _ i

/-- For a finite measure, the directions of `nonparametricTilts` are square integrable. -/
private theorem memLp_two_of_abs_le (P : Measure X) [IsFiniteMeasure P]
    (p : {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0}) :
    MemLp p.val.1 2 P :=
  MemLp.of_bound p.property.1.aestronglyMeasurable p.val.2
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (p.property.2.1 x))

/-- The *nonparametric* path family through a probability measure `P`: the bounded tilts
`dP_t = (1 + t g) dP` in all bounded measurable directions `g` with `∫ g dP = 0`, in the model of
all measures. It is indexed by the pairs `(g, C)` of such a direction and a bound `C` of `|g|`. -/
def nonparametricTilts (P : Measure X) [IsProbabilityMeasure P] :
    PathFamily univ P P
      {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0} where
  path p := P.tiltPath p.val.1 p.val.2
  score p := (memLp_two_of_abs_le P p).toLp p.val.1
  isProbabilityMeasure p := Measure.isProbabilityMeasure_tiltPath
    p.property.1.aestronglyMeasurable (ae_of_all _ p.property.2.1) p.property.2.2
  path_zero _ := Measure.tiltPath_zero_right ..
  eventually_mem _ := Eventually.of_forall fun _ ↦ mem_univ _
  hasPathScore p := (Measure.hasPathScore_tiltPath p.property.1.aestronglyMeasurable
    (ae_of_all _ p.property.2.1)).congr_ae <| by
      rw [Measure.tiltPath_zero_right]
      exact (MemLp.coeFn_toLp _).symm

@[simp]
theorem nonparametricTilts_path (P : Measure X) [IsProbabilityMeasure P]
    (p : {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0})
    (t : ℝ) : (nonparametricTilts P).path p t = P.tiltPath p.val.1 p.val.2 t :=
  (rfl)

/-- The score of the bounded tilt in the direction `g` is the class of `g`. -/
theorem nonparametricTilts_score (P : Measure X) [IsProbabilityMeasure P]
    (p : {p : (X → ℝ) × ℝ // Measurable p.1 ∧ (∀ x, |p.1 x| ≤ p.2) ∧ ∫ x, p.1 x ∂P = 0}) :
    (nonparametricTilts P).score p =ᵐ[P] p.val.1 :=
  MemLp.coeFn_toLp (memLp_two_of_abs_le P p)

/-- The tangent space of the nonparametric path family is all of `L²₀(P)`. -/
@[simp]
theorem toSubmodule_tangentSpace_nonparametricTilts (P : Measure X) [IsProbabilityMeasure P] :
    (nonparametricTilts P).tangentSpace.toSubmodule = P.meanZeroL2 ℝ := by
  -- every bounded element of `L²₀(P)` has a bounded measurable representative, so is a score
  have hcov : ∀ u ∈ P.meanZeroL2 ℝ, (∃ c, ∀ᵐ x ∂P, |u x| ≤ c) →
      u ∈ range (nonparametricTilts P).score := by
    rintro u hu ⟨c, hc⟩
    obtain ⟨v, hv, hvu, hb⟩ :=
      (Lp.aestronglyMeasurable u).exists_stronglyMeasurable_ae_eq_norm_le (C := c) (by simpa)
    refine ⟨⟨(v, max c 0), hv.measurable, fun x ↦ by simpa using hb x, ?_⟩,
      Lp.ext ((nonparametricTilts_score P _).trans hvu.symm)⟩
    exact (integral_congr_ae hvu).symm.trans (Measure.mem_meanZeroL2_iff.mp hu)
  have hC : ∀ p, ∀ᵐ x ∂P, |(nonparametricTilts P).score p x| ≤ p.val.2 := fun p ↦ by
    filter_upwards [nonparametricTilts_score P p] with x hx
    exact hx ▸ p.property.2.1 x
  -- the tilts by the scores have the same tangent space, since they have the same scores
  have hscore : (boundedTilts P _ _ hC (integral_score_eq_zero _)).score =
      (nonparametricTilts P).score := funext fun p ↦ boundedTilts_score ..
  rw [← toSubmodule_tangentSpace_boundedTilts P _ _ hC (integral_score_eq_zero _) hcov,
    tangentSpace_def, tangentSpace_def, hscore]

end PathFamily

open scoped InnerProductSpace in
/-- A vector of the tangent space orthogonal to every score vanishes. -/
theorem eq_zero_of_mem_tangentSpace_of_inner_score_eq_zero
    [SigmaFinite ν] {F : PathFamily 𝓜 P ν ι} {w : Lp ℝ 2 P}
    (hw : w ∈ F.tangentSpace) (h : ∀ i, ⟪F.score i, w⟫_ℝ = 0) : w = 0 := by
  have hperp : w ∈ F.tangentSpace.toSubmoduleᗮ := by
    rw [F.tangentSpace_def, Measure.mem_orthogonal_tangentSpace_iff]
    rintro g ⟨i, rfl⟩
    exact h i
  exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hw hperp)

end TauCeti

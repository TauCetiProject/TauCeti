/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import TauCeti.Analysis.Calculus.Sard.NonvanishingApprox

/-!
# Homotoping a map off a point of a higher-dimensional chart

Let `D` be a closed subset of a finite-dimensional real normed space `E`, let `Y` be a Hausdorff
space, and let `φ` be a chart of `Y` with values in a finite-dimensional real normed space `F`
whose target contains a ball `B = ball c r`. If `dim E < dim F`, then every map `f : D → Y` is
homotopic, relative to the points that `f` sends outside `φ⁻¹(B)`, to a map that misses a point
of `φ⁻¹(B)`.

This is the key lemma behind cellular approximation, where `D` is a cube or a disk, `Y` is a
complex `Z ∪ eⁿ` with a cell attached, and `φ` is the inverse of the characteristic map on the
open cell. Hatcher's proof approximates `f` by a map that is linear on the simplices of a fine
subdivision. Here the approximation comes from differentiable maps instead:

* since `dim E < dim F`, the map `φ ∘ f - c`, restricted to the closed set of points sent into
  `φ⁻¹(closedBall c (r / 2))`, is approximated uniformly within `r / 8` by a continuous map
  `E → F` without zeros (`TauCeti.exists_continuous_forall_ne_zero_norm_sub_lt`, which extends
  by Tietze and approximates by a differentiable map whose range has dense complement). Adding
  `c` back gives a continuous map `G : E → F` that misses the point `p = c`;
* a bump function (`ContDiffBump`) equal to `1` on `closedBall c (r / 4)` and supported in
  `ball c (r / 2)` interpolates between `φ ∘ f` and `G`. The interpolated map agrees with `G`,
  hence avoids `p`, where `φ ∘ f` lies in `closedBall c (r / 4)`, and moves `φ ∘ f` by less than
  `r / 8` elsewhere, hence also avoids `p` there;
* the straight-line homotopy in the chart from `φ ∘ f` to the interpolated map stays in
  `ball c r` and is stationary wherever the bump function vanishes, so it glues with the constant
  homotopy outside the chart (`ContinuousMap.exists_homotopyRel_of_segment_subset_target`).

## Main results

* `ContinuousMap.exists_homotopyRel_of_segment_subset_target`: a map can be moved along straight
  lines in a chart, relative to the points that do not move, provided the closure of the moving
  points stays in the chart.
* `ContinuousMap.exists_homotopyRel_notMem_range`: a map from a closed subset of a space of
  smaller dimension is homotopic, relative to the preimage of the complement of `φ⁻¹(B)`, to a
  map missing a point of `φ⁻¹(B)` and still sending the points sent into the chart into the
  chart.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Lemma 4.10.
-/

public section

open Set Metric Module

namespace ContinuousMap

section Chart

variable {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- **Straight-line homotopy inside a chart.** Let `φ` be a chart of `Y` with values in a real
topological vector space, and let `w` assign a new chart value, continuously, to each point that
`f` sends into the chart, so that the segment from `φ (f x)` to `w x` stays in the target. If the
closure of the set of points that actually move stays inside `f ⁻¹' φ.source`, then `f` is
homotopic, relative to any set of points that do not move, to the map equal to `φ.symm ∘ w` on
`f ⁻¹' φ.source` and to `f` elsewhere. -/
theorem exists_homotopyRel_of_segment_subset_target (f : C(X, Y)) (φ : OpenPartialHomeomorph Y F)
    {w : X → F} (hw : ContinuousOn w (f ⁻¹' φ.source))
    (hclosure : closure {x | f x ∈ φ.source ∧ w x ≠ φ (f x)} ⊆ f ⁻¹' φ.source)
    (hseg : ∀ x, f x ∈ φ.source → segment ℝ (φ (f x)) (w x) ⊆ φ.target)
    {S : Set X} (hS : ∀ x ∈ S, f x ∈ φ.source → w x = φ (f x)) :
    ∃ g : C(X, Y), (∀ x, f x ∈ φ.source → g x = φ.symm (w x)) ∧
      (∀ x, f x ∉ φ.source → g x = f x) ∧ Nonempty (f.HomotopyRel g S) := by
  classical
  have hmem : ∀ (t : unitInterval) x, f x ∈ φ.source →
      (t : ℝ) • (w x - φ (f x)) + φ (f x) ∈ φ.target := fun t x hx =>
    hseg x hx (AffineMap.lineMap_apply_module' (φ (f x)) (w x) (t : ℝ) ▸
      lineMap_mem_segment ℝ _ _ t.property)
  let H : unitInterval × X → Y := fun q =>
    if f q.2 ∈ φ.source then φ.symm ((q.1 : ℝ) • (w q.2 - φ (f q.2)) + φ (f q.2)) else f q.2
  have hH_eq : ∀ q : unitInterval × X, (f q.2 ∈ φ.source → w q.2 = φ (f q.2)) → H q = f q.2 :=
    fun q h => by simp +contextual [H, h, φ.left_inv]
  have hHc : Continuous H := by
    set M := closure {x | f x ∈ φ.source ∧ w x ≠ φ (f x)}
    have hcover : {q : unitInterval × X | f q.2 ∈ φ.source} ∪ {q | q.2 ∉ M} = univ :=
      eq_univ_of_forall fun q => (em (q.2 ∈ M)).imp (fun h => hclosure h) id
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isOpen ?_ ?_
      (φ.open_source.preimage (f.continuous.comp continuous_snd))
      (isClosed_closure.isOpen_compl.preimage continuous_snd)
    · have hφf : ContinuousOn (fun q : unitInterval × X => φ (f q.2))
          {q | f q.2 ∈ φ.source} :=
        φ.continuousOn.comp (f.continuous.comp continuous_snd).continuousOn fun q hq => hq
      have hw' : ContinuousOn (fun q : unitInterval × X => w q.2) {q | f q.2 ∈ φ.source} :=
        hw.comp continuous_snd.continuousOn fun q hq => hq
      refine ContinuousOn.congr ?_ fun q hq => ite_eq_left hq
      exact φ.continuousOn_symm.comp
        ((ContinuousOn.smul (by fun_prop) (hw'.sub hφf)).add hφf) fun q hq => hmem q.1 q.2 hq
    · refine (f.continuous.comp continuous_snd).continuousOn.congr fun q hq =>
        hH_eq q fun hx => of_not_not fun hne => hq (subset_closure ⟨hx, hne⟩)
  refine ⟨⟨fun x => H (1, x), hHc.comp (continuous_const.prodMk continuous_id)⟩,
    fun x hx => ?_, fun x hx => ite_eq_right hx,
    ⟨{ toFun := H
       continuous_toFun := hHc
       map_zero_left := fun x => ?_
       map_one_left := fun x => rfl
       prop' := fun t x hx => hH_eq (t, x) (hS x hx) }⟩⟩
  · simp [H, hx]
  · simp +contextual [H, φ.left_inv]

end Chart

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [T2Space Y]

omit [FiniteDimensional ℝ F] in
/-- A continuous map `G : E → F` approximating `φ ∘ f` within `r / 8` on the points sent into the
chart `closedBall c (r / 2)`, together with a point `p` of `ball c (r / 8)` that `G` misses. -/
private lemma exists_continuous_approx_notMem_range {D : Set E} (f : C(D, Y))
    (hD : IsClosed D) (hEF : finrank ℝ E < finrank ℝ F) (φ : OpenPartialHomeomorph Y F) {c : F}
    {r : ℝ} (hr : 0 < r) (hφ : ball c r ⊆ φ.target) :
    ∃ G : E → F, Continuous G ∧
      (∀ x : D, f x ∈ φ.symm '' closedBall c (r / 2) → dist (G x) (φ (f x)) < r / 8) ∧
      ∃ p ∈ ball c (r / 8), p ∉ range G := by
  classical
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hEF)
  have hsub : closedBall c (r / 2) ⊆ φ.target :=
    (closedBall_subset_ball (by linarith)).trans hφ
  set K : Set D := f ⁻¹' (φ.symm '' closedBall c (r / 2))
  have hK : IsClosed K :=
    ((isCompact_closedBall c _).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub)).isClosed.preimage f.continuous
  have hKsource : K ⊆ f ⁻¹' φ.source :=
    preimage_mono (φ.mapsTo_symm.mono_left hsub).image_subset
  -- Extend `φ ∘ f - c` by zero off `D`, approximate it by a map `h` without zeros, and translate
  -- back by `c`, so that `c` is not a value.
  let u : E → F := fun y ↦ if hy : y ∈ D then φ (f ⟨y, hy⟩) - c else 0
  have hu : u ∘ Subtype.val = fun x : D ↦ φ (f x) - c := funext fun x ↦ dite_eq_left x.property
  have huK : ContinuousOn u (K : Set E) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_image_iff, hu]
    exact ((φ.continuousOn.comp f.continuous.continuousOn fun x hx ↦ hx).mono hKsource).sub
      continuousOn_const
  obtain ⟨h, hh, hh₀, hhu⟩ := TauCeti.exists_continuous_forall_ne_zero_norm_sub_lt hEF
    (hK.trans hD) huK (show (0 : ℝ) < r / 8 by positivity)
  refine ⟨fun y ↦ h y + c, hh.add continuous_const, fun x hx ↦ ?_, c,
    mem_ball_self (by positivity), fun ⟨y, hy⟩ ↦ hh₀ y (add_eq_right.1 hy)⟩
  have := hhu x ⟨x, hx, rfl⟩
  rw [show u x = φ (f x) - c from congrFun hu x] at this
  rwa [dist_eq_norm, show h x + c - φ (f x) = h x - (φ (f x) - c) by abel]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Interpolating `φ ∘ f` towards a map `G` that is close to it on `closedBall c (r / 2)`, by a
bump function, gives a new chart value `w x` for each point sent into the chart. Moving along the
straight segments stays in the chart, points that are not sent into `φ.symm '' ball c r` do not
move, the map equals `G` where `φ ∘ f` lies in `closedBall c (r / 4)`, and no point moves by
`r / 8` or more. -/
private lemma exists_chart_value_interpolation {D : Set E} (f : C(D, Y))
    (φ : OpenPartialHomeomorph Y F) {c : F} {r : ℝ} (hr : 0 < r) (hφ : ball c r ⊆ φ.target)
    {G : E → F} (hG : Continuous G)
    (hGu : ∀ x : D, f x ∈ φ.symm '' closedBall c (r / 2) → dist (G x) (φ (f x)) < r / 8) :
    ∃ w : D → F, ContinuousOn w (f ⁻¹' φ.source) ∧
      closure {x | f x ∈ φ.source ∧ w x ≠ φ (f x)} ⊆ f ⁻¹' φ.source ∧
      (∀ x, f x ∈ φ.source → segment ℝ (φ (f x)) (w x) ⊆ φ.target) ∧
      (∀ x ∈ (f ⁻¹' (φ.symm '' ball c r))ᶜ, f x ∈ φ.source → w x = φ (f x)) ∧
      (∀ x, f x ∈ φ.source → dist (φ (f x)) c ≤ r / 4 → w x = G x) ∧
      ∀ x, f x ∈ φ.source → dist (φ (f x)) (w x) < r / 8 := by
  have hsub : closedBall c (r / 2) ⊆ φ.target :=
    (closedBall_subset_ball (by linarith)).trans hφ
  set K : Set D := f ⁻¹' (φ.symm '' closedBall c (r / 2))
  have hK : IsClosed K :=
    ((isCompact_closedBall c _).image_of_continuousOn
      (φ.continuousOn_symm.mono hsub)).isClosed.preimage f.continuous
  have hKsource : K ⊆ f ⁻¹' φ.source :=
    preimage_mono (φ.mapsTo_symm.mono_left hsub).image_subset
  -- A bump function equal to `1` on `closedBall c (r / 4)` and supported in `ball c (r / 2)`.
  let β : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hβ_zero : ∀ y, β y ≠ 0 → dist y c < r / 2 := fun y hy =>
    lt_of_not_ge fun h => hy (β.zero_of_le_dist h)
  let d : D → F := fun x => β (φ (f x)) • (G x - φ (f x))
  have hK_of : ∀ x, f x ∈ φ.source → β (φ (f x)) ≠ 0 → x ∈ K := fun x hx hβ =>
    ⟨φ (f x), mem_closedBall.2 (hβ_zero _ hβ).le, φ.left_inv hx⟩
  have hd_lt : ∀ x, f x ∈ φ.source → ‖d x‖ < r / 8 := by
    intro x hx
    by_cases hβ : β (φ (f x)) = 0
    · simpa [d, hβ] using (by positivity : (0 : ℝ) < r / 8)
    · calc ‖d x‖ = β (φ (f x)) * ‖G x - φ (f x)‖ := by
            simp [d, norm_smul, abs_of_nonneg β.nonneg]
        _ ≤ ‖G x - φ (f x)‖ := mul_le_of_le_one_left (norm_nonneg _) β.le_one
        _ < r / 8 := by rw [← dist_eq_norm]; exact hGu x (hK_of x hx hβ)
  have hφf : ContinuousOn (fun x => φ (f x)) (f ⁻¹' φ.source) :=
    φ.continuousOn.comp f.continuous.continuousOn fun x hx => hx
  refine ⟨fun x => φ (f x) + d x, hφf.add ((β.continuous.comp_continuousOn hφf).smul
      ((hG.comp continuous_subtypeVal).continuousOn.sub hφf)), ?_, ?_, ?_, ?_, ?_⟩
  · refine (closure_minimal ?_ hK).trans hKsource
    intro x hx
    exact hK_of x hx.1 fun hβ => hx.2 (by simp [d, hβ])
  · intro x hx
    by_cases hβ : β (φ (f x)) = 0
    · simpa [d, hβ] using φ.map_source hx
    · refine ((convex_ball (φ (f x)) (r / 8)).segment_subset (mem_ball_self (by positivity))
        ?_).trans ((ball_subset_ball' ?_).trans hφ)
      · simpa [mem_ball, dist_eq_norm] using hd_lt x hx
      · linarith [hβ_zero _ hβ]
  · intro x hx hs
    by_contra hne
    have hβ : β (φ (f x)) ≠ 0 := fun hβ => hne (by simp [d, hβ])
    exact hx ⟨φ (f x), mem_ball.2 ((hβ_zero _ hβ).trans (by linarith)), φ.left_inv hs⟩
  · intro x _ hc
    simp [d, β.one_of_mem_closedBall (mem_closedBall.2 hc)]
  · intro x hx
    simpa [dist_eq_norm, d] using hd_lt x hx

omit [FiniteDimensional ℝ F] in
/-- **Homotoping a map off a point of a higher-dimensional chart** (Hatcher, Lemma 4.10). Let
`D` be a closed subset of `E`, and let `φ` be a chart of the Hausdorff space `Y` into `F` whose
target contains `ball c r`. If `finrank ℝ E < finrank ℝ F` (so `F` is finite dimensional), then
every map `f : D → Y` is homotopic, relative to the points that `f` does not send into
`φ.symm '' ball c r`, to a map `g` missing the point `φ.symm p` for some `p ∈ ball c r`. The map
`g` sends the points that `f` sends into the chart into the chart. -/
theorem exists_homotopyRel_notMem_range {D : Set E} (f : C(D, Y)) (hD : IsClosed D)
    (hEF : finrank ℝ E < finrank ℝ F) (φ : OpenPartialHomeomorph Y F) {c : F} {r : ℝ}
    (hr : 0 < r) (hφ : ball c r ⊆ φ.target) :
    ∃ g : C(D, Y), Nonempty (f.HomotopyRel g (f ⁻¹' (φ.symm '' ball c r))ᶜ) ∧
      (∀ x, f x ∈ φ.source → g x ∈ φ.source) ∧ ∃ p ∈ ball c r, φ.symm p ∉ range g := by
  -- `hEF` forces `F` to be finite dimensional, since `finrank` is `0` otherwise.
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hEF)
  obtain ⟨G, hG, hGu, p, hp, hpG⟩ := exists_continuous_approx_notMem_range f hD hEF φ hr hφ
  obtain ⟨w, hw, hcl, hseg, hS, hwG, hwd⟩ := exists_chart_value_interpolation f φ hr hφ hG hGu
  obtain ⟨g, hg, hg', ⟨Hf⟩⟩ := f.exists_homotopyRel_of_segment_subset_target φ hw hcl hseg hS
  refine ⟨g, ⟨Hf⟩, fun x hx ↦ ?_, p, ball_subset_ball (by linarith) hp, ?_⟩
  · rw [hg x hx]
    exact φ.map_target (hseg x hx (right_mem_segment _ _ _))
  rintro ⟨x, hx⟩
  have hpt : p ∈ φ.target := hφ (ball_subset_ball (by linarith) hp)
  by_cases hs : f x ∈ φ.source
  · -- Inside the chart, `g x = φ.symm (w x)`, so `w x = p`.
    have hv := φ.symm.injOn (by rw [φ.symm_source]; exact hseg x hs (right_mem_segment _ _ _))
      (by rw [φ.symm_source]; exact hpt) ((hg x hs).symm.trans hx)
    by_cases hc : dist (φ (f x)) c ≤ r / 4
    · exact hpG ⟨x, by rw [← hv, hwG x hs hc]⟩
    · have := dist_triangle (φ (f x)) (w x) c
      rw [mem_ball, ← hv] at hp
      linarith [hwd x hs]
  · rw [hg' x hs] at hx
    exact hs (hx ▸ φ.map_target hpt)

end ContinuousMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Stable values and essential maps

A value `y` of a continuous map `f : X → Y` into a metric space is *stable* if every continuous
map uniformly close to `f` still takes the value `y`. A continuous map `f : X → Y` is *essential
relative to* a subset `B ⊆ Y` if no continuous map `X → Y` with values in `B` agrees with `f` on
`f⁻¹(B)`: the part of `X` that `f` sends into `B` obstructs pushing all of `X` into `B`. This is
the relative notion of the dimension theory of compact spaces, with `B` the boundary sphere of a
closed ball or the equator of a sphere; it is not the condition that `f` is not null-homotopic.

The two notions agree for the value `0` of maps `f : X → E` into a real normed space. The value
`0` is unstable exactly when, for every `r > 0`, the map `f` can be changed on `{‖f‖ < r}` so that
it no longer vanishes (`ContinuousMap.not_isStableValue_zero_iff`). Hence `0` is a stable value of
`f` exactly when the radial truncation of `f` to some closed ball about `0` is essential relative
to the boundary sphere (`ContinuousMap.isStableValue_zero_iff_exists_isEssentialRel`). No
hypothesis on the space `X` or on the dimension of `E` is needed.

## Main definitions

* `ContinuousMap.IsStableValue f y`: `y` is a value of every continuous map uniformly close
  to `f`.
* `ContinuousMap.IsEssentialRel f B`: no continuous map with values in `B` agrees with `f` on
  `f⁻¹(B)`.

## Main results

* `ContinuousMap.isStableValue_iff_mem_interior` and
  `ContinuousMap.forall_not_isStableValue_iff_dense`: for compact `X`, stability in terms of the
  uniform topology on `C(X, Y)`.
* `ContinuousLinearEquiv.comp_isStableValue_iff`: continuous linear equivalences preserve and
  reflect stable values.
* `Homeomorph.comp_right_isStableValue_iff` and `Homeomorph.comp_right_isEssentialRel_iff`:
  precomposition with a homeomorphism preserves and reflects stable values and essential maps.
* `Homeomorph.comp_isEssentialRel_iff`: a homeomorphism `e` of the target carries maps essential
  relative to `e ⁻¹' B` to maps essential relative to `B`.
* `ContinuousMap.not_isStableValue_zero_iff`: the characterization of unstable zeros by
  modification near the zero set.
* `ContinuousMap.isEssentialRel_sphere_iff_forall_exists_eq_zero` and
  `ContinuousMap.isEssentialRel_sphere_iff_forall_ball_subset_range`: a map `f` into a closed ball
  is essential relative to the boundary sphere exactly when every map agreeing with `f` over the
  sphere has a zero, equivalently covers the open ball.
* `ContinuousMap.isStableValue_zero_iff_exists_isEssentialRel`: stable zeros and essential maps
  into balls.

## References

* L. N. Vaserstein, *Stable rank of rings and dimensionality of topological spaces*, Funct. Anal.
  Appl. 5 (1971), 102–110, §2 (stable and unstable values, and maps essential relative to the
  equator).
* R. Engelking, *Dimension Theory*, North-Holland, 1978, Problems 1.9.A and 3.2.E (essential maps
  into balls).
-/

public section

open Metric Set TauCeti

namespace ContinuousMap

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-! ### Stable values -/

section StableValue

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The point `y` is a **stable value** of the continuous map `f : X → Y` if for some `ε > 0` every
continuous map within `ε` of `f` at every point takes the value `y`. -/
def IsStableValue (f : C(X, Y)) (y : Y) : Prop :=
  ∃ ε > 0, ∀ g : C(X, Y), (∀ x, dist (g x) (f x) < ε) → ∃ x, g x = y

theorem isStableValue_iff {f : C(X, Y)} {y : Y} :
    f.IsStableValue y ↔ ∃ ε > 0, ∀ g : C(X, Y), (∀ x, dist (g x) (f x) < ε) → ∃ x, g x = y :=
  Iff.rfl

/-- A stable value is a value. -/
theorem IsStableValue.exists_eq {f : C(X, Y)} {y : Y} (h : f.IsStableValue y) : ∃ x, f x = y := by
  obtain ⟨ε, hε, h⟩ := h
  exact h f fun x ↦ by simpa using hε

/-- On a compact space, `y` is a stable value of `f` exactly when `f` is an interior point of the
set of maps taking the value `y`, for the uniform topology. -/
theorem isStableValue_iff_mem_interior [CompactSpace X] {f : C(X, Y)} {y : Y} :
    f.IsStableValue y ↔ f ∈ interior {g : C(X, Y) | ∃ x, g x = y} := by
  simp_rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, isStableValue_iff, subset_def]
  refine exists_congr fun ε ↦ and_congr_right fun hε ↦ forall_congr' fun g ↦ ?_
  rw [mem_ball, dist_lt_iff hε, mem_ofPred_eq]

/-- On a compact space, no continuous map has `y` as a stable value exactly when the maps missing
`y` are dense for the uniform topology. -/
theorem forall_not_isStableValue_iff_dense [CompactSpace X] {y : Y} :
    (∀ f : C(X, Y), ¬ f.IsStableValue y) ↔ Dense {g : C(X, Y) | ∀ x, g x ≠ y} := by
  have : {g : C(X, Y) | ∀ x, g x ≠ y} = {g : C(X, Y) | ∃ x, g x = y}ᶜ := by ext; simp
  simp_rw [this, ← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem,
    isStableValue_iff_mem_interior]

/-- Discarding coordinates keeps stable values: if `y` is a stable value of `f : X → ∏ i, Z i`, then
`y ∘ e` is a stable value of `x ↦ f x ∘ e` for every injective reindexing `e`. -/
theorem IsStableValue.comp_injective {ι κ Z : Type*} [Fintype ι] [Fintype κ] [PseudoMetricSpace Z]
    {f : C(X, ι → Z)} {y : ι → Z} (h : f.IsStableValue y) {e : κ → ι} (he : e.Injective) :
    (⟨fun x ↦ f x ∘ e, by fun_prop⟩ : C(X, κ → Z)).IsStableValue (y ∘ e) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  -- Overwrite the coordinates of `f` in the range of `e` by those of `g`.
  have hext (x : X) (k : κ) : Function.extend e (g x) (f x) (e k) = g x k := he.extend_apply ..
  obtain ⟨x, hx⟩ := h ⟨fun x ↦ Function.extend e (g x) (f x), continuous_pi fun i ↦ by
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      simp_rw [hext]
      fun_prop
    · simp_rw [Function.extend_apply' _ _ _ hi]
      fun_prop⟩ fun x ↦ (dist_pi_lt_iff hε).2 fun i ↦ by
    by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      simpa [hext] using (dist_pi_lt_iff hε).1 (hg x) k
    · simpa [Function.extend_apply' _ _ _ hi] using hε
  exact ⟨x, funext fun k ↦ by simpa [hext] using congrFun hx (e k)⟩

/-- Stable values are carried along a homeomorphism whose inverse is uniformly continuous. -/
theorem IsStableValue.homeomorph_comp {Z : Type*} [PseudoMetricSpace Z] {f : C(X, Y)} {y : Y}
    (h : f.IsStableValue y) (e : Y ≃ₜ Z) (he : UniformContinuous e.symm) :
    (e.toContinuousMap.comp f).IsStableValue (e y) := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.1 he ε hε
  refine ⟨δ, hδ, fun g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := h (e.symm.toContinuousMap.comp g) fun x ↦ by simpa using he (hg x)
  exact ⟨x, e.symm_apply_eq.1 hx⟩

/-- A continuous linear equivalence preserves and reflects stable values. In particular, equivalent
norms on a vector space define the same stable values. -/
theorem _root_.ContinuousLinearEquiv.comp_isStableValue_iff {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] [SeminormedAddCommGroup F] [Module R F]
    (e : E ≃L[R] F) {f : C(X, E)} {y : E} :
    (e.toHomeomorph.toContinuousMap.comp f).IsStableValue (e y) ↔ f.IsStableValue y := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.homeomorph_comp e.toHomeomorph e.symm.toContinuousLinearMap.uniformContinuous⟩
  convert h.homeomorph_comp e.symm.toHomeomorph e.toContinuousLinearMap.uniformContinuous
  · ext x
    simp
  · simp

/-- If `y` is a stable value of `f ∘ p`, then it is a stable value of `f`. -/
theorem IsStableValue.of_comp {f : C(X, Y)} {p : C(X', X)} {y : Y}
    (h : (f.comp p).IsStableValue y) : f.IsStableValue y := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := h (g.comp p) fun x ↦ hg (p x)
  exact ⟨p x, hx⟩

/-- Precomposition with a homeomorphism preserves and reflects stable values. -/
@[simp]
theorem _root_.Homeomorph.comp_right_isStableValue_iff (e : X' ≃ₜ X) {f : C(X, Y)} {y : Y} :
    (f.comp e.toContinuousMap).IsStableValue y ↔ f.IsStableValue y := by
  refine ⟨IsStableValue.of_comp, fun h ↦ IsStableValue.of_comp (p := e.symm.toContinuousMap) ?_⟩
  simpa [comp_assoc] using h

end StableValue

/-! ### Maps essential relative to a subset -/

section Essential

variable {Y : Type*} [TopologicalSpace Y]

/-- The continuous map `f : X → Y` is **essential relative to** `B ⊆ Y` if no continuous map
`X → Y` with values in `B` agrees with `f` on `f⁻¹(B)`. -/
def IsEssentialRel (f : C(X, Y)) (B : Set Y) : Prop :=
  ¬ ∃ g : C(X, Y), (∀ x, g x ∈ B) ∧ ∀ x, f x ∈ B → g x = f x

theorem isEssentialRel_iff {f : C(X, Y)} {B : Set Y} :
    f.IsEssentialRel B ↔ ¬ ∃ g : C(X, Y), (∀ x, g x ∈ B) ∧ ∀ x, f x ∈ B → g x = f x :=
  Iff.rfl

theorem not_isEssentialRel_iff {f : C(X, Y)} {B : Set Y} :
    ¬ f.IsEssentialRel B ↔ ∃ g : C(X, Y), (∀ x, g x ∈ B) ∧ ∀ x, f x ∈ B → g x = f x :=
  not_not

/-- A map essential relative to `B` does not send all of `X` into `B`. -/
theorem IsEssentialRel.exists_notMem {f : C(X, Y)} {B : Set Y} (h : f.IsEssentialRel B) :
    ∃ x, f x ∉ B := by
  by_contra! hf
  exact h ⟨f, hf, fun _ _ ↦ rfl⟩

/-- Relative to the empty set, a map is essential exactly when its source is nonempty. -/
@[simp]
theorem isEssentialRel_empty_iff {f : C(X, Y)} : f.IsEssentialRel ∅ ↔ Nonempty X := by
  refine ⟨fun h ↦ h.exists_notMem.nonempty, fun ⟨x⟩ ⟨_, hg, _⟩ ↦ hg x⟩

/-- If `f ∘ p` is essential relative to `B`, then so is `f`. -/
theorem IsEssentialRel.of_comp {f : C(X, Y)} {p : C(X', X)} {B : Set Y}
    (h : (f.comp p).IsEssentialRel B) : f.IsEssentialRel B :=
  fun ⟨g, hg, hgf⟩ ↦ h ⟨g.comp p, fun x ↦ hg (p x), fun x ↦ hgf (p x)⟩

/-- Precomposition with a homeomorphism preserves and reflects essential maps. -/
@[simp]
theorem _root_.Homeomorph.comp_right_isEssentialRel_iff (e : X' ≃ₜ X) {f : C(X, Y)} {B : Set Y} :
    (f.comp e.toContinuousMap).IsEssentialRel B ↔ f.IsEssentialRel B := by
  refine ⟨IsEssentialRel.of_comp, fun h ↦ IsEssentialRel.of_comp (p := e.symm.toContinuousMap) ?_⟩
  simpa [comp_assoc] using h

/-- For a homeomorphism `e` of the target, `e ∘ f` is essential relative to `B` exactly when `f` is
essential relative to `e⁻¹(B)`. -/
theorem _root_.Homeomorph.comp_isEssentialRel_iff {Z : Type*} [TopologicalSpace Z] (e : Y ≃ₜ Z)
    {f : C(X, Y)} {B : Set Z} :
    (e.toContinuousMap.comp f).IsEssentialRel B ↔ f.IsEssentialRel (e ⁻¹' B) := by
  rw [← not_iff_not, not_isEssentialRel_iff, not_isEssentialRel_iff]
  constructor
  · rintro ⟨g, hg, hgf⟩
    exact ⟨e.symm.toContinuousMap.comp g, by simpa using hg,
      fun x hx ↦ e.symm_apply_eq.2 (hgf x hx)⟩
  · rintro ⟨g, hg, hgf⟩
    exact ⟨e.toContinuousMap.comp g, hg, fun x hx ↦ congrArg e (hgf x hx)⟩

end Essential

/-! ### Stable zeros and essential maps into balls -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unstable zeros.** The value `0` of a continuous map `f` into a real normed space is not stable
exactly when, for every `r > 0`, some continuous map without zeros agrees with `f` wherever
`r ≤ ‖f‖`. -/
theorem not_isStableValue_zero_iff {f : C(X, E)} :
    ¬ f.IsStableValue 0 ↔
      ∀ r > 0, ∃ h : C(X, E), (∀ x, h x ≠ 0) ∧ ∀ x, r ≤ ‖f x‖ → h x = f x := by
  simp only [isStableValue_iff, not_exists, not_and, not_forall]
  refine ⟨fun hf r hr ↦ ?_, fun hf ε hε ↦ ?_⟩
  · -- Interpolate between `f`, used where `r ≤ ‖f‖`, and a map `g` without zeros within `r / 2`
    -- of `f`, used where `‖f‖ ≤ r / 2`.
    obtain ⟨g, hg, hg0⟩ := hf (r / 2) (half_pos hr)
    refine ⟨⟨fun x ↦ f x + max 0 (min 1 (2 - 2 * ‖f x‖ / r)) • (g x - f x), by fun_prop⟩,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases le_or_gt ‖f x‖ (r / 2) with hfx | hfx
      · have h1 : 1 ≤ 2 - 2 * ‖f x‖ / r := by
          have : 2 * ‖f x‖ / r ≤ 1 := (div_le_one hr).2 (by linarith)
          linarith
        rw [coe_mk, min_eq_left h1, max_eq_right zero_le_one, one_smul, add_sub_cancel] at hx
        exact hg0 x hx
      · -- The correction term is smaller than `r / 2 < ‖f x‖`.
        have hc : ‖max 0 (min 1 (2 - 2 * ‖f x‖ / r)) • (g x - f x)‖ ≤ ‖g x - f x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (min_le_left _ _))
        have hgx := hg x
        rw [dist_eq_norm] at hgx
        have := eq_neg_of_add_eq_zero_left hx
        rw [this, norm_neg] at hfx
        linarith
    · have h0 : 2 - 2 * ‖f x‖ / r ≤ 0 := by
        have : 2 ≤ 2 * ‖f x‖ / r := (le_div_iff₀ hr).2 (by linarith)
        linarith
      simp [max_eq_left ((min_le_right 1 _).trans h0)]
  · -- Truncate a modification `h` for `r = ε / 3` at the radius `max ‖f‖ r`.
    have hr : 0 < ε / 3 := by positivity
    obtain ⟨h, h0, hh⟩ := hf (ε / 3) hr
    have hm (x : X) : 0 < max ‖f x‖ (ε / 3) := lt_max_of_lt_right hr
    refine ⟨⟨fun x ↦ radialRetraction (max ‖f x‖ (ε / 3)) (h x),
      Continuous.radialRetraction (by fun_prop) (fun x ↦ Or.inr (hm x).le) h.continuous⟩,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [coe_mk]
      rcases le_or_gt (ε / 3) ‖f x‖ with hx | hx
      · rw [hh x hx, radialRetraction_of_norm_le (le_max_left _ _), dist_self]
        exact hε
      · have := norm_radialRetraction (hm x).le (h x)
        rw [max_eq_right hx.le] at this ⊢
        rw [dist_eq_norm]
        linarith [norm_sub_le (radialRetraction (ε / 3) (h x)) (f x), min_le_right ‖h x‖ (ε / 3)]
    · rw [coe_mk, ← ne_eq, ← norm_pos_iff, norm_radialRetraction (hm x).le]
      exact lt_min (norm_pos_iff.2 (h0 x)) (hm x)

section Ball

variable {r : ℝ} {f : C(X, closedBall (0 : E) r)}

/-- A continuous map `f` into the closed ball of radius `r > 0` is essential relative to the
boundary sphere exactly when every continuous map into the ambient space that agrees with `f`
over the sphere has a zero. -/
theorem isEssentialRel_sphere_iff_forall_exists_eq_zero (hr : 0 < r) :
    f.IsEssentialRel ((↑) ⁻¹' sphere (0 : E) r) ↔
      ∀ h : C(X, E), (∀ x, ‖(f x : E)‖ = r → h x = f x) → ∃ x, h x = 0 := by
  rw [← not_iff_not, not_isEssentialRel_iff]
  push Not
  simp only [mem_preimage, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨g, hg, hgf⟩
    refine ⟨⟨fun x ↦ (g x : E), by fun_prop⟩, fun x hx ↦ by simp [hgf x hx], fun x hx ↦ hr.ne ?_⟩
    rw [coe_mk] at hx
    rw [← hg x, hx, norm_zero]
  · -- Normalize a map without zeros onto the sphere of radius `r`.
    rintro ⟨h, hhf, h0⟩
    have hn (x : X) : ‖r • (normalizeToSphere h h.continuous h0 x : E)‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    refine ⟨⟨fun x ↦ ⟨r • (normalizeToSphere h h.continuous h0 x : E),
      mem_closedBall_zero_iff.2 (hn x).le⟩, by fun_prop⟩, hn, fun x hx ↦ Subtype.ext ?_⟩
    simp [hhf x hx, NormedSpace.normalize, hx, smul_smul, hr.ne']

/-- A continuous map `f` into the closed ball of radius `r > 0` is essential relative to the
boundary sphere exactly when every continuous map into the ball that agrees with `f` over the
sphere covers the open ball. -/
theorem isEssentialRel_sphere_iff_forall_ball_subset_range (hr : 0 < r) :
    f.IsEssentialRel ((↑) ⁻¹' sphere (0 : E) r) ↔
      ∀ g : C(X, closedBall (0 : E) r), (∀ x, ‖(f x : E)‖ = r → g x = f x) →
        ball 0 r ⊆ range fun x ↦ (g x : E) := by
  rw [isEssentialRel_sphere_iff_forall_exists_eq_zero hr]
  constructor
  · -- The map `y ↦ y - ((r - ‖y‖) / (r - ‖p‖)) • p` is the identity on the sphere, and its only
    -- zero in the closed ball is `p`.
    intro hf g hg p hp
    rw [mem_ball_zero_iff] at hp
    have hp' : 0 < r - ‖p‖ := sub_pos.2 hp
    obtain ⟨x, hx⟩ := hf ⟨fun x ↦ (g x : E) - ((r - ‖(g x : E)‖) / (r - ‖p‖)) • p, by fun_prop⟩
      fun x hx ↦ by simp [hg x hx, hx]
    set c := (r - ‖(g x : E)‖) / (r - ‖p‖) with hc
    have hgx : (g x : E) = c • p := sub_eq_zero.1 hx
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.2 (mem_closedBall_zero_iff.1 (g x).property)) hp'.le
    have hc1 : c = 1 := by
      have h1 : c * (r - ‖p‖) = r - c * ‖p‖ := by
        rw [hc, div_mul_cancel₀ _ hp'.ne', ← hc, hgx, norm_smul, Real.norm_of_nonneg hc0]
      exact mul_right_cancel₀ hr.ne' (by linarith)
    exact ⟨x, by simpa [hc1] using hgx⟩
  · -- Truncate to the ball: the truncation has the same zeros.
    intro hf h hh
    obtain ⟨x, hx⟩ := hf ⟨fun x ↦ radialRetractionToClosedBall hr.le (h x),
      (continuous_radialRetractionToClosedBall hr.le).comp h.continuous⟩
      (fun x hx ↦ by simp [hh x hx, radialRetractionToClosedBall_of_norm_le hr.le hx.le])
      (mem_ball_self hr)
    refine ⟨x, norm_eq_zero.1 ?_⟩
    have h0 := norm_radialRetractionToClosedBall hr.le (h x)
    simp only [coe_mk] at hx
    rw [hx, norm_zero] at h0
    exact (min_eq_iff.1 h0.symm).elim And.left fun h ↦ absurd h.1 hr.ne'

end Ball

/-- **Stable zeros and essential maps.** The value `0` of a continuous map `f` into a real normed
space is stable exactly when the radial truncation of `f` to some closed ball about `0` is essential
relative to the boundary sphere. -/
theorem isStableValue_zero_iff_exists_isEssentialRel {f : C(X, E)} :
    f.IsStableValue 0 ↔ ∃ (r : ℝ) (hr : 0 < r),
      ((⟨radialRetractionToClosedBall hr.le, continuous_radialRetractionToClosedBall hr.le⟩ :
        C(E, closedBall (0 : E) r)).comp f).IsEssentialRel ((↑) ⁻¹' sphere (0 : E) r) := by
  rw [← not_iff_not, not_isStableValue_zero_iff, not_exists]
  simp only [not_exists]
  refine forall₂_congr fun r hr ↦ ?_
  rw [isEssentialRel_sphere_iff_forall_exists_eq_zero hr]
  push Not
  -- The truncation has norm `r` exactly where `r ≤ ‖f‖`, and there it is `(r / ‖f‖) • f`.
  simp only [comp_apply, coe_mk, coe_radialRetractionToClosedBall, norm_radialRetraction hr.le,
    min_eq_right_iff]
  constructor
  · rintro ⟨h, h0, hhf⟩
    have hm (x : X) : 0 < max ‖f x‖ r := lt_max_of_lt_right hr
    refine ⟨⟨fun x ↦ (r / max ‖f x‖ r) • h x, by fun_prop (disch := exact fun x ↦ (hm x).ne')⟩,
      fun x hx ↦ ?_, fun x ↦ smul_ne_zero (div_pos hr (hm x)).ne' (h0 x)⟩
    rw [coe_mk, hhf x hx, max_eq_left hx, radialRetraction_of_le_norm hx]
  · rintro ⟨h, hhf, h0⟩
    refine ⟨⟨fun x ↦ (max ‖f x‖ r / r) • h x, by fun_prop⟩,
      fun x ↦ smul_ne_zero (div_pos (lt_max_of_lt_right hr) hr).ne' (h0 x), fun x hx ↦ ?_⟩
    rw [coe_mk, hhf x hx, div_eq_inv_mul, mul_smul, max_norm_smul_radialRetraction, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]

end ContinuousMap

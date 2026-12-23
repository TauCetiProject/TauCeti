/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Topology.MetricSpace.Hyperbolic.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Slim triangles and Gromov hyperbolicity

A geodesic triangle is `δ`-slim if each of its sides lies in the closed `δ`-neighbourhood of the
union of the other two. A space is Rips `δ`-hyperbolic if all of its geodesic triangles are
`δ`-slim. For geodesic spaces and `0 ≤ δ` this is equivalent to Gromov's inequality, up to a factor
`3` in the constant in each direction.

Both directions compare the Gromov product `(x | y)_p` with the distance from `p` to a geodesic
segment `[x, y]`. In every space `(x | y)_p ≤ d(p, [x, y])`. If the space is `δ`-hyperbolic, or if
it is geodesic, `0 ≤ δ` and the triangle `p, x, y` is `δ`-slim, then some point of `[x, y]` is at
distance at most `(x | y)_p + 2δ` from `p`. In each case the point is found by the intermediate
value theorem along `[x, y]`.

## Main definitions

* `Metric.IsRipsHyperbolicWith X δ`: all geodesic triangles of `X` are `δ`-slim.

## Main results

* `TauCeti.IsGeodesicSegment.gromovProduct_le_dist`: `(x | y)_p ≤ d(p, z)` for `z` on a geodesic
  segment from `x` to `y`.
* `Metric.IsHyperbolicWith.isRipsHyperbolicWith_three_mul`: a `δ`-hyperbolic space is Rips
  `3δ`-hyperbolic. The space need not be geodesic.
* `Metric.IsRipsHyperbolicWith.isHyperbolicWith_three_mul`: a geodesic space that is Rips
  `δ`-hyperbolic, with `0 ≤ δ`, is `3δ`-hyperbolic.
* `Metric.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith`: a geodesic space is Gromov
  hyperbolic if and only if it is Rips `δ`-hyperbolic for some `δ`.

## Implementation notes

Lemma 11.28 of Drutu and Kapovich states that `δ`-hyperbolic spaces are Rips `2δ`-hyperbolic, but
the first part of its proof treats only one of the two cases of Gromov's inequality. The
argument here covers both cases and gives `3δ`.

For `δ < 0` the closed `δ`-neighbourhood `Metric.cthickening δ s` is the closure of `s`, so
a one-point space is Rips `δ`-hyperbolic for every real `δ`. This is why `0 ≤ δ` is assumed in
`Metric.IsRipsHyperbolicWith.isHyperbolicWith_three_mul`.

## References

* C. Drutu and M. Kapovich, *Geometric Group Theory*, Definitions 11.1 and 11.2, Lemmas
  11.22, 11.27 and 11.28, and Corollary 11.29.
-/

public section

namespace Metric

open Set TauCeti

variable {X : Type*} [PseudoMetricSpace X] {δ δ' : ℝ} {γ γ₁ γ₂ γ₃ : ℝ → X} {x y z : X}

/-! ### Gromov products and geodesic segments -/

/-- The Gromov product `(x | y)_p` is at most the distance from `p` to any point of a geodesic
segment from `x` to `y`. -/
theorem _root_.TauCeti.IsGeodesicSegment.gromovProduct_le_dist (hγ : IsGeodesicSegment γ x y)
    (p : X) (hz : z ∈ γ '' Icc 0 1) : gromovProduct p x y ≤ dist p z := by
  obtain ⟨t, ht, rfl⟩ := hz
  have h₀ : gromovProduct (γ t) x y = 0 :=
    gromovProduct_eq_zero_iff.2 (by
      rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
      ring)
  simpa only [h₀, add_zero] using gromovProduct_le_dist_add_gromovProduct p (γ t) x y

/-- In a `δ`-hyperbolic space, every geodesic segment from `x` to `y` contains a point at distance
at most `(x | y)_p + 2δ` from `p`. -/
theorem IsHyperbolicWith.exists_mem_image_dist_le (h : IsHyperbolicWith X δ)
    (hγ : IsGeodesicSegment γ x y) (p : X) :
    ∃ m ∈ γ '' Icc 0 1, dist p m ≤ gromovProduct p x y + 2 * δ := by
  -- At the point `m` where `(x | m)_p = (m | y)_p`, Gromov's inequality bounds both products.
  obtain ⟨t, ht, heq⟩ := isPreconnected_Icc.intermediate_value₂ (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)
    (continuousOn_const.gromovProduct continuousOn_const hγ.continuousOn)
    (continuousOn_const.gromovProduct hγ.continuousOn continuousOn_const)
    (show gromovProduct p x (γ 1) ≤ gromovProduct p (γ 1) y by
      rw [hγ.target, gromovProduct_self]
      exact gromovProduct_le_dist_right p x y)
    (show gromovProduct p (γ 0) y ≤ gromovProduct p x (γ 0) by
      rw [hγ.source, gromovProduct_self]
      exact gromovProduct_le_dist_left p x y)
  refine ⟨γ t, mem_image_of_mem γ ht, ?_⟩
  have h₁ := h.min_gromovProduct_sub_le x (γ t) y p
  rw [heq, min_self] at h₁
  have h₂ := hγ.dist_source_apply ht
  have h₃ := hγ.dist_apply_target ht
  simp only [gromovProduct_eq] at h₁ heq ⊢
  linarith

/-! ### Slim triangles -/

/-- A pseudometric space is *Rips `δ`-hyperbolic* if every geodesic triangle in it is `δ`-slim:
each side lies in the closed `δ`-neighbourhood of the union of the other two. The condition is
stated for the first side of a triangle whose sides run from `x` to `y`, from `y` to `z` and from
`z` to `x`; it covers the other sides by rotating the triangle, and other orientations of the
sides by `Metric.IsRipsHyperbolicWith.image_subset_cthickening`. -/
def IsRipsHyperbolicWith (X : Type*) [PseudoMetricSpace X] (δ : ℝ) : Prop :=
  ∀ ⦃x y z : X⦄ ⦃γ₁ γ₂ γ₃ : ℝ → X⦄, IsGeodesicSegment γ₁ x y → IsGeodesicSegment γ₂ y z →
    IsGeodesicSegment γ₃ z x →
      γ₁ '' Icc 0 1 ⊆ cthickening δ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1)

/-- The defining condition of a Rips `δ`-hyperbolic space. -/
theorem isRipsHyperbolicWith_iff : IsRipsHyperbolicWith X δ ↔
    ∀ ⦃x y z : X⦄ ⦃γ₁ γ₂ γ₃ : ℝ → X⦄, IsGeodesicSegment γ₁ x y → IsGeodesicSegment γ₂ y z →
      IsGeodesicSegment γ₃ z x →
        γ₁ '' Icc 0 1 ⊆ cthickening δ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1) := by
  rw [IsRipsHyperbolicWith]

/-- In a Rips `δ`-hyperbolic space, each side of a geodesic triangle lies in the closed
`δ`-neighbourhood of the union of the other two, whichever way these two are parametrised. -/
theorem IsRipsHyperbolicWith.image_subset_cthickening (h : IsRipsHyperbolicWith X δ)
    (h₁ : IsGeodesicSegment γ₁ x y) (h₂ : IsGeodesicSegment γ₂ y z ∨ IsGeodesicSegment γ₂ z y)
    (h₃ : IsGeodesicSegment γ₃ z x ∨ IsGeodesicSegment γ₃ x z) :
    γ₁ '' Icc 0 1 ⊆ cthickening δ (γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1) := by
  have himage (γ : ℝ → X) : (fun t ↦ γ (1 - t)) '' Icc 0 1 = γ '' Icc 0 1 := by
    rw [← image_image γ, image_const_sub_Icc, sub_self, sub_zero]
  rw [isRipsHyperbolicWith_iff] at h
  rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃
  · exact h h₁ h₂ h₃
  · simpa only [himage] using h h₁ h₂ h₃.reverse
  · simpa only [himage] using h h₁ h₂.reverse h₃
  · simpa only [himage] using h h₁ h₂.reverse h₃.reverse

/-- Rips hyperbolicity with constant `δ` implies Rips hyperbolicity with every larger constant. -/
theorem IsRipsHyperbolicWith.mono (h : IsRipsHyperbolicWith X δ) (hδ : δ ≤ δ') :
    IsRipsHyperbolicWith X δ' :=
  isRipsHyperbolicWith_iff.2 fun _ _ _ _ _ _ h₁ h₂ h₃ ↦
    (isRipsHyperbolicWith_iff.1 h h₁ h₂ h₃).trans (cthickening_mono hδ _)

/-- For `0 ≤ δ`, each point of a side of a geodesic triangle in a Rips `δ`-hyperbolic space is at
distance at most `δ` from some point of one of the other two sides. -/
theorem IsRipsHyperbolicWith.exists_dist_le (h : IsRipsHyperbolicWith X δ) (hδ : 0 ≤ δ)
    (h₁ : IsGeodesicSegment γ₁ x y) (h₂ : IsGeodesicSegment γ₂ y z ∨ IsGeodesicSegment γ₂ z y)
    (h₃ : IsGeodesicSegment γ₃ z x ∨ IsGeodesicSegment γ₃ x z) {q : X}
    (hq : q ∈ γ₁ '' Icc 0 1) :
    ∃ m ∈ γ₂ '' Icc 0 1 ∪ γ₃ '' Icc 0 1, dist q m ≤ δ := by
  have hc₂ : ContinuousOn γ₂ (Icc 0 1) := h₂.elim (·.continuousOn) (·.continuousOn)
  have hc₃ : ContinuousOn γ₃ (Icc 0 1) := h₃.elim (·.continuousOn) (·.continuousOn)
  have := h.image_subset_cthickening h₁ h₂ h₃ hq
  rw [((isCompact_Icc.image_of_continuousOn hc₂).union
    (isCompact_Icc.image_of_continuousOn hc₃)).cthickening_eq_biUnion_closedBall hδ] at this
  simpa only [mem_iUnion, mem_closedBall, exists_prop] using this

/-- In a geodesic Rips `δ`-hyperbolic space with `0 ≤ δ`, every geodesic segment from `x` to `y`
contains a point at distance at most `(x | y)_p + 2δ` from `p`. -/
theorem IsRipsHyperbolicWith.exists_mem_image_dist_le [IsGeodesicSpace X]
    (h : IsRipsHyperbolicWith X δ) (hδ : 0 ≤ δ) (hγ : IsGeodesicSegment γ x y) (p : X) :
    ∃ m ∈ γ '' Icc 0 1, dist p m ≤ gromovProduct p x y + 2 * δ := by
  -- At the point `m` where `(x | p)_m = (y | p)_m`, slimness bounds both products by `δ`.
  obtain ⟨t, ht, heq⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
    (hγ.continuousOn.gromovProduct continuousOn_const continuousOn_const)
    (hγ.continuousOn.gromovProduct continuousOn_const continuousOn_const)
    (show gromovProduct (γ 0) x p ≤ gromovProduct (γ 0) y p by
      rw [hγ.source, gromovProduct_self_left]
      exact gromovProduct_nonneg x y p)
    (show gromovProduct (γ 1) y p ≤ gromovProduct (γ 1) x p by
      rw [hγ.target, gromovProduct_self_left]
      exact gromovProduct_nonneg y x p)
  refine ⟨γ t, mem_image_of_mem γ ht, ?_⟩
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment y p
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x p
  have hle : gromovProduct (γ t) x p ≤ δ := by
    obtain ⟨q, hq | hq, hqδ⟩ :=
      h.exists_dist_le hδ hγ (.inl hσ) (.inr hτ) (mem_image_of_mem γ ht)
    · exact heq.trans_le ((hσ.gromovProduct_le_dist _ hq).trans hqδ)
    · exact (hτ.gromovProduct_le_dist _ hq).trans hqδ
  have hle' := heq ▸ hle
  have h₂ := hγ.dist_source_apply ht
  have h₃ := hγ.dist_apply_target ht
  simp only [gromovProduct_eq, dist_comm (γ t) x, dist_comm (γ t) p, dist_comm x p,
    dist_comm y p] at hle hle' ⊢
  linarith

/-! ### Comparison of the two notions -/

/-- **Gromov's inequality gives slim triangles.** In a `δ`-hyperbolic space, every geodesic
triangle is `3δ`-slim. -/
theorem IsHyperbolicWith.isRipsHyperbolicWith_three_mul (h : IsHyperbolicWith X δ) :
    IsRipsHyperbolicWith X (3 * δ) := by
  rw [isRipsHyperbolicWith_iff]
  rintro x y z γ₁ γ₂ γ₃ h₁ h₂ h₃ q hq
  -- Since `(x | y)_q = 0`, one of `(x | z)_q` and `(z | y)_q` is at most `δ`.
  have h₀ : gromovProduct q x y ≤ 0 := by simpa using h₁.gromovProduct_le_dist q hq
  have hmin := h.min_gromovProduct_sub_le x z y q
  rcases min_le_iff.1 (show min _ _ ≤ δ by linarith) with hle | hle
  · obtain ⟨m, hm, hqm⟩ := h.exists_mem_image_dist_le h₃ q
    rw [gromovProduct_comm] at hqm
    exact mem_cthickening_of_dist_le q m _ _ (.inr hm) (by linarith)
  · obtain ⟨m, hm, hqm⟩ := h.exists_mem_image_dist_le h₂ q
    rw [gromovProduct_comm] at hqm
    exact mem_cthickening_of_dist_le q m _ _ (.inl hm) (by linarith)

/-- **Slim triangles give Gromov's inequality.** A geodesic space whose geodesic triangles are
`δ`-slim, with `0 ≤ δ`, is `3δ`-hyperbolic. -/
theorem IsRipsHyperbolicWith.isHyperbolicWith_three_mul [IsGeodesicSpace X]
    (h : IsRipsHyperbolicWith X δ) (hδ : 0 ≤ δ) : IsHyperbolicWith X (3 * δ) := by
  rw [isHyperbolicWith_iff]
  intro x y z p
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x z
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment y z
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  -- A point `m` of `[x, z]` near `p` is within `δ` of a point `q` of `[y, z]` or of `[x, y]`.
  obtain ⟨m, hm, hpm⟩ := h.exists_mem_image_dist_le hδ h₁ p
  obtain ⟨q, hq, hmq⟩ := h.exists_dist_le hδ h₁ (.inr h₂) (.inr h₃) hm
  have hpq := dist_triangle p m q
  rcases hq with hq | hq
  · have := h₂.gromovProduct_le_dist p hq
    linarith [min_le_right (gromovProduct p x y) (gromovProduct p y z)]
  · have := h₃.gromovProduct_le_dist p hq
    linarith [min_le_left (gromovProduct p x y) (gromovProduct p y z)]

/-- A geodesic space is Gromov hyperbolic if and only if, for some `δ`, all of its geodesic
triangles are `δ`-slim. -/
theorem isGromovHyperbolic_iff_exists_isRipsHyperbolicWith [IsGeodesicSpace X] :
    IsGromovHyperbolic X ↔ ∃ δ : ℝ, IsRipsHyperbolicWith X δ := by
  rw [isGromovHyperbolic_iff]
  refine ⟨fun ⟨δ, h⟩ ↦ ⟨3 * δ, h.isRipsHyperbolicWith_three_mul⟩, fun ⟨δ, h⟩ ↦ ?_⟩
  exact ⟨_, (h.mono (le_max_left δ 0)).isHyperbolicWith_three_mul (le_max_right δ 0)⟩

/-! ### Examples -/

/-- Geodesic triangles of the real line are `0`-slim. -/
theorem isRipsHyperbolicWith_real : IsRipsHyperbolicWith ℝ 0 := by
  simpa only [mul_zero] using isHyperbolicWith_real.isRipsHyperbolicWith_three_mul

/-- A one-point space is Rips `δ`-hyperbolic for every real `δ`, also for `δ < 0`, although by
`Metric.IsHyperbolicWith.nonneg` it is `δ`-hyperbolic only for `0 ≤ δ`. -/
theorem isRipsHyperbolicWith_of_subsingleton [Subsingleton X] (δ : ℝ) :
    IsRipsHyperbolicWith X δ := by
  rw [isRipsHyperbolicWith_iff]
  intro x y z γ₁ γ₂ γ₃ _ _ _ q _
  exact self_subset_cthickening _ (.inl ⟨0, left_mem_Icc.2 zero_le_one, Subsingleton.elim _ _⟩)

end Metric

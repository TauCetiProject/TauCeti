/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.Instances.NNReal
public import TauCeti.Topology.MetricSpace.Busemann.Basic
public import TauCeti.Topology.MetricSpace.Length.GeodesicallyConvex
public import TauCeti.Topology.MetricSpace.Length.Ray
public import Mathlib.Analysis.Convex.Function
import TauCeti.Topology.MetricSpace.Length.CompactLimit
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Busemann exhaustion and intersections of ray sublevels

The supremum of zero and the Busemann functions of all rays from a base point is
nonnegative and 1-Lipschitz. At nonnegative levels its sublevels are intersections
of the ray sublevels. With the positive sign along the ray, each ray sublevel is
the complement of an open horoball.

Convexity of the defining Busemann functions along minimizing segments makes the
exhaustion convex along those segments. In a proper geodesic space this gives
compact, geodesically convex sublevels. In a geodesic space the depth in a level is
concave along segments where the ray functions are convex. The depth formula
identifies the inner parallel sets used in bounded-distance arguments for
noncompact ancient solutions.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1, Eq. (C).
* E. Mäder-Baumdicker and J. Seidel, *The Injectivity Radius of Souls of Alexandrov Spaces*,
  Lemma 3.13, https://arxiv.org/abs/2310.03369
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Filter Set Metric
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A based minimizing ray is still isometric when parametrized by the real half-line. -/
theorem isometry_basedRay_comp {p : X} (γ : basedMinimizingRays p) :
    Isometry (γ.val ∘ NNReal.isometryEquivFromIciZero) :=
  (mem_basedMinimizingRays.mp γ.property).2.comp NNReal.isometryEquivFromIciZero.isometry

/-- The positive-sign Busemann function of a ray parametrized by nonnegative reals. -/
def basedRayBusemann {p : X} (γ : basedMinimizingRays p) : X → ℝ :=
  busemann (γ.val ∘ NNReal.isometryEquivFromIciZero)

/-- Read a based ray's Busemann function through its real half-line parametrization. -/
theorem basedRayBusemann_def {p : X} (γ : basedMinimizingRays p) :
    basedRayBusemann γ = busemann (γ.val ∘ NNReal.isometryEquivFromIciZero) :=
  (rfl)

/-- The Busemann function of a based ray is 1-Lipschitz. -/
theorem lipschitzWith_basedRayBusemann {p : X} (γ : basedMinimizingRays p) :
    LipschitzWith 1 (basedRayBusemann γ) := by
  rw [basedRayBusemann_def]
  exact lipschitzWith_busemann (isometry_basedRay_comp γ)

/-- The Busemann function recovers the time parameter on the based ray. -/
@[simp] theorem basedRayBusemann_apply_ray {p : X} (γ : basedMinimizingRays p) (t : ℝ≥0) :
    basedRayBusemann γ (γ.val t) = (t : ℝ) := by
  have h := busemann_apply_ray (isometry_basedRay_comp γ)
    (NNReal.isometryEquivFromIciZero.symm t)
  rw [Function.comp_apply, NNReal.isometryEquivFromIciZero.apply_symm_apply] at h
  simpa only [basedRayBusemann_def, NNReal.coe_isometryEquivFromIciZero_symm] using h

/-- A based ray's Busemann function vanishes at its base point. -/
@[simp] theorem basedRayBusemann_base {p : X} (γ : basedMinimizingRays p) :
    basedRayBusemann γ p = 0 := by
  simpa only [(mem_basedMinimizingRays.mp γ.property).1, NNReal.coe_zero] using
    basedRayBusemann_apply_ray γ 0

/-- The directional increase of the Busemann function is bounded by distance. -/
theorem basedRayBusemann_le_add_dist {p : X} (γ : basedMinimizingRays p) (x y : X) :
    basedRayBusemann γ x ≤ basedRayBusemann γ y + dist x y := by
  rw [basedRayBusemann_def]
  exact busemann_le_busemann_add_dist (isometry_basedRay_comp γ) x y

/-- The intersection of the sublevels of the positive-sign Busemann functions of
all based rays. The individual sublevels are complements of open horoballs. -/
def busemannSublevelInter (p : X) (r : ℝ) : Set X :=
  ⋂ γ : basedMinimizingRays p, {x | basedRayBusemann γ x ≤ r}

/-- Express the intersection as an indexed intersection of the individual ray sublevels. -/
theorem busemannSublevelInter_def (p : X) (r : ℝ) :
    busemannSublevelInter p r = ⋂ γ : basedMinimizingRays p, {x | basedRayBusemann γ x ≤ r} := by
  unfold busemannSublevelInter
  rfl

/-- Membership means satisfying the sublevel inequality for every based ray. -/
@[simp] theorem mem_busemannSublevelInter {p x : X} {r : ℝ} :
    x ∈ busemannSublevelInter p r ↔ ∀ γ : basedMinimizingRays p, basedRayBusemann γ x ≤ r := by
  simp only [busemannSublevelInter_def, mem_iInter, mem_ofPred_eq]

/-- Intersections of ray sublevels are closed. -/
theorem isClosed_busemannSublevelInter (p : X) (r : ℝ) :
    IsClosed (busemannSublevelInter p r) := by
  rw [busemannSublevelInter_def]
  exact isClosed_iInter fun γ ↦
    isClosed_le (lipschitzWith_basedRayBusemann γ).continuous
      continuous_const

/-- The closed ball of radius `r` is contained in the corresponding intersection. -/
theorem closedBall_subset_busemannSublevelInter (p : X) (r : ℝ) :
    closedBall p r ⊆ busemannSublevelInter p r := by
  intro x hx
  apply mem_busemannSublevelInter.mpr
  intro γ
  exact (basedRayBusemann_le_add_dist γ x p).trans
    (by simpa only [basedRayBusemann_base, zero_add] using mem_closedBall.mp hx)

/-- The intersections of ray sublevels grow monotonically with their level. -/
theorem busemannSublevelInter_mono (p : X) : Monotone (busemannSublevelInter p) := by
  intro r s hrs x hx
  exact mem_busemannSublevelInter.mpr fun γ ↦ (mem_busemannSublevelInter.mp hx γ).trans hrs

/-- A strictly larger level contains the smaller intersection in its interior. -/
theorem busemannSublevelInter_subset_interior (p : X) {r s : ℝ} (hrs : r < s) :
    busemannSublevelInter p r ⊆ interior (busemannSublevelInter p s) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ball_mem_nhds x (sub_pos.mpr hrs))
  intro y hy
  apply mem_busemannSublevelInter.mpr
  intro γ
  have h := basedRayBusemann_le_add_dist γ y x
  have hxy := mem_ball.mp hy
  have hb := mem_busemannSublevelInter.mp hx γ
  linarith

/-- The increasing union of the intersections covers the space. -/
theorem iUnion_busemannSublevelInter (p : X) : ⋃ r : ℝ, busemannSublevelInter p r = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨dist x p, closedBall_subset_busemannSublevelInter p (dist x p) (by simp)⟩

/-- If every based ray's Busemann function is convex along a segment, both endpoints
lying in a level imply that the entire segment lies in that level. -/
theorem mapsTo_busemannSublevelInter_of_convexOn {curve : ℝ → X} {a b r : ℝ} {p : X}
    (hconv : ∀ γ : basedMinimizingRays p, ConvexOn ℝ (Icc a b) (basedRayBusemann γ ∘ curve))
    (ha : curve a ∈ busemannSublevelInter p r) (hb : curve b ∈ busemannSublevelInter p r) :
    MapsTo curve (Icc a b) (busemannSublevelInter p r) := by
  intro t ht
  apply mem_busemannSublevelInter.mpr
  intro γ
  have hab := ht.1.trans ht.2
  exact ((hconv γ).le_max_of_mem_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ht).trans
    (max_le (mem_busemannSublevelInter.mp ha γ) (mem_busemannSublevelInter.mp hb γ))

/-- An intersection containing a minimizing radial segment to each of its points
is compact in a proper space. -/
theorem isCompact_busemannSublevelInter [ProperSpace X] (p : X) (r : ℝ)
    (hsegments : ∀ q ∈ busemannSublevelInter p r, ∃ γ : ℝ → X,
      IsGeodesicSegment γ p q ∧ MapsTo γ (Icc 0 1) (busemannSublevelInter p r)) :
    IsCompact (busemannSublevelInter p r) := by
  by_contra hnc
  obtain ⟨γ, hγ, hmem⟩ :=
    (isClosed_busemannSublevelInter p r).exists_isometry_ray_of_not_isCompact hnc hsegments
  let t : ℝ≥0 := ⟨max r 0 + 1, by positivity⟩
  have hb := mem_busemannSublevelInter.mp (hmem (mem_range_self t)) ⟨γ, hγ⟩
  have heq := basedRayBusemann_apply_ray ⟨γ, hγ⟩ t
  have ht : r < (t : ℝ) := (le_max_left r (0 : ℝ)).trans_lt (lt_add_one _)
  rw [heq] at hb
  exact (not_lt_of_ge hb) ht

/-- In a geodesic space the distance from a point in a level to its complement
is at most the slack in each defining ray inequality. -/
theorem infDist_compl_busemannSublevelInter_le [IsGeodesicSpace X] {p x : X} {c : ℝ}
    (hx : x ∈ busemannSublevelInter p c) (γ : basedMinimizingRays p) :
    infDist x (busemannSublevelInter p c)ᶜ ≤ c - basedRayBusemann γ x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hb := mem_busemannSublevelInter.mp hx γ
  have hε' : 0 < ε / 2 := by positivity
  have hr : 0 < c - basedRayBusemann γ x + ε / 2 := by linarith
  have hnear : ∃ y : X, dist x y = c - basedRayBusemann γ x + ε / 2 ∧
      basedRayBusemann γ x + (c - basedRayBusemann γ x + ε / 2) - ε / 2 <
        basedRayBusemann γ y :=
    exists_dist_eq_and_lt_busemann (isometry_basedRay_comp γ) x hr hε'
  obtain ⟨y, hd, hcal⟩ := hnear
  have hy : y ∈ (busemannSublevelInter p c)ᶜ := by
    rw [mem_compl_iff]
    intro hy
    have hbound := mem_busemannSublevelInter.mp hy γ
    linarith
  have hdist := infDist_le_dist_of_mem (x := x) hy
  rw [hd] at hdist
  linarith

/-- A common lower bound on the slack in the ray inequalities is a lower bound
on the distance to the nonempty complement. -/
theorem le_infDist_compl_busemannSublevelInter {p x : X} {c r : ℝ}
    (hne : (busemannSublevelInter p c)ᶜ.Nonempty)
    (hbound : ∀ γ : basedMinimizingRays p, r ≤ c - basedRayBusemann γ x) :
    r ≤ infDist x (busemannSublevelInter p c)ᶜ := by
  apply (le_infDist hne).2
  intro y hy
  rw [mem_compl_iff, mem_busemannSublevelInter] at hy
  push Not at hy
  obtain ⟨γ, hb⟩ := hy
  have hx := hbound γ
  have hLip := basedRayBusemann_le_add_dist γ y x
  rw [dist_comm y x] at hLip
  linarith

/-- For a level with nonempty complement, its inner parallel set at nonnegative
depth `r` is the level `c - r`. Both levels can be arbitrary real numbers. -/
theorem sep_le_infDist_compl_busemannSublevelInter [IsGeodesicSpace X] (p : X) (c : ℝ)
    (hne : (busemannSublevelInter p c)ᶜ.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    {x ∈ busemannSublevelInter p c | r ≤ infDist x (busemannSublevelInter p c)ᶜ} =
      busemannSublevelInter p (c - r) := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    apply mem_busemannSublevelInter.mpr
    intro γ
    have h := hd.trans (infDist_compl_busemannSublevelInter_le hx γ)
    linarith
  · intro hx
    refine ⟨busemannSublevelInter_mono p (sub_le_self c hr) hx,
      le_infDist_compl_busemannSublevelInter hne fun γ ↦ ?_⟩
    have hb := mem_busemannSublevelInter.mp hx γ
    linarith

/-- In a geodesic space, depth is concave along curves inside a level if the defining
Busemann functions are convex along those curves. With empty complement the depth is zero. -/
theorem concaveOn_infDist_compl_busemannSublevelInter [IsGeodesicSpace X]
    {p : X} {c a b : ℝ} {curve : ℝ → X}
    (hmem : MapsTo curve (Icc a b) (busemannSublevelInter p c))
    (hconv : ∀ γ : basedMinimizingRays p, ConvexOn ℝ (Icc a b) (basedRayBusemann γ ∘ curve)) :
    ConcaveOn ℝ (Icc a b) (fun t ↦ infDist (curve t) (busemannSublevelInter p c)ᶜ) := by
  by_cases hne : (busemannSublevelInter p c)ᶜ.Nonempty
  · refine ⟨convex_Icc a b, ?_⟩
    intro u hu v hv α β hα hβ hsum
    simp only [smul_eq_mul]
    apply le_infDist_compl_busemannSublevelInter hne
    intro γ
    have hdu := infDist_compl_busemannSublevelInter_le (hmem hu) γ
    have hdv := infDist_compl_busemannSublevelInter_le (hmem hv) γ
    have hJ := (hconv γ).2 hu hv hα hβ hsum
    simp only [Function.comp_apply, smul_eq_mul] at hJ
    have hc : c * (α + β) = c := by rw [hsum, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hdu hα, mul_le_mul_of_nonneg_left hdv hβ, hc]
  · simp only [Set.not_nonempty_iff_eq_empty.mp hne, infDist_empty]
    exact concaveOn_const _ (convex_Icc a b)

private def exhaustionValues (p x : X) : Set ℝ :=
  {0} ∪ range (fun γ : basedMinimizingRays p ↦ basedRayBusemann γ x)

/-- The supremum of zero and the values of all based ray Busemann functions. -/
def busemannExhaustion (p x : X) : ℝ := sSup (exhaustionValues p x)

/-- Express the exhaustion as the supremum of zero and the range of the ray values. -/
theorem busemannExhaustion_def (p x : X) :
    busemannExhaustion p x =
      sSup ({0} ∪ range (fun γ : basedMinimizingRays p ↦ basedRayBusemann γ x)) := by
  unfold busemannExhaustion exhaustionValues
  rfl

private theorem exhaustionValues_nonempty (p x : X) : (exhaustionValues p x).Nonempty :=
  ⟨0, Or.inl rfl⟩

private theorem exhaustionValues_le {p x : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ γ : basedMinimizingRays p, basedRayBusemann γ x ≤ r) :
    ∀ v ∈ exhaustionValues p x, v ≤ r := by
  rintro v (hv | ⟨γ, rfl⟩)
  · simpa only [mem_singleton_iff.mp hv] using hr
  · exact h γ

private theorem exhaustionValues_bddAbove (p x : X) : BddAbove (exhaustionValues p x) :=
  ⟨dist x p, exhaustionValues_le dist_nonneg (mem_busemannSublevelInter.mp
    (closedBall_subset_busemannSublevelInter p (dist x p) (by simp : x ∈ closedBall p _)))⟩

/-- The Busemann exhaustion function is nonnegative. -/
theorem busemannExhaustion_nonneg (p x : X) : 0 ≤ busemannExhaustion p x :=
  le_csSup (exhaustionValues_bddAbove p x) (Or.inl rfl)

/-- The exhaustion bounds each based ray Busemann function above. -/
theorem basedRayBusemann_le_busemannExhaustion {p : X} (γ : basedMinimizingRays p) (x : X) :
    basedRayBusemann γ x ≤ busemannExhaustion p x :=
  le_csSup (exhaustionValues_bddAbove p x) (Or.inr ⟨γ, rfl⟩)

/-- An exhaustion value is at most a level exactly when the level is nonnegative
and the point lies in the intersection of the ray sublevels. -/
theorem busemannExhaustion_le_iff {p x : X} {r : ℝ} :
    busemannExhaustion p x ≤ r ↔ 0 ≤ r ∧ x ∈ busemannSublevelInter p r := by
  constructor
  · exact fun h ↦ ⟨(busemannExhaustion_nonneg p x).trans h,
      mem_busemannSublevelInter.mpr fun γ ↦ (basedRayBusemann_le_busemannExhaustion γ x).trans h⟩
  · rintro ⟨hr, hx⟩
    exact csSup_le (exhaustionValues_nonempty p x)
      (exhaustionValues_le hr (mem_busemannSublevelInter.mp hx))

/-- The exhaustion is bounded above by the distance to its base point. -/
theorem busemannExhaustion_le_dist (p x : X) : busemannExhaustion p x ≤ dist x p :=
  busemannExhaustion_le_iff.mpr ⟨dist_nonneg,
    closedBall_subset_busemannSublevelInter p (dist x p) (by simp)⟩

/-- The exhaustion vanishes at its base point. -/
@[simp] theorem busemannExhaustion_self (p : X) : busemannExhaustion p p = 0 :=
  le_antisymm (by simpa only [dist_self] using busemannExhaustion_le_dist p p)
    (busemannExhaustion_nonneg p p)

/-- The value of the exhaustion along a based ray is its time parameter. -/
@[simp] theorem busemannExhaustion_apply_ray {p : X} (γ : basedMinimizingRays p) (t : ℝ≥0) :
    busemannExhaustion p (γ.val t) = t := by
  have hlower := basedRayBusemann_le_busemannExhaustion γ (γ.val t)
  have hupper := busemannExhaustion_le_dist p (γ.val t)
  rw [basedRayBusemann_apply_ray] at hlower
  exact le_antisymm (hupper.trans_eq (dist_apply_of_mem_basedMinimizingRays γ.property t)) hlower

/-- The exhaustion function is 1-Lipschitz. -/
theorem lipschitzWith_busemannExhaustion (p : X) : LipschitzWith 1 (busemannExhaustion p) := by
  apply LipschitzWith.of_le_add
  intro x y
  apply csSup_le (exhaustionValues_nonempty p x)
  apply exhaustionValues_le (add_nonneg (busemannExhaustion_nonneg p y) dist_nonneg)
  intro γ
  exact (basedRayBusemann_le_add_dist γ x y).trans
    (add_le_add_left (basedRayBusemann_le_busemannExhaustion γ y) _)

/-- The exhaustion is convex along curves on which the individual ray functions are convex. -/
theorem convexOn_busemannExhaustion_comp {p : X} {curve : ℝ → X} {a b : ℝ}
    (hconv : ∀ γ : basedMinimizingRays p, ConvexOn ℝ (Icc a b) (basedRayBusemann γ ∘ curve)) :
    ConvexOn ℝ (Icc a b) (busemannExhaustion p ∘ curve) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro u hu v hv α β hα hβ hsum
  simp only [Function.comp_apply, smul_eq_mul]
  apply csSup_le (exhaustionValues_nonempty p _)
  apply exhaustionValues_le (add_nonneg (mul_nonneg hα (busemannExhaustion_nonneg p _))
    (mul_nonneg hβ (busemannExhaustion_nonneg p _)))
  intro γ
  have h := (hconv γ).2 hu hv hα hβ hsum
  simp only [Function.comp_apply, smul_eq_mul] at h
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (basedRayBusemann_le_busemannExhaustion γ _) hα)
    (mul_le_mul_of_nonneg_left (basedRayBusemann_le_busemannExhaustion γ _) hβ))

/-- The exhaustion sublevels are geodesically convex when each based ray's
Busemann function is convex along every minimizing segment. -/
theorem isGeodesicallyConvexSet_busemannExhaustion_sublevel {p : X} (r : ℝ)
    (hconv : ∀ γ : basedMinimizingRays p, ∀ {x y : X} {c : ℝ → X}, IsGeodesicSegment c x y →
      ConvexOn ℝ (Icc 0 1) (basedRayBusemann γ ∘ c)) :
    IsGeodesicallyConvexSet {x | busemannExhaustion p x ≤ r} := by
  rw [isGeodesicallyConvexSet_def]
  intro x hx y hy c hc t ht
  have h := convexOn_busemannExhaustion_comp (fun γ ↦ hconv γ hc)
  have ht' := h.le_max_of_mem_Icc (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ht
  simp only [Function.comp_apply, hc.source, hc.target] at ht'
  exact ht'.trans (max_le hx hy)

/-- The exhaustion sublevel is the intersection of ray sublevels at a nonnegative level. -/
theorem setOf_busemannExhaustion_le_eq_busemannSublevelInter (p : X) {r : ℝ} (hr : 0 ≤ r) :
    {x | busemannExhaustion p x ≤ r} = busemannSublevelInter p r := by
  ext x
  simp only [mem_ofPred_eq, busemannExhaustion_le_iff, hr, true_and, mem_busemannSublevelInter]

/-- A nonnegative exhaustion sublevel with nonempty complement has inner parallel
sets given by lowering its level by the depth, while the new level is nonnegative. -/
theorem sep_le_infDist_compl_busemannExhaustion_sublevel [IsGeodesicSpace X] (p : X)
    {c r : ℝ} (hr : 0 ≤ r) (hcr : 0 ≤ c - r)
    (hne : ({x | busemannExhaustion p x ≤ c}ᶜ : Set X).Nonempty) :
    {x ∈ {x | busemannExhaustion p x ≤ c} |
      r ≤ infDist x {x | busemannExhaustion p x ≤ c}ᶜ} = {x | busemannExhaustion p x ≤ c - r} := by
  have hc : 0 ≤ c := by linarith
  rw [setOf_busemannExhaustion_le_eq_busemannSublevelInter p hc] at hne
  rw [setOf_busemannExhaustion_le_eq_busemannSublevelInter p hc,
    setOf_busemannExhaustion_le_eq_busemannSublevelInter p hcr]
  exact sep_le_infDist_compl_busemannSublevelInter p c hne hr

/-- A sublevel is compact in a proper space when each of its points is joined to the
base by a minimizing segment on which the based ray functions are convex. -/
theorem isCompact_busemannExhaustion_sublevel [ProperSpace X] {p : X} (r : ℝ)
    (hsegments : ∀ q, busemannExhaustion p q ≤ r → ∃ c : ℝ → X, IsGeodesicSegment c p q ∧
      ∀ γ : basedMinimizingRays p, ConvexOn ℝ (Icc 0 1) (basedRayBusemann γ ∘ c)) :
    IsCompact {x | busemannExhaustion p x ≤ r} := by
  by_cases hr : 0 ≤ r
  · rw [setOf_busemannExhaustion_le_eq_busemannSublevelInter p hr]
    apply isCompact_busemannSublevelInter
    intro q hq
    obtain ⟨c, hc, hconv⟩ := hsegments q (busemannExhaustion_le_iff.mpr ⟨hr, hq⟩)
    have hp := closedBall_subset_busemannSublevelInter p r (mem_closedBall_self hr)
    exact ⟨c, hc, mapsTo_busemannSublevelInter_of_convexOn hconv
      (hc.source.symm ▸ hp) (hc.target.symm ▸ hq)⟩
  · have hempty : {x | busemannExhaustion p x ≤ r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hr (busemannExhaustion_le_iff.mp hx).1
    rw [hempty]
    exact isCompact_empty

end TauCeti

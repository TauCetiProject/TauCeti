/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Link

/-!
# The metric cone obtained from source rays

Homogeneous source-ray distance limits give the cosine formula and its
triangle inequality. The separation quotient of nonnegative radii and the
asymptotic link is a metric cone. Its bounded radial regions are compact
when the based ray space is compact.

Reference: Kleiner--Lott, Theorem 41.2, Case 2, p. 2677, and Appendix G,
p. 2852 (corrected 2013).

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincare conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- The full cosine formula is the limit of rescaled source distances,
including either endpoint at the vertex. -/
private theorem tendsto_rescaled_ray_distance_cosine (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) (r s : ℝ≥0) :
    Tendsto (fun L : ℝ => dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L)
      atTop (𝓝 (Real.sqrt (((r : ℝ) - s) ^ 2 + r * s * asymptoticRayDistance γ η ^ 2))) := by
  by_cases hr : r = 0
  · subst r
    have heq : (fun L : ℝ =>
        dist (rayExtension γ ((0 : ℝ≥0) * L)) (rayExtension η (s * L)) / L) =ᶠ[atTop]
        fun _ => (s : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact dist_rayExtension_zero_mul_div γ η s hL
    simpa only [NNReal.coe_zero, zero_sub, neg_sq, zero_mul, add_zero,
      Real.sqrt_sq s.coe_nonneg] using (tendsto_const_nhds.congr' heq.symm)
  by_cases hs : s = 0
  · subst s
    have heq : (fun L : ℝ =>
        dist (rayExtension γ (r * L)) (rayExtension η ((0 : ℝ≥0) * L)) / L) =ᶠ[atTop]
        fun _ => (r : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact dist_rayExtension_mul_zero_div γ η r hL
    simpa only [NNReal.coe_zero, sub_zero, mul_zero, zero_mul, add_zero,
      Real.sqrt_sq r.coe_nonneg] using (tendsto_const_nhds.congr' heq.symm)
  obtain ⟨q, hq, hlim⟩ := exists_homogeneous_basedRay_distance_limit hcomparison γ η
  have hunit := (hlim 1 1 zero_lt_one zero_lt_one).2
  simp only [one_mul, mul_one, one_pow] at hunit
  have hD : asymptoticRayDistance γ η = Real.sqrt (1 + 1 - 2 * q) :=
    tendsto_nhds_unique (tendsto_asymptoticRayDistance hcomparison γ η) hunit
  have hDsq : asymptoticRayDistance γ η ^ 2 = 2 - 2 * q := by
    rw [hD, Real.sq_sqrt (by linarith [hq.2])]
    ring
  have hformula : ((r : ℝ) - s) ^ 2 + r * s * asymptoticRayDistance γ η ^ 2 =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s * q := by rw [hDsq]; ring
  rw [hformula]
  exact (hlim r s (by exact_mod_cast (pos_iff_ne_zero.mpr hr))
    (by exact_mod_cast (pos_iff_ne_zero.mpr hs))).2

/-- The cosine distance before collapsing the radius-zero slice. -/
def conePairDistance (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) : ℝ :=
  Real.sqrt (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2)

/-- The formula for the distance of radial-angular representatives. -/
theorem conePairDistance_def (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    conePairDistance hcomparison a b =
      Real.sqrt (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2) := (rfl)

/-- The radial-angular cone distance vanishes on the diagonal. -/
@[simp] theorem conePairDistance_self (hcomparison : RayComparison p)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) : conePairDistance hcomparison a a = 0 := by
  simp [conePairDistance]

/-- The radial-angular cone distance is symmetric. -/
theorem conePairDistance_comm (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    conePairDistance hcomparison a b = conePairDistance hcomparison b a := by
  unfold conePairDistance
  rw [dist_comm a.2 b.2]
  congr 1
  ring

/-- The cone distance satisfies the triangle inequality on radial-angular representatives. -/
theorem conePairDistance_triangle (hcomparison : RayComparison p)
    (a b c : ℝ≥0 × AsymptoticLink p hcomparison) :
    conePairDistance hcomparison a c ≤
      conePairDistance hcomparison a b + conePairDistance hcomparison b c := by
  obtain ⟨γ, hγ⟩ := surjective_asymptoticLinkProjection hcomparison a.2
  obtain ⟨η, hη⟩ := surjective_asymptoticLinkProjection hcomparison b.2
  obtain ⟨ζ, hζ⟩ := surjective_asymptoticLinkProjection hcomparison c.2
  have hab := tendsto_rescaled_ray_distance_cosine hcomparison γ η a.1 b.1
  have hbc := tendsto_rescaled_ray_distance_cosine hcomparison η ζ b.1 c.1
  have hac := tendsto_rescaled_ray_distance_cosine hcomparison γ ζ a.1 c.1
  -- Express the link distances through the chosen representatives before taking the limit.
  simp only [conePairDistance_def, ← hγ, ← hη, ← hζ, dist_asymptoticLinkProjection]
  apply le_of_tendsto_of_tendsto hac (hab.add hbc)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hL.le

/-- Radial difference is bounded by the full cone distance. -/
theorem abs_sub_le_conePairDistance (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    |(a.1 : ℝ) - b.1| ≤ conePairDistance hcomparison a b := by
  rw [conePairDistance, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg a.1.coe_nonneg b.1.coe_nonneg)
    (sq_nonneg _))

/-- The cosine formula gives the pseudometric on radius-link pairs. -/
@[instance_reducible] def conePairPseudoMetric (hcomparison : RayComparison p) :
    PseudoMetricSpace (ℝ≥0 × AsymptoticLink p hcomparison) where
  dist := conePairDistance hcomparison
  dist_self := conePairDistance_self hcomparison
  dist_comm := conePairDistance_comm hcomparison
  dist_triangle := conePairDistance_triangle hcomparison

/-- The metric cone over the asymptotic link. Its vertex exists when the link is
nonempty, equivalently when there is a based minimizing ray.
With an empty link, the cone is empty. -/
def AsymptoticCone (p : X) (hcomparison : RayComparison p) :=
  @SeparationQuotient (ℝ≥0 × AsymptoticLink p hcomparison)
    (conePairPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace

/-- The cone inherits the radial-angular metric from the quotient. -/
@[no_expose] instance instMetricSpaceAsymptoticCone (hcomparison : RayComparison p) :
    MetricSpace (AsymptoticCone p hcomparison) :=
  @SeparationQuotient.instMetricSpace (ℝ≥0 × AsymptoticLink p hcomparison)
    (conePairPseudoMetric hcomparison)

/-- Project a radius and a link point into the metric cone. -/
def asymptoticConeProjection (hcomparison : RayComparison p)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) : AsymptoticCone p hcomparison :=
  @SeparationQuotient.mk (ℝ≥0 × AsymptoticLink p hcomparison)
    (conePairPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace a

/-- Radial representatives in the metric cone. -/
def asymptoticConeRayProjection (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) : AsymptoticCone p hcomparison :=
  asymptoticConeProjection hcomparison (a.1, asymptoticLinkProjection hcomparison a.2)

/-- A ray projects to the cone point with its given radius and projected link direction. -/
theorem asymptoticConeRayProjection_def (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) :
    asymptoticConeRayProjection hcomparison a =
      asymptoticConeProjection hcomparison (a.1, asymptoticLinkProjection hcomparison a.2) :=
  (rfl)

/-- Compatible functions on radial-angular representatives descend to the cone. -/
def asymptoticConeLift (hcomparison : RayComparison p) {Y : Type*}
    (f : ℝ≥0 × AsymptoticLink p hcomparison → Y)
    (hf : ∀ a b, conePairDistance hcomparison a b = 0 → f a = f b) :
    AsymptoticCone p hcomparison → Y :=
  @SeparationQuotient.lift (ℝ≥0 × AsymptoticLink p hcomparison) Y
    (conePairPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace f
    (fun a b hab => hf a b (@Inseparable.dist_eq_zero _ (conePairPseudoMetric hcomparison) a b hab))

/-- The descended function evaluates to the original function on a representative. -/
@[simp] theorem asymptoticConeLift_projection (hcomparison : RayComparison p) {Y : Type*}
    (f : ℝ≥0 × AsymptoticLink p hcomparison → Y)
    (hf : ∀ a b, conePairDistance hcomparison a b = 0 → f a = f b)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) :
    asymptoticConeLift hcomparison f hf (asymptoticConeProjection hcomparison a) = f a := by
  exact @SeparationQuotient.lift_mk (ℝ≥0 × AsymptoticLink p hcomparison) Y
    (conePairPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace f _ a

/-- The quotient cone metric is the radial-angular cone distance. -/
@[simp] theorem dist_asymptoticConeProjection (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    dist (asymptoticConeProjection hcomparison a) (asymptoticConeProjection hcomparison b) =
      Real.sqrt (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2) := by
  unfold asymptoticConeProjection instMetricSpaceAsymptoticCone
  let := conePairPseudoMetric hcomparison
  exact SeparationQuotient.dist_mk a b

/-- Every cone point is represented by a nonnegative radius and a link point. -/
theorem surjective_asymptoticConeProjection (hcomparison : RayComparison p) :
    Function.Surjective (asymptoticConeProjection hcomparison) := by
  exact @SeparationQuotient.surjective_mk (ℝ≥0 × AsymptoticLink p hcomparison)
    (conePairPseudoMetric hcomparison).toUniformSpace.toTopologicalSpace

/-- Every cone point is represented by a nonnegative radius and a based minimizing ray. -/
theorem surjective_asymptoticConeRayProjection (hc : RayComparison p) :
    Function.Surjective (asymptoticConeRayProjection hc) := by
  intro z
  obtain ⟨⟨r, u⟩, rfl⟩ := surjective_asymptoticConeProjection hc z
  obtain ⟨γ, rfl⟩ := surjective_asymptoticLinkProjection hc u
  exact ⟨(r, γ), asymptoticConeRayProjection_def hc _⟩

/-- The radial coordinate of a cone point. -/
def asymptoticConeRadius (hcomparison : RayComparison p) :
    AsymptoticCone p hcomparison → ℝ≥0 :=
  asymptoticConeLift hcomparison Prod.fst (fun a b hab ↦ by
    apply NNReal.coe_injective
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    exact (abs_sub_le_conePairDistance hcomparison a b).trans_eq hab)

/-- Projection retains the chosen radial coordinate. -/
@[simp] theorem asymptoticConeRadius_projection (hcomparison : RayComparison p)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) :
    asymptoticConeRadius hcomparison (asymptoticConeProjection hcomparison a) = a.1 :=
  asymptoticConeLift_projection hcomparison _ _ a

/-- The projection of a ray at a given radius retains that radius. -/
@[simp] theorem asymptoticConeRadius_rayProjection (hcomparison : RayComparison p)
    (a : ℝ≥0 × basedMinimizingRays p) :
    asymptoticConeRadius hcomparison (asymptoticConeRayProjection hcomparison a) = a.1 :=
  asymptoticConeRadius_projection hcomparison _

/-- The cone radius is one-Lipschitz. -/
theorem lipschitzWith_asymptoticConeRadius (hcomparison : RayComparison p) :
    LipschitzWith 1 (asymptoticConeRadius hcomparison) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  obtain ⟨b, rfl⟩ := surjective_asymptoticConeProjection hcomparison b
  simpa only [asymptoticConeRadius_projection, NNReal.dist_eq, NNReal.coe_one, one_mul,
    dist_asymptoticConeProjection, conePairDistance] using
    abs_sub_le_conePairDistance hcomparison a b

/-- Scaling both radii scales their cone distance by the same factor. -/
theorem conePairDistance_mul (hcomparison : RayComparison p) (c : ℝ≥0)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    conePairDistance hcomparison (c * a.1, a.2) (c * b.1, b.2) =
      c * conePairDistance hcomparison a b := by
  unfold conePairDistance
  calc
    _ = Real.sqrt ((c : ℝ) ^ 2 *
        (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.coe_nonneg]

/-- Radial multiplication is well-defined on the constructed metric quotient. -/
def asymptoticConeDilation (hcomparison : RayComparison p) (c : ℝ≥0) :
    AsymptoticCone p hcomparison → AsymptoticCone p hcomparison :=
  asymptoticConeLift hcomparison (fun a => asymptoticConeProjection hcomparison (c * a.1, a.2))
    (fun a b hab => by
      apply dist_eq_zero.mp
      rw [dist_asymptoticConeProjection, ← conePairDistance_def,
        conePairDistance_mul, hab, mul_zero])

/-- Dilation acts on a representative by multiplying its radius. -/
@[simp] theorem asymptoticConeDilation_projection (hcomparison : RayComparison p) (c : ℝ≥0)
    (a : ℝ≥0 × AsymptoticLink p hcomparison) :
    asymptoticConeDilation hcomparison c (asymptoticConeProjection hcomparison a) =
      asymptoticConeProjection hcomparison (c * a.1, a.2) :=
  asymptoticConeLift_projection hcomparison _ _ a

/-- A common dilation multiplies all cone distances by its factor. -/
@[simp] theorem dist_asymptoticConeDilation (hcomparison : RayComparison p) (c : ℝ≥0)
    (a b : AsymptoticCone p hcomparison) :
    dist (asymptoticConeDilation hcomparison c a) (asymptoticConeDilation hcomparison c b) =
      c * dist a b := by
  obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  obtain ⟨b, rfl⟩ := surjective_asymptoticConeProjection hcomparison b
  simpa only [asymptoticConeDilation_projection, dist_asymptoticConeProjection,
    conePairDistance_def] using conePairDistance_mul hcomparison c a b

/-- Dilation multiplies the cone radius by its factor. -/
@[simp] theorem asymptoticConeRadius_dilation (hcomparison : RayComparison p) (c : ℝ≥0)
    (a : AsymptoticCone p hcomparison) :
    asymptoticConeRadius hcomparison (asymptoticConeDilation hcomparison c a) =
      c * asymptoticConeRadius hcomparison a := by
  obtain ⟨a, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  rw [asymptoticConeDilation_projection, asymptoticConeRadius_projection,
    asymptoticConeRadius_projection]

/-- Dilation by one is the identity. -/
@[simp] theorem asymptoticConeDilation_one (hcomparison : RayComparison p)
    (a : AsymptoticCone p hcomparison) : asymptoticConeDilation hcomparison 1 a = a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  simp only [asymptoticConeDilation_projection, one_mul]

/-- Successive dilations multiply their radial factors. -/
theorem asymptoticConeDilation_mul (hcomparison : RayComparison p) (c d : ℝ≥0)
    (a : AsymptoticCone p hcomparison) :
    asymptoticConeDilation hcomparison c (asymptoticConeDilation hcomparison d a) =
      asymptoticConeDilation hcomparison (c * d) a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  simp only [asymptoticConeDilation_projection, mul_assoc]

/-- Along one link direction the cone distance is the radial distance. -/
theorem dist_asymptoticConeProjection_same_link (hcomparison : RayComparison p)
    (r s : ℝ≥0) (l : AsymptoticLink p hcomparison) :
    dist (asymptoticConeProjection hcomparison (r, l))
      (asymptoticConeProjection hcomparison (s, l)) = dist r s := by
  rw [dist_asymptoticConeProjection]
  simp [Real.sqrt_sq_eq_abs, NNReal.dist_eq]

/-- The distance between two dilations of a point equals radial displacement. -/
theorem dist_asymptoticConeDilation_same_point (hcomparison : RayComparison p) (c d : ℝ≥0)
    (a : AsymptoticCone p hcomparison) :
    dist (asymptoticConeDilation hcomparison c a) (asymptoticConeDilation hcomparison d a) =
      |(c : ℝ) - d| * asymptoticConeRadius hcomparison a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  rw [asymptoticConeDilation_projection, asymptoticConeDilation_projection,
    dist_asymptoticConeProjection_same_link, asymptoticConeRadius_projection, NNReal.dist_eq]
  simp only [NNReal.coe_mul, ← sub_mul, abs_mul, abs_of_nonneg r.coe_nonneg]

/-- Changing both dilation factor and point satisfies a quantitative distance bound. -/
theorem dist_asymptoticConeDilation_le (hcomparison : RayComparison p) (c d : ℝ≥0)
    (a b : AsymptoticCone p hcomparison) :
    dist (asymptoticConeDilation hcomparison c a) (asymptoticConeDilation hcomparison d b) ≤
      c * dist a b + |(c : ℝ) - d| * asymptoticConeRadius hcomparison b := by
  simpa only [dist_asymptoticConeDilation, dist_asymptoticConeDilation_same_point] using
    dist_triangle (asymptoticConeDilation hcomparison c a)
      (asymptoticConeDilation hcomparison c b) (asymptoticConeDilation hcomparison d b)

/-- A weighted difference of squared distances to a point and its dilation gives the squared
radius of the test point times `r - 1`, with a correction depending on the reference radius. -/
theorem sub_one_mul_asymptoticConeRadius_sq (hcomparison : RayComparison p)
    (z : AsymptoticCone p hcomparison) (r : ℝ≥0) (y : AsymptoticCone p hcomparison) :
    ((r : ℝ) - 1) * (asymptoticConeRadius hcomparison y : ℝ) ^ 2 =
      (r : ℝ) * dist y z ^ 2 -
        dist y (asymptoticConeDilation hcomparison r z) ^ 2 +
        (r : ℝ) * ((r : ℝ) - 1) * (asymptoticConeRadius hcomparison z : ℝ) ^ 2 := by
  obtain ⟨⟨a, A⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison y
  obtain ⟨⟨b, B⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison z
  have hdist (s : ℝ≥0) :
      dist (asymptoticConeProjection hcomparison (a, A))
        (asymptoticConeProjection hcomparison (s, B)) ^ 2 =
        ((a : ℝ) - s) ^ 2 + (a : ℝ) * s * dist A B ^ 2 := by
    rw [dist_asymptoticConeProjection, Real.sq_sqrt (by positivity)]
  rw [asymptoticConeDilation_projection, asymptoticConeRadius_projection,
    asymptoticConeRadius_projection, hdist b, hdist (r * b)]
  push_cast
  ring

/-- The squared distance to a dilated cone point is quadratic in the dilation factor, with
coefficients determined by the two radii and the original distance.

Adapted from `dist_sq_asymptoticConeDilation` in `AngularPaths.lean` in the
[Poincaré formalization](https://github.com/frenzymath/PoincareConjecture). -/
theorem dist_sq_asymptoticConeDilation (hcomparison : RayComparison p)
    (x z : AsymptoticCone p hcomparison) (a : ℝ≥0) :
    dist x (asymptoticConeDilation hcomparison a z) ^ 2 =
      (a : ℝ) ^ 2 * (asymptoticConeRadius hcomparison z : ℝ) ^ 2 +
        (asymptoticConeRadius hcomparison x : ℝ) ^ 2 - a *
          ((asymptoticConeRadius hcomparison z : ℝ) ^ 2 +
            (asymptoticConeRadius hcomparison x : ℝ) ^ 2 - dist x z ^ 2) := by
  calc
    _ = (a : ℝ) * dist x z ^ 2 +
        (a : ℝ) * ((a : ℝ) - 1) * (asymptoticConeRadius hcomparison z : ℝ) ^ 2 -
        ((a : ℝ) - 1) * (asymptoticConeRadius hcomparison x : ℝ) ^ 2 := by
      rw [sub_one_mul_asymptoticConeRadius_sq hcomparison z a x]
      ring
    _ = _ := by ring

/-- Rescaled distances between points on two rays converge to their projected cone distance. -/
theorem tendsto_dist_asymptoticConeProjection (hcomparison : RayComparison p)
    (γ η : basedMinimizingRays p) (r s : ℝ≥0) :
    Tendsto (fun L : ℝ => dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L)
      atTop (𝓝 (dist
        (asymptoticConeProjection hcomparison (r, asymptoticLinkProjection hcomparison γ))
        (asymptoticConeProjection hcomparison (s, asymptoticLinkProjection hcomparison η)))) := by
  simpa only [dist_asymptoticConeProjection, dist_asymptoticLinkProjection] using
    tendsto_rescaled_ray_distance_cosine hcomparison γ η r s

/-- Distance from a projected radius-zero point is exactly the other radius. -/
theorem dist_asymptoticConeProjection_zero (hcomparison : RayComparison p)
    (r : ℝ≥0) (l k : AsymptoticLink p hcomparison) :
    dist (asymptoticConeProjection hcomparison (r, l))
      (asymptoticConeProjection hcomparison (0, k)) = r := by
  rw [dist_asymptoticConeProjection]
  simp only [NNReal.coe_zero, sub_zero, mul_zero, zero_mul, add_zero,
    Real.sqrt_sq r.coe_nonneg]

/-- All radius-zero representatives determine the same cone vertex. -/
theorem asymptoticConeProjection_zero_eq (hcomparison : RayComparison p)
    (l k : AsymptoticLink p hcomparison) :
    asymptoticConeProjection hcomparison (0, l) =
      asymptoticConeProjection hcomparison (0, k) := by
  apply dist_eq_zero.mp
  exact dist_asymptoticConeProjection_zero hcomparison 0 l k

/-- The vertex represented by any link direction at radius zero. -/
def asymptoticConeVertex (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] : AsymptoticCone p hcomparison :=
  asymptoticConeProjection hcomparison (0, Classical.choice inferInstance)

/-- Every radius-zero projection is the vertex. -/
@[simp] theorem asymptoticConeProjection_zero (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] (l : AsymptoticLink p hcomparison) :
    asymptoticConeProjection hcomparison (0, l) = asymptoticConeVertex hcomparison :=
  asymptoticConeProjection_zero_eq hcomparison l _

/-- Dilation by zero sends each point to the vertex. -/
@[simp] theorem asymptoticConeDilation_zero (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] (a : AsymptoticCone p hcomparison) :
    asymptoticConeDilation hcomparison 0 a = asymptoticConeVertex hcomparison := by
  obtain ⟨⟨r, l⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
  simp only [asymptoticConeDilation_projection, zero_mul, asymptoticConeProjection_zero]

/-- The vertex has radius zero. -/
@[simp] theorem asymptoticConeRadius_vertex (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] :
    asymptoticConeRadius hcomparison (asymptoticConeVertex hcomparison) = 0 :=
  asymptoticConeRadius_projection hcomparison _

/-- The distance to the vertex is the radial coordinate. -/
@[simp] theorem dist_asymptoticConeVertex (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] (z : AsymptoticCone p hcomparison) :
    dist z (asymptoticConeVertex hcomparison) = asymptoticConeRadius hcomparison z := by
  obtain ⟨⟨r, l⟩, rfl⟩ := surjective_asymptoticConeProjection hcomparison z
  rw [← asymptoticConeProjection_zero hcomparison l, asymptoticConeRadius_projection]
  exact dist_asymptoticConeProjection_zero hcomparison r l l

/-- The vertex is the only point with radius zero. -/
theorem asymptoticConeRadius_eq_zero_iff (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] (z : AsymptoticCone p hcomparison) :
    asymptoticConeRadius hcomparison z = 0 ↔ z = asymptoticConeVertex hcomparison := by
  rw [← NNReal.coe_eq_zero, ← dist_asymptoticConeVertex hcomparison, dist_eq_zero]

/-- A radial sublevel is the closed metric ball centered at the vertex. -/
theorem asymptoticConeRadius_sublevel_eq_closedBall (hcomparison : RayComparison p)
    [Nonempty (AsymptoticLink p hcomparison)] (R : ℝ≥0) :
    {z | asymptoticConeRadius hcomparison z ≤ R} =
      Metric.closedBall (asymptoticConeVertex hcomparison) R := by
  ext z
  simp only [mem_ofPred_eq, Metric.mem_closedBall, dist_asymptoticConeVertex, NNReal.coe_le_coe]

/-- Cone representatives agree exactly when their radii agree and either the common
radius is zero or the link points agree. -/
theorem asymptoticConeProjection_eq_iff (hcomparison : RayComparison p)
    (a b : ℝ≥0 × AsymptoticLink p hcomparison) :
    asymptoticConeProjection hcomparison a = asymptoticConeProjection hcomparison b ↔
      a.1 = b.1 ∧ (a.1 = 0 ∨ a.2 = b.2) := by
  rcases a with ⟨r, l⟩
  rcases b with ⟨s, k⟩
  constructor
  · intro h
    have hrs : r = s := by
      simpa only [asymptoticConeRadius_projection] using
        congrArg (asymptoticConeRadius hcomparison) h
    subst s
    refine ⟨rfl, or_iff_not_imp_left.2 fun hr ↦ ?_⟩
    have hdist := dist_eq_zero.mpr h
    rw [dist_asymptoticConeProjection, sub_self, zero_pow (by decide), zero_add,
      Real.sqrt_eq_zero (by positivity)] at hdist
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have hsquare := (mul_eq_zero.mp hdist).resolve_left (mul_ne_zero hr' hr')
    exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hsquare))
  · rintro ⟨rfl, hr | rfl⟩
    · dsimp only at hr
      subst r
      exact asymptoticConeProjection_zero_eq hcomparison l k
    · rfl

/-- Continuity is for the original product of the radius and link topologies. -/
theorem continuous_asymptoticConeProjection (hcomparison : RayComparison p) :
    Continuous (asymptoticConeProjection hcomparison) := by
  apply continuous_iff_continuous_dist.mpr
  simp only [dist_asymptoticConeProjection]
  fun_prop

/-- Projection of a radius and a ray into the cone is continuous. -/
theorem continuous_asymptoticConeRayProjection (hcomparison : RayComparison p) :
    Continuous (asymptoticConeRayProjection hcomparison) := by
  exact (continuous_asymptoticConeProjection hcomparison).comp
    (continuous_fst.prodMk ((continuous_asymptoticLinkProjection hcomparison).comp continuous_snd))

/-- Bounded radial intervals have compact images in the metric cone. -/
theorem isCompact_asymptoticConeProjection_radial_interval [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (R : ℝ≥0) :
    IsCompact (asymptoticConeProjection hcomparison ''
      (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (AsymptoticLink p hcomparison)))) :=
  (isCompact_Icc.prod isCompact_univ).image (continuous_asymptoticConeProjection hcomparison)

/-- The entire closed radial sublevel is compact, including the vertex when the link is nonempty. -/
theorem isCompact_asymptoticConeRadius_sublevel [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (R : ℝ≥0) :
    IsCompact {a : AsymptoticCone p hcomparison | asymptoticConeRadius hcomparison a ≤ R} := by
  have heq : {a : AsymptoticCone p hcomparison | asymptoticConeRadius hcomparison a ≤ R} =
      asymptoticConeProjection hcomparison ''
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (AsymptoticLink p hcomparison))) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, rfl⟩ := surjective_asymptoticConeProjection hcomparison a
      rw [mem_ofPred_eq, asymptoticConeRadius_projection] at ha
      exact ⟨b, ⟨⟨zero_le, ha⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [mem_ofPred_eq, asymptoticConeRadius_projection]
      exact hb.1.2
  rw [heq]
  exact isCompact_asymptoticConeProjection_radial_interval hcomparison R

end TauCeti

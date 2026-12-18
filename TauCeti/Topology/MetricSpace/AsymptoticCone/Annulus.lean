/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.UniformDistance
public import TauCeti.Topology.MetricSpace.Annulus
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Rescaled annuli and radial annuli in the asymptotic cone

When rays approximate points uniformly at large scale, the uniform limit of the
rescaled ray distances gives correspondences with small distortion on closed radial annuli.
For a convergent family of related cone points at nonnegative scales, the normalized source
radii converge to the radius of the limit point. For a fixed cone radius `s` and based ray `η`,
cone points related to the source ray at radius `s * L` for positive scales `L` converge to
`asymptoticConeRayProjection hcomparison (s, η)` as the relation errors tend to zero.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2, and Appendix G.
* `exists_closedBallConeRelation_approximation_of_metricComplete` in the Poincaré formalization.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X}

/-- The closed radial annulus in the metric cone. -/
def asymptoticConeClosedAnnulus (hcomparison : RayComparison p) (a b : ℝ) :
    Set (AsymptoticCone p hcomparison) :=
  {z | a ≤ (asymptoticConeRadius hcomparison z : ℝ) ∧
    (asymptoticConeRadius hcomparison z : ℝ) ≤ b}

/-- Membership in the cone annulus is determined by the cone radius. -/
@[simp] theorem mem_asymptoticConeClosedAnnulus (hcomparison : RayComparison p)
    {a b : ℝ} {z : AsymptoticCone p hcomparison} :
    z ∈ asymptoticConeClosedAnnulus hcomparison a b ↔
      a ≤ (asymptoticConeRadius hcomparison z : ℝ) ∧
        (asymptoticConeRadius hcomparison z : ℝ) ≤ b := Iff.rfl

/-- With inner radius zero, the cone annulus is the closed ball at the vertex. -/
theorem asymptoticConeClosedAnnulus_zero_eq_closedBall (hc : RayComparison p)
    [Nonempty (AsymptoticLink p hc)] (b : ℝ) :
    asymptoticConeClosedAnnulus hc 0 b = Metric.closedBall (asymptoticConeVertex hc) b := by
  ext z
  rw [mem_asymptoticConeClosedAnnulus, Metric.mem_closedBall, dist_asymptoticConeVertex,
    and_iff_right (asymptoticConeRadius hc z).coe_nonneg]

/-- Every closed radial annulus is compact. Negative upper bounds and reversed bounds
give an empty annulus. A negative lower bound imposes no restriction on the radius. -/
theorem isCompact_asymptoticConeClosedAnnulus [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (a b : ℝ) :
    IsCompact (asymptoticConeClosedAnnulus hcomparison a b) := by
  apply (isCompact_asymptoticConeRadius_sublevel hcomparison b.toNNReal).of_isClosed_subset
  · exact isClosed_Icc.preimage
      (NNReal.continuous_coe.comp (lipschitzWith_asymptoticConeRadius hcomparison).continuous)
  · intro z hz
    exact NNReal.coe_le_coe.mp
      (((mem_asymptoticConeClosedAnnulus hcomparison).mp hz).2.trans (Real.le_coe_toNNReal b))

/-- For rescaling factor `L` and allowed rescaled error `τ`, the relation holds when some
based minimizing ray `γ` projects to `z` at radius `(dist p x / L).toNNReal` and satisfies
`dist x (rayExtension γ (dist p x)) / L < τ`. For positive `L` the projected radius is
`dist p x / L`. -/
def annulusConeRelation (hcomparison : RayComparison p) (L τ : ℝ)
    (x : X) (z : AsymptoticCone p hcomparison) : Prop :=
  ∃ γ : basedMinimizingRays p,
    asymptoticConeRayProjection hcomparison ((dist p x / L).toNNReal, γ) = z ∧
    dist x (rayExtension γ (dist p x)) / L < τ

/-- The relation holds exactly when a based ray realizes the stated radius and error bound. -/
theorem annulusConeRelation_iff (hcomparison : RayComparison p) {L τ : ℝ}
    {x : X} {z : AsymptoticCone p hcomparison} :
    annulusConeRelation hcomparison L τ x z ↔
      ∃ γ : basedMinimizingRays p,
        asymptoticConeRayProjection hcomparison ((dist p x / L).toNNReal, γ) = z ∧
        dist x (rayExtension γ (dist p x)) / L < τ :=
  Iff.rfl

/-- The relation preserves the normalized radial coordinate exactly. -/
theorem annulusConeRelation_radius (hcomparison : RayComparison p)
    {L τ : ℝ} (hL : 0 ≤ L) {x : X} {z : AsymptoticCone p hcomparison}
    (h : annulusConeRelation hcomparison L τ x z) :
    (asymptoticConeRadius hcomparison z : ℝ) = dist p x / L := by
  obtain ⟨γ, rfl, _⟩ := (annulusConeRelation_iff hcomparison).mp h
  rw [asymptoticConeRadius_rayProjection]
  exact Real.coe_toNNReal _ (div_nonneg dist_nonneg hL)

/-- Evaluating a ray at the scaled radius gives a related pair at every positive tolerance. -/
theorem annulusConeRelation_rayExtension (hc : RayComparison p) {L τ : ℝ}
    (hL : 0 < L) (hτ : 0 < τ) (r : ℝ≥0) (γ : basedMinimizingRays p) :
    annulusConeRelation hc L τ (rayExtension γ (r * L))
      (asymptoticConeRayProjection hc (r, γ)) := by
  have hd := dist_rayExtension_base γ (mul_nonneg r.coe_nonneg hL.le)
  refine (annulusConeRelation_iff hc).mpr ⟨γ, ?_, ?_⟩
  · rw [dist_rayExtension_base_mul_div γ r hL, Real.toNNReal_coe]
  · rwa [hd, dist_self, zero_div]

/-- Distance between two related cone points is at most the rescaled source distance plus
the two error tolerances. -/
theorem dist_le_of_annulusConeRelation (hc : RayComparison p) {L τ σ : ℝ}
    (hL : 0 < L) {x y : X} {u v : AsymptoticCone p hc}
    (hu : annulusConeRelation hc L τ x u) (hv : annulusConeRelation hc L σ y v) :
    dist u v ≤ dist x y / L + τ + σ := by
  obtain ⟨γ, rfl, hγ⟩ := (annulusConeRelation_iff hc).mp hu
  obtain ⟨η, rfl, hη⟩ := (annulusConeRelation_iff hc).mp hv
  have htime (z : X) : ((dist p z / L).toNNReal : ℝ) * L = dist p z := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le), div_mul_cancel₀ _ hL.ne']
  have hlimit := dist_asymptoticConeRayProjection_le hc γ η
    (dist p x / L).toNNReal (dist p y / L).toNNReal hL
  rw [htime, htime] at hlimit
  have htriangle := div_le_div_of_nonneg_right
    (dist_triangle (rayExtension γ (dist p x)) x (rayExtension η (dist p y))) hL.le
  rw [add_div, dist_comm (rayExtension γ (dist p x)) x] at htriangle
  have htriangle' := div_le_div_of_nonneg_right
    (dist_triangle x y (rayExtension η (dist p y))) hL.le
  rw [add_div] at htriangle'
  linarith only [hlimit, htriangle, htriangle', hγ, hη]

/-- The limit of normalized source radii is the radius of the limit cone point. -/
theorem tendsto_normalized_radius_of_annulusConeRelation (hcomparison : RayComparison p)
    {ι : Type*} {l : Filter ι} {L τ : ι → ℝ} {x : ι → X}
    {z : ι → AsymptoticCone p hcomparison} {z₀ : AsymptoticCone p hcomparison}
    (hL : ∀ᶠ k in l, 0 ≤ L k)
    (hrel : ∀ᶠ k in l, annulusConeRelation hcomparison (L k) (τ k) (x k) (z k))
    (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun k ↦ dist p (x k) / L k) l
      (𝓝 (asymptoticConeRadius hcomparison z₀ : ℝ)) := by
  have hcont : Continuous (fun w : AsymptoticCone p hcomparison ↦
      (asymptoticConeRadius hcomparison w : ℝ)) :=
    NNReal.continuous_coe.comp (lipschitzWith_asymptoticConeRadius hcomparison).continuous
  apply ((hcont.tendsto z₀).comp hz).congr'
  filter_upwards [hL, hrel] with k hk hr
  exact annulusConeRelation_radius hcomparison hk hr

/-- At a scaled point on a ray, the relation tolerance bounds the cone distance to the
point at the corresponding radius. -/
theorem dist_asymptoticConeRayProjection_lt_of_annulusConeRelation
    (hcomparison : RayComparison p) (s : ℝ≥0)
    (η : basedMinimizingRays p) {L τ : ℝ} (hL : 0 < L) {z : AsymptoticCone p hcomparison}
    (hrel : annulusConeRelation hcomparison L τ (rayExtension η (s * L)) z) :
    dist z (asymptoticConeRayProjection hcomparison (s, η)) < τ := by
  have hradial : dist p (rayExtension η (s * L)) = s * L :=
    dist_rayExtension_base η (mul_nonneg s.coe_nonneg hL.le)
  obtain ⟨γ, hγ, hnear⟩ := (annulusConeRelation_iff hcomparison).mp hrel
  rw [dist_rayExtension_base_mul_div η s hL, Real.toNNReal_coe] at hγ
  rw [hradial] at hnear
  rw [← hγ]
  have hbound := dist_asymptoticConeRayProjection_le hcomparison γ η s s hL
  exact hbound.trans_lt (by simpa only [dist_comm] using hnear)

/-- Cone points related to scaled points on a fixed based ray converge to its point at the
fixed cone radius as the relation error tends to zero. -/
theorem tendsto_asymptoticConeRayProjection_of_annulusConeRelation
    (hcomparison : RayComparison p) (s : ℝ≥0)
    (η : basedMinimizingRays p) {ι : Type*} {l : Filter ι} {L τ : ι → ℝ}
    {z : ι → AsymptoticCone p hcomparison}
    (hL : ∀ᶠ k in l, 0 < L k) (hτ : Tendsto τ l (𝓝 0))
    (hrel : ∀ᶠ k in l,
      annulusConeRelation hcomparison (L k) (τ k) (rayExtension η (s * L k)) (z k)) :
    Tendsto z l (𝓝 (asymptoticConeRayProjection hcomparison (s, η))) := by
  refine tendsto_of_dist_pow_le_of_tendsto_zero (n := 1) ?_ hτ
  filter_upwards [hL, hrel] with k hk hr
  simpa only [pow_one] using
    (dist_asymptoticConeRayProjection_lt_of_annulusConeRelation hcomparison s η hk hr).le

/-- Evaluation of ray representatives covers every point of the
closed cone annulus, with no error in radius. -/
theorem exists_annulusConeRelation (hcomparison : RayComparison p)
    {L τ a b : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (z : asymptoticConeClosedAnnulus hcomparison a b) :
    ∃ x : RescaledClosedAnnulus p L hL a b,
      annulusConeRelation hcomparison L τ x.val (z : AsymptoticCone p hcomparison) := by
  obtain ⟨⟨r, γ⟩, hprojection⟩ := surjective_asymptoticConeRayProjection hcomparison z.val
  have hradius : asymptoticConeRadius hcomparison z.val = r := by
    rw [← hprojection, asymptoticConeRadius_rayProjection]
  have hx : rayExtension γ ((r : ℝ) * L) ∈ rescaledClosedAnnulus p L a b := by
    simpa only [mem_rescaledClosedAnnulus, mem_asymptoticConeClosedAnnulus,
      dist_rayExtension_base_mul_div γ r hL, hradius] using z.property
  exact ⟨⟨rayExtension γ ((r : ℝ) * L), hx⟩,
    hprojection ▸ annulusConeRelation_rayExtension hcomparison hL hτ r γ⟩

private theorem annulusConeRelation_distortion
    (hcomparison : RayComparison p) {L τ δ b : ℝ} (hL : 0 < L)
    (hlimit : ∀ r s : ℝ≥0, r ≤ b.toNNReal → s ≤ b.toNNReal →
      ∀ γ η : basedMinimizingRays p,
        |dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L -
          dist (asymptoticConeRayProjection hcomparison (r, γ))
            (asymptoticConeRayProjection hcomparison (s, η))| < δ)
    {x y : X} {z w : AsymptoticCone p hcomparison}
    (hxbound : dist p x / L ≤ b) (hybound : dist p y / L ≤ b)
    (hx : annulusConeRelation hcomparison L τ x z)
    (hy : annulusConeRelation hcomparison L τ y w) :
    |dist x y / L - dist z w| < 2 * τ + δ := by
  obtain ⟨γ, hγ, hx⟩ := (annulusConeRelation_iff hcomparison).mp hx
  obtain ⟨η, hη, hy⟩ := (annulusConeRelation_iff hcomparison).mp hy
  have htime (q : X) : ((dist p q / L).toNNReal : ℝ) * L = dist p q := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le), div_mul_cancel₀ _ hL.ne']
  have herror := hlimit (dist p x / L).toNNReal (dist p y / L).toNNReal
    (Real.toNNReal_mono hxbound) (Real.toNNReal_mono hybound) γ η
  simp only [htime, hγ, hη] at herror
  have hsource : |dist x y / L - dist (rayExtension γ (dist p x)) (rayExtension η (dist p y)) / L| ≤
      dist x (rayExtension γ (dist p x)) / L + dist y (rayExtension η (dist p y)) / L := by
    rw [← sub_div, abs_div, abs_of_pos hL, ← add_div]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.dist_eq] using
        dist_dist_dist_le x y (rayExtension γ (dist p x)) (rayExtension η (dist p y))) hL.le
  calc
    _ ≤ |dist x y / L - dist (rayExtension γ (dist p x)) (rayExtension η (dist p y)) / L| +
        |dist (rayExtension γ (dist p x)) (rayExtension η (dist p y)) / L - dist z w| :=
      abs_sub_le _ _ _
    _ ≤ (dist x (rayExtension γ (dist p x)) / L + dist y (rayExtension η (dist p y)) / L) +
        |dist (rayExtension γ (dist p x)) (rayExtension η (dist p y)) / L - dist z w| :=
      add_le_add hsource le_rfl
    _ < _ := by linarith

/-- All sufficiently distant points are approximated by based ray evaluations at their own
radius, with error small compared with their distance from the basepoint. -/
def HasAsymptoticRayCoverage (p : X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : X, R ≤ dist p x →
    ∃ γ : basedMinimizingRays p, dist x (rayExtension γ (dist p x)) < ε * dist p x

/-- Ray coverage is equivalent to the relative distance bound at sufficiently large radii. -/
theorem hasAsymptoticRayCoverage_iff :
    HasAsymptoticRayCoverage p ↔
      ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : X, R ≤ dist p x →
        ∃ γ : basedMinimizingRays p, dist x (rayExtension γ (dist p x)) < ε * dist p x :=
  Iff.rfl

/-- The radius-preserving ray relation on the two annulus subtypes. -/
def asymptoticConeAnnulusCorrespondence (hcomparison : RayComparison p)
    {L : ℝ} (hL : 0 < L) (τ a b : ℝ) :
    Set (RescaledClosedAnnulus p L hL a b × asymptoticConeClosedAnnulus hcomparison a b) :=
  {xy | annulusConeRelation hcomparison L τ xy.1.val xy.2.val}

/-- Correspondence membership is the ray relation on the underlying annulus points. -/
@[simp] theorem mem_asymptoticConeAnnulusCorrespondence (hcomparison : RayComparison p)
    {L τ a b : ℝ} {hL : 0 < L}
    {xy : RescaledClosedAnnulus p L hL a b × asymptoticConeClosedAnnulus hcomparison a b} :
    xy ∈ asymptoticConeAnnulusCorrespondence hcomparison hL τ a b ↔
      annulusConeRelation hcomparison L τ xy.1.val xy.2.val :=
  Iff.rfl

/-- For a prescribed positive tolerance, ray coverage supplies a scale threshold beyond which
every point of the rescaled annulus has a related cone point of the same radius. The inner
radius must be positive or a based minimizing ray must exist. -/
theorem exists_largeScale_annulusConeRelation (hcomparison : RayComparison p)
    (hcoverage : HasAsymptoticRayCoverage p) {a b τ : ℝ}
    (ha : 0 < a ∨ Nonempty (basedMinimizingRays p)) (hτ : 0 < τ) :
    ∃ (L₀ : ℝ) (h₀ : 0 < L₀), ∀ L (hL : L₀ ≤ L)
      (x : RescaledClosedAnnulus p L (h₀.trans_le hL) a b),
      ∃ z : asymptoticConeClosedAnnulus hcomparison a b,
        annulusConeRelation hcomparison L τ x.val z.val := by
  let B := max b 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right b 1)
  obtain ⟨C, hC, hcov⟩ := hasAsymptoticRayCoverage_iff.mp hcoverage (τ / B) (div_pos hτ hB)
  let d := if 0 < a then a else τ / 4
  have hd : 0 < d := by
    dsimp only [d]
    split <;> positivity
  refine ⟨C / d, div_pos hC hd, ?_⟩
  intro L hL x
  have hLpos := (div_pos hC hd).trans_le hL
  have hx := mem_rescaledClosedAnnulus.mp x.property
  have hclose : ∃ γ : basedMinimizingRays p,
      dist x.val (rayExtension γ (dist p x.val)) / L < τ := by
    by_cases hfar : d ≤ dist p x.val / L
    · have hCdist : C ≤ dist p x.val := calc
        C ≤ L * d := (div_le_iff₀ hd).mp hL
        _ = d * L := mul_comm L d
        _ ≤ dist p x.val := (le_div_iff₀ hLpos).mp hfar
      obtain ⟨γ, hγ⟩ := hcov x.val hCdist
      refine ⟨γ, ?_⟩
      calc
        _ < (τ / B) * dist p x.val / L := div_lt_div_of_pos_right hγ hLpos
        _ = (τ / B) * (dist p x.val / L) := mul_div_assoc _ _ _
        _ ≤ (τ / B) * B := mul_le_mul_of_nonneg_left
          (hx.2.trans (le_max_left b 1)) (div_nonneg hτ.le hB.le)
        _ = τ := div_mul_cancel₀ _ hB.ne'
    · have hapos : ¬ 0 < a := fun h ↦ hfar (by simpa only [d, ite_eq_left h] using hx.1)
      obtain ⟨γ⟩ := ha.resolve_left hapos
      have hdist : dist x.val (rayExtension γ (dist p x.val)) ≤ 2 * dist p x.val := by
        simpa only [dist_comm x.val p, dist_rayExtension_base γ dist_nonneg, two_mul] using
          dist_triangle x.val p (rayExtension γ (dist p x.val))
      have hsmall : dist p x.val / L < τ / 4 := by
        simpa only [d, ite_eq_right hapos] using lt_of_not_ge hfar
      refine ⟨γ, (div_le_div_of_nonneg_right hdist hLpos.le).trans_lt ?_⟩
      rw [mul_div_assoc]
      linarith
  obtain ⟨γ, hγ⟩ := hclose
  have hrel : annulusConeRelation hcomparison L τ x.val
      (asymptoticConeRayProjection hcomparison ((dist p x.val / L).toNNReal, γ)) :=
    (annulusConeRelation_iff hcomparison).mpr ⟨γ, rfl, hγ⟩
  refine ⟨⟨_, ?_⟩, hrel⟩
  simpa only [mem_asymptoticConeClosedAnnulus,
    annulusConeRelation_radius hcomparison hLpos.le hrel] using hx

private theorem distortion_asymptoticConeAnnulusCorrespondence_le (hcomparison : RayComparison p)
    {L ε a b : ℝ} (hL : 0 < L)
    (hlimit : ∀ r s : ℝ≥0, r ≤ b.toNNReal → s ≤ b.toNNReal →
      ∀ γ η : basedMinimizingRays p,
        |dist (rayExtension γ (r * L)) (rayExtension η (s * L)) / L -
          dist (asymptoticConeRayProjection hcomparison (r, γ))
            (asymptoticConeRayProjection hcomparison (s, η))| < ε / 2) :
    distortion (asymptoticConeAnnulusCorrespondence hcomparison hL (ε / 4) a b) ≤
      ENNReal.ofReal ε := by
  apply distortion_le_iff.mpr
  intro u hu v hv
  have herr := annulusConeRelation_distortion hcomparison hL hlimit
    (mem_rescaledClosedAnnulus.mp u.1.property).2
    (mem_rescaledClosedAnnulus.mp v.1.property).2
    ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hu)
    ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hv)
  rw [dist_rescaledClosedAnnulus]
  exact ENNReal.ofReal_le_ofReal (herr.le.trans_eq (by ring))

/-- Compactness of the based ray space and uniform relative ray coverage give
radius-preserving correspondences of arbitrarily small distortion at sufficiently large
scales, provided the inner radius is positive or a based ray exists.

For closed balls, use `(a := 0)` and `Or.inr inferInstance` with a nonempty based ray space.
The two carrier equalities are `rescaledClosedAnnulus_zero_eq_closedBall` and
`asymptoticConeClosedAnnulus_zero_eq_closedBall`. -/
theorem exists_asymptoticConeAnnulusCorrespondence
    [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p)
    (hcoverage : HasAsymptoticRayCoverage p) {a b ε : ℝ}
    (ha : 0 < a ∨ Nonempty (basedMinimizingRays p)) (hε : 0 < ε) :
    ∃ (L₀ : ℝ) (h₀ : 0 < L₀), ∀ L (hL : L₀ ≤ L),
      let C := asymptoticConeAnnulusCorrespondence hcomparison (h₀.trans_le hL) (ε / 4) a b
      IsCorrespondence C ∧
      (∀ u ∈ C,
        (asymptoticConeRadius hcomparison u.2.val : ℝ) = dist p u.1.val / L) ∧
      distortion C ≤ ENNReal.ofReal ε := by
  have hτ : 0 < ε / 4 := by positivity
  obtain ⟨U, hU, hcov⟩ := exists_largeScale_annulusConeRelation
    hcomparison hcoverage (b := b) ha hτ
  obtain ⟨T, hT, hdist⟩ := exists_uniform_dist_asymptoticConeRayProjection_bound
    hcomparison b.toNNReal (ε := ε / 2) (half_pos hε)
  refine ⟨max U T, hT.trans_le (le_max_right _ _), ?_⟩
  intro L hL
  have hTL : T ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := hT.trans_le hTL
  refine ⟨isCorrespondence_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := hcov L ((le_max_left _ _).trans hL) x
    exact ⟨z, (mem_asymptoticConeAnnulusCorrespondence hcomparison).mpr hz⟩
  · intro z
    obtain ⟨x, hx⟩ := exists_annulusConeRelation hcomparison hLpos hτ z
    exact ⟨x, (mem_asymptoticConeAnnulusCorrespondence hcomparison).mpr hx⟩
  · intro u hu
    exact annulusConeRelation_radius hcomparison hLpos.le
      ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hu)
  · apply distortion_asymptoticConeAnnulusCorrespondence_le hcomparison hLpos
    intro r s hr hs γ η
    obtain ⟨hnonneg, hlt⟩ := hdist L hTL r s hr hs γ η
    rwa [abs_of_nonneg hnonneg]

end TauCeti

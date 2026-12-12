/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.UniformDistance
public import TauCeti.Topology.MetricSpace.Annulus
public import TauCeti.Topology.MetricSpace.GromovHausdorff.Correspondence

/-!
# Rescaled annuli and radial annuli in the asymptotic cone

When rays approximate points uniformly at large scale, the uniform limit of the
rescaled ray distances gives correspondences with small distortion on closed radial annuli.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2, Case 2, and Appendix G.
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

/-- Every closed radial annulus is compact. Negative upper bounds and reversed bounds
give an empty annulus. A negative lower bound imposes no restriction on the radius. -/
theorem isCompact_asymptoticConeClosedAnnulus [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p) (a b : ℝ) :
    IsCompact (asymptoticConeClosedAnnulus hcomparison a b) := by
  apply (isCompact_asymptoticConeRadius_sublevel hcomparison b.toNNReal).of_isClosed_subset
  · exact isClosed_Icc.preimage
      (continuous_subtypeVal.comp (lipschitzWith_asymptoticConeRadius hcomparison).continuous)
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
    {L τ : ℝ} (hL : 0 < L) {x : X} {z : AsymptoticCone p hcomparison}
    (h : annulusConeRelation hcomparison L τ x z) :
    (asymptoticConeRadius hcomparison z : ℝ) = dist p x / L := by
  obtain ⟨γ, rfl, _⟩ := (annulusConeRelation_iff hcomparison).mp h
  rw [asymptoticConeRadius_rayProjection]
  exact Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le)

/-- The limit of normalized source radii is the radius of the limit cone point. -/
theorem tendsto_normalized_radius_of_annulusConeRelation (hcomparison : RayComparison p)
    {ι : Type*} {l : Filter ι} {L τ : ι → ℝ} {x : ι → X}
    {z : ι → AsymptoticCone p hcomparison} {z₀ : AsymptoticCone p hcomparison}
    (hL : ∀ᶠ k in l, 0 < L k)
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

/-- The approximation error at a point on a ray bounds the cone distance to that
ray's unit point. -/
theorem dist_asymptoticConeRayProjection_one_lt_of_annulusConeRelation
    (hcomparison : RayComparison p)
    (η : basedMinimizingRays p) {L τ : ℝ} (hL : 0 < L) {z : AsymptoticCone p hcomparison}
    (hrel : annulusConeRelation hcomparison L τ (rayExtension η L) z) :
    dist z (asymptoticConeRayProjection hcomparison (1, η)) < τ := by
  have hradial : dist p (rayExtension η L) = L := dist_rayExtension_base η hL.le
  obtain ⟨γ, hγ, hnear⟩ := (annulusConeRelation_iff hcomparison).mp hrel
  rw [hradial, div_self hL.ne', Real.toNNReal_one] at hγ
  rw [hradial] at hnear
  rw [← hγ]
  have hbound := dist_asymptoticConeRayProjection_le hcomparison γ η 1 1 hL
  simp only [NNReal.coe_one, one_mul] at hbound
  exact hbound.trans_lt (by simpa only [dist_comm] using hnear)

/-- Cone images of centers on a prescribed ray approach its unit point as the
annular approximation error tends to zero. -/
theorem tendsto_asymptoticConeRayProjection_one_of_annulusConeRelation
    (hcomparison : RayComparison p)
    (η : basedMinimizingRays p) {ι : Type*} {l : Filter ι} {L τ : ι → ℝ}
    {z : ι → AsymptoticCone p hcomparison}
    (hL : ∀ᶠ k in l, 0 < L k) (hτ : Tendsto τ l (𝓝 0))
    (hrel : ∀ᶠ k in l,
      annulusConeRelation hcomparison (L k) (τ k) (rayExtension η (L k)) (z k)) :
    Tendsto z l (𝓝 (asymptoticConeRayProjection hcomparison (1, η))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL, hrel, hτ.eventually_lt_const hε] with k hk hr hsmall
  exact (dist_asymptoticConeRayProjection_one_lt_of_annulusConeRelation hcomparison η hk hr).trans
    hsmall

/-- Evaluation of ray representatives covers every point of the
closed cone annulus, with no error in radius. -/
theorem exists_annulusConeRelation (hcomparison : RayComparison p)
    {L τ a b : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (z : asymptoticConeClosedAnnulus hcomparison a b) :
    ∃ x : RescaledClosedAnnulus p L hL a b,
      annulusConeRelation hcomparison L τ x.val (z : AsymptoticCone p hcomparison) := by
  obtain ⟨v, hv⟩ := surjective_asymptoticConeProjection hcomparison z.val
  obtain ⟨γ, hγ⟩ := surjective_asymptoticLinkProjection hcomparison v.2
  have hprojection : asymptoticConeRayProjection hcomparison (v.1, γ) = z.val := by
    simp only [asymptoticConeRayProjection_def]
    rw [hγ]
    exact hv
  have hradius : asymptoticConeRadius hcomparison z.val = v.1 := by
    rw [← hv, asymptoticConeRadius_projection]
  have hdist := dist_rayExtension_base γ (mul_nonneg v.1.coe_nonneg hL.le)
  have hratio : dist p (rayExtension γ ((v.1 : ℝ) * L)) / L = (v.1 : ℝ) := by
    rw [hdist, mul_div_cancel_right₀ _ hL.ne']
  have hx : rayExtension γ ((v.1 : ℝ) * L) ∈ rescaledClosedAnnulus p L a b := by
    simpa only [mem_rescaledClosedAnnulus, mem_asymptoticConeClosedAnnulus, hratio, hradius]
      using z.property
  refine ⟨⟨rayExtension γ ((v.1 : ℝ) * L), hx⟩,
    (annulusConeRelation_iff hcomparison).mpr ⟨γ, ?_, ?_⟩⟩
  · rw [hratio, Real.toNNReal_coe]
    exact hprojection
  · rw [hdist, dist_self, zero_div]
    exact hτ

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

private theorem exists_annulusConeRelation_of_coverage (hcomparison : RayComparison p)
    {L τ a b C : ℝ} (hL : 0 < L) (hτ : 0 < τ) (ha : 0 < a) (hb : 0 < b)
    (hC : C / a ≤ L)
    (hcov : ∀ x : X, C ≤ dist p x → ∃ γ : basedMinimizingRays p,
      dist x (rayExtension γ (dist p x)) < (τ / b) * dist p x)
    (x : RescaledClosedAnnulus p L hL a b) :
    ∃ z : asymptoticConeClosedAnnulus hcomparison a b,
      annulusConeRelation hcomparison L τ x.val z.val := by
  have hx := mem_rescaledClosedAnnulus.mp x.property
  have hCdist : C ≤ dist p x.val := calc
    C ≤ L * a := (div_le_iff₀ ha).mp hC
    _ = a * L := mul_comm _ _
    _ ≤ dist p x.val := (le_div_iff₀ hL).mp hx.1
  obtain ⟨γ, hγ⟩ := hcov x.val hCdist
  have hrel : annulusConeRelation hcomparison L τ x.val
      (asymptoticConeRayProjection hcomparison ((dist p x.val / L).toNNReal, γ)) := by
    refine (annulusConeRelation_iff hcomparison).mpr ⟨γ, rfl, ?_⟩
    calc
      dist x.val (rayExtension γ (dist p x.val)) / L <
          (τ / b) * dist p x.val / L := div_lt_div_of_pos_right hγ hL
      _ = (τ / b) * (dist p x.val / L) := mul_div_assoc _ _ _
      _ ≤ (τ / b) * b := mul_le_mul_of_nonneg_left hx.2 (div_nonneg hτ.le hb.le)
      _ = τ := div_mul_cancel₀ _ hb.ne'
  refine ⟨⟨_, ?_⟩, hrel⟩
  simpa only [mem_asymptoticConeClosedAnnulus,
    annulusConeRelation_radius hcomparison hL hrel] using hx

/-- Under uniform relative ray coverage, every positive inner radius gives correspondences
between large rescaled source annuli and the corresponding cone annulus. The correspondences
preserve the radius exactly, and their pairwise distance errors tend uniformly to zero. -/
theorem exists_asymptoticConeAnnulusCorrespondence [CompactSpace (basedMinimizingRays p)]
    (hcomparison : RayComparison p)
    (hcoverage : HasAsymptoticRayCoverage p) {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ (L₀ : ℝ) (h₀ : 0 < L₀), ∀ L (hL : L₀ ≤ L),
      let C := asymptoticConeAnnulusCorrespondence hcomparison (h₀.trans_le hL) (ε / 4) a b
      IsCorrespondence C ∧
      (∀ u ∈ C,
        (asymptoticConeRadius hcomparison u.2.val : ℝ) = dist p u.1.val / L) ∧
      distortion C ≤ ENNReal.ofReal ε := by
  have hb : 0 < b := ha.trans_le hab
  have hτ : 0 < ε / 4 := by positivity
  obtain ⟨C, _, hcov⟩ := hasAsymptoticRayCoverage_iff.mp hcoverage (ε / 4 / b) (div_pos hτ hb)
  obtain ⟨T, hT, hdist⟩ := exists_uniform_dist_asymptoticConeRayProjection_bound
    hcomparison b.toNNReal (ε := ε / 2) (half_pos hε)
  refine ⟨max (C / a) T, hT.trans_le (le_max_right _ _), ?_⟩
  intro L hL
  have hTL : T ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := hT.trans_le hTL
  refine ⟨isCorrespondence_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := exists_annulusConeRelation_of_coverage hcomparison hLpos hτ ha hb
      ((le_max_left _ _).trans hL) hcov x
    exact ⟨z, (mem_asymptoticConeAnnulusCorrespondence hcomparison).mpr hz⟩
  · intro z
    obtain ⟨x, hx⟩ := exists_annulusConeRelation hcomparison hLpos hτ z
    exact ⟨x, (mem_asymptoticConeAnnulusCorrespondence hcomparison).mpr hx⟩
  · intro u hu
    exact annulusConeRelation_radius hcomparison hLpos
      ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hu)
  · apply distortion_le_iff.mpr
    intro u hu v hv
    have herr := annulusConeRelation_distortion hcomparison hLpos
      (fun r s hr hs γ η => by
        obtain ⟨hnonneg, hlt⟩ := hdist L hTL r s hr hs γ η
        rwa [abs_of_nonneg hnonneg])
      (mem_rescaledClosedAnnulus.mp u.1.property).2
      (mem_rescaledClosedAnnulus.mp v.1.property).2
      ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hu)
      ((mem_asymptoticConeAnnulusCorrespondence hcomparison).mp hv)
    rw [dist_rescaledClosedAnnulus]
    apply ENNReal.ofReal_le_ofReal
    refine herr.le.trans_eq ?_
    ring

end TauCeti

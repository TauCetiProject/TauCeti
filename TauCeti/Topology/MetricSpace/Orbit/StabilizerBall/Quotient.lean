/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
public import TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Basic

/-!
# Stabilizer quotients of small metric balls

For an isometric action of `G` on `X`, the stabilizer of `x` preserves the actual ball about
`x`. Its orbit quotient maps canonically onto the same-radius ball in the global orbit space.
If the orbit of `x` is discrete, this map is an isometric equivalence for every sufficiently
small radius. In particular this holds for every finite group acting on a metric space, without
any freeness, faithfulness, local compactness, or topology on the group.
If the stabilizer of the center is trivial, the orbit projection itself is isometric on a
small ball (`exists_isometry_domRestrict_ball_quotientMk_of_isDiscrete`).

The two-point estimate uses a ball of radius `4 * r` isolating `x` in its orbit. For points
`u, v` in the radius-`r` ball, an element with `dist u (g • v) < 2 * r` fixes `x`, by the
triangle inequality. Every other element gives at least `2 * r`, whereas the identity gives
less than `2 * r`. Thus the infima defining the two orbit distances agree. Surjectivity uses
the native image formula `MulAction.orbitRel.Quotient.ball_mk`.

## References

The stabilizer-invariance and restricted-orbit ideas are adapted from
[`exists_originalModuli_stabilizer_ball`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L74),
[`mappingClass_stabilizer_mapsTo_ball`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L118),
and [`isOpenQuotientMap_originalModuli_ball_image`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalModuliStabilizerBall.lean#L133)
in `shuxuezhuyi/lean-low-dimensional-topology`, released under the
[Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
The metric two-point comparison here is independent of the reference's surface and
quasiconformal constructions.
-/

public section

noncomputable section

open Metric Set

universe u v

namespace MulAction

variable (G : Type u) {X : Type v} [Group G] [PseudoMetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- The image of the stabilizer-ball orbit map is the same-radius global quotient ball. -/
@[simp]
theorem range_orbitRelQuotientMap_stabilizerBall (x : X) (r : ℝ) :
    Set.range (stabilizerBall G x r).orbitRelQuotientMap =
      ball (Quotient.mk (orbitRel G X) x) r := by
  rw [SubMulAction.range_orbitRelQuotientMap, coe_stabilizerBall, orbitRel.Quotient.ball_mk]

/-- The canonical map from the stabilizer quotient of an open ball to the same-radius ball in
the global orbit quotient. -/
def stabilizerBallQuotientMap (x : X) (r : ℝ) :
    orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r) →
      ball (Quotient.mk (orbitRel G X) x) r :=
  Set.codRestrict (stabilizerBall G x r).orbitRelQuotientMap _ fun q ↦
    range_orbitRelQuotientMap_stabilizerBall G x r ▸ mem_range_self q

/-- On representatives, the canonical ball-quotient map is the global orbit projection. -/
@[simp]
theorem stabilizerBallQuotientMap_mk (x : X) (r : ℝ) (y : stabilizerBall G x r) :
    (stabilizerBallQuotientMap G x r (Quotient.mk _ y) : orbitRel.Quotient G X) =
      Quotient.mk _ (y : X) := by
  simp [stabilizerBallQuotientMap]

/-- The canonical ball-quotient map is surjective for every radius. -/
theorem stabilizerBallQuotientMap_surjective (x : X) (r : ℝ) :
    Function.Surjective (stabilizerBallQuotientMap G x r) :=
  (Set.surjective_codRestrict _).2 (range_orbitRelQuotientMap_stabilizerBall G x r)

variable {G} {x : X} {r : ℝ}

private theorem mem_stabilizer_of_dist_lt
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x)
    (u v : stabilizerBall G x r) (g : G) (hg : dist (u : X) (g • (v : X)) < 2 * r) :
    g ∈ stabilizer G x := by
  apply hsep
  have hu := (mem_stabilizerBall G x r).mp u.property
  have hv := (mem_stabilizerBall G x r).mp v.property
  have h := dist_triangle4 x (u : X) (g • (v : X)) (g • x)
  rw [dist_smul, dist_comm x (u : X)] at h
  exact lt_of_le_of_lt h (by linarith)

/-- If every element moving the center less than `4 * r` fixes it, the canonical ball-quotient
map preserves all distances. -/
theorem isometry_stabilizerBallQuotientMap
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x) :
    Isometry (stabilizerBallQuotientMap G x r) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  induction p, q using Quotient.inductionOn₂ with | h u v => ?_
  simp only [Subtype.dist_eq, stabilizerBallQuotientMap_mk, orbitRel.Quotient.dist_mk_mk,
    SubMulAction.val_smul, Subgroup.smul_def]
  have hbounded : BddBelow (Set.range fun g : G ↦ dist (u : X) (g • (v : X))) :=
    ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have hbounded' :
      BddBelow (Set.range fun g : stabilizer G x ↦ dist (u : X) ((g : G) • (v : X))) :=
    hbounded.mono (Set.range_comp_subset_range (fun g : stabilizer G x ↦ (g : G))
      (fun g : G ↦ dist (u : X) (g • (v : X))))
  apply le_antisymm
  · exact le_ciInf fun g ↦ ciInf_le hbounded (g : G)
  · refine le_ciInf fun g ↦ ?_
    by_cases hg : dist (u : X) (g • (v : X)) < 2 * r
    · exact ciInf_le hbounded' ⟨g, mem_stabilizer_of_dist_lt hsep u v g hg⟩
    · have huv : dist (u : X) (v : X) < 2 * r := by
        have h := dist_triangle (u : X) x (v : X)
        rw [dist_comm x (v : X)] at h
        exact lt_of_le_of_lt h (by linarith [(mem_stabilizerBall G x r).mp u.property,
          (mem_stabilizerBall G x r).mp v.property])
      refine (ciInf_le hbounded' 1).trans ?_
      simpa only [Subgroup.coe_one, one_smul] using huv.le.trans (le_of_not_gt hg)

private theorem stabilizerBallQuotientMap_bijective
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x) :
    Function.Bijective (stabilizerBallQuotientMap G x r) :=
  ⟨(Set.injective_codRestrict _).2 <|
      (stabilizerBall G x r).orbitRelQuotientMap_injective (fun g y hy hgy ↦ by
        have hr : 0 < r := dist_nonneg.trans_lt ((mem_stabilizerBall G x r).mp hy)
        exact mem_stabilizer_of_dist_lt hsep ⟨g • y, hgy⟩ ⟨y, hy⟩ g (by
          simpa only [dist_self] using (mul_pos (by norm_num : (0 : ℝ) < 2) hr))),
    stabilizerBallQuotientMap_surjective G x r⟩

/-- If every element moving the center less than `4 * r` fixes it, the stabilizer quotient of
the actual open ball is isometrically equivalent to the global quotient ball. -/
def stabilizerBallQuotientIsometryEquiv
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x) :
    orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r) ≃ᵢ
      ball (Quotient.mk (orbitRel G X) x) r where
  toEquiv := Equiv.ofBijective (stabilizerBallQuotientMap G x r)
    (stabilizerBallQuotientMap_bijective hsep)
  isometry_toFun := isometry_stabilizerBallQuotientMap hsep

/-- The small-ball isometric equivalence is the canonical ball-quotient map. -/
@[simp]
theorem stabilizerBallQuotientIsometryEquiv_apply
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x)
    (q : orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r)) :
    stabilizerBallQuotientIsometryEquiv hsep q = stabilizerBallQuotientMap G x r q := by
  unfold stabilizerBallQuotientIsometryEquiv
  exact congrFun (Equiv.coe_ofBijective _ (stabilizerBallQuotientMap_bijective hsep)) q

/-- On a projected ball representative, the inverse small-ball equivalence returns its
stabilizer orbit. -/
@[simp]
theorem stabilizerBallQuotientIsometryEquiv_symm_apply_mk
    (hsep : ∀ g : G, dist x (g • x) < 4 * r → g ∈ stabilizer G x)
    (y : X) (hy : y ∈ stabilizerBall G x r) :
    (stabilizerBallQuotientIsometryEquiv hsep).symm
        ⟨Quotient.mk _ y, by
          rw [orbitRel.Quotient.ball_mk, ← coe_stabilizerBall G x r]
          exact mem_image_of_mem _ hy⟩ =
      Quotient.mk _ (⟨y, hy⟩ : stabilizerBall G x r) := by
  apply (stabilizerBallQuotientIsometryEquiv hsep).injective
  rw [IsometryEquiv.apply_symm_apply, stabilizerBallQuotientIsometryEquiv_apply]
  exact Subtype.ext (stabilizerBallQuotientMap_mk G x r ⟨y, hy⟩).symm

variable (G)

/-- A discrete orbit has a uniform positive threshold below which the actual stabilizer-ball
quotient is canonically isometrically equivalent to the global orbit-quotient ball. -/
theorem exists_stabilizerBallQuotientIsometryEquiv_of_isDiscrete (x : X)
    (hx : IsDiscrete (orbit G x)) :
    ∃ ε > 0, ∀ r < ε,
      ∃ e : orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r) ≃ᵢ
          ball (Quotient.mk (orbitRel G X) x) r,
        ∀ q, e q = stabilizerBallQuotientMap G x r q := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete hx (mem_orbit_self x)
  refine ⟨δ / 4, div_pos hδ (by norm_num), fun r hr ↦ ?_⟩
  have hsep (g : G) (hg : dist x (g • x) < 4 * r) : g ∈ stabilizer G x := by
    apply mem_stabilizer_iff.mpr
    apply mem_singleton_iff.mp
    rw [← hball]
    exact ⟨mem_ball.mpr (by rw [dist_comm]; linarith), mem_orbit x g⟩
  exact ⟨stabilizerBallQuotientIsometryEquiv hsep,
    stabilizerBallQuotientIsometryEquiv_apply hsep⟩

/-- At a point with discrete orbit and trivial stabilizer, the orbit projection is an
isometry on some open ball of positive radius about the point. -/
theorem exists_isometry_domRestrict_ball_quotientMk_of_isDiscrete (x : X)
    (hx : IsDiscrete (orbit G x)) (hfree : stabilizer G x = ⊥) :
    ∃ r > 0, Isometry ((ball x r).domRestrict (Quotient.mk (orbitRel G X))) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_stabilizerBallQuotientIsometryEquiv_of_isDiscrete G x hx
  let r := ε / 2
  obtain ⟨e, he⟩ := hsmall r (half_lt_self hε)
  have hstab (a : stabilizer G x) : a = 1 := by
    apply Subtype.ext
    exact (Subgroup.eq_bot_iff_forall _).mp hfree _ a.property
  let mk (y : ball x r) : orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r) :=
    ⟦⟨y, (mem_stabilizerBall G x r).mpr (mem_ball.mp y.property)⟩⟧
  have hmk : Isometry mk := Isometry.of_dist_eq fun y z ↦ by
    simp only [mk, orbitRel.Quotient.dist_mk_mk, hstab, one_smul, ciInf_const, Subtype.dist_eq]
  refine ⟨r, half_pos hε, Isometry.of_dist_eq fun y z ↦ ?_⟩
  simpa only [Function.comp_apply, he, mk, stabilizerBallQuotientMap_mk, domRestrict_apply]
    using (isometry_subtypeVal.comp (e.isometry.comp hmk)).dist_eq y z

end MulAction

namespace MulAction

variable (G : Type u) {X : Type v} [Group G] [Finite G] [MetricSpace X] [MulAction G X]
  [IsIsometricSMul G X]

/-- For a finite isometric group action, every center has a uniform positive threshold below
which its actual open balls modulo the full stabilizer are canonically isometrically equivalent
to the same-radius global orbit-quotient balls. -/
theorem exists_stabilizerBallQuotientIsometryEquiv (x : X) :
    ∃ ε > 0, ∀ r < ε,
      ∃ e : orbitRel.Quotient (stabilizer G x) (stabilizerBall G x r) ≃ᵢ
          ball (Quotient.mk (orbitRel G X) x) r,
        ∀ q, e q = stabilizerBallQuotientMap G x r q :=
  exists_stabilizerBallQuotientIsometryEquiv_of_isDiscrete G x
    (Finite.finite_mulAction_orbit x).isDiscrete

end MulAction

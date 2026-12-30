/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Circle.Degree.Disc
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# The Riemann sphere as a union of two closed discs

The one-point compactification `OnePoint ℂ`, the Riemann sphere `S²`, is the union of the closed
unit disc `D₀` about `0` (`OnePoint.discZero`) and the closed unit disc `D∞` about `∞`, in the
reciprocal coordinate (`OnePoint.discInfty`). They meet in the unit circle, where the point `ζ` of
the boundary of `D₀` is the point `ζ⁻¹` of the boundary of `D∞`
(`OnePoint.discZero_eq_discInfty_iff`).

So `S²` is the pushout of the two discs along the circle (`OnePoint.isPushout_disc`). The same holds
after taking the product with an arbitrary space `X` (`OnePoint.isPushout_prod_disc`): the square
consists of closed embeddings, so no local compactness is needed.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, for the decomposition of a sphere into two discs,
  and §2.1 for `S²` as the Riemann sphere.
-/

public section

open CategoryTheory Metric Set Topology

universe u

namespace OnePoint

open TauCeti

/-- The closed unit disc `D₀ = {|z| ≤ 1}` about `0` in the Riemann sphere, in the coordinate `z`. -/
noncomputable def discZero : C(closedBall (0 : ℂ) 1, OnePoint ℂ) :=
  ⟨fun z ↦ (z : ℂ), continuous_coe.comp continuous_subtypeVal⟩

@[simp] theorem discZero_apply (z : closedBall (0 : ℂ) 1) : discZero z = ((z : ℂ) : OnePoint ℂ) :=
  (rfl)

/-- The closed unit disc `D∞ = {|z| ≥ 1} ∪ {∞}` about `∞` in the Riemann sphere, in the reciprocal
coordinate `w = z⁻¹`. -/
noncomputable def discInfty : C(closedBall (0 : ℂ) 1, OnePoint ℂ) :=
  ⟨fun w ↦ invChart.symm (w : ℂ),
    (invChart.continuousOn_symm.comp_continuous continuous_subtypeVal fun _ ↦ by simp)⟩

/-- The parametrization of the disc about `∞` is the inverse of the chart at `∞`. It is not a `simp`
lemma, so that `discInfty` is evaluated by `OnePoint.discInfty_of_eq_zero` and
`OnePoint.discInfty_of_ne_zero`. -/
theorem discInfty_apply (w : closedBall (0 : ℂ) 1) : discInfty w = invChart.symm (w : ℂ) := (rfl)

@[simp] theorem discInfty_of_eq_zero {w : closedBall (0 : ℂ) 1} (hw : (w : ℂ) = 0) :
    discInfty w = ∞ := by
  rw [discInfty_apply, hw, invChart_symm_zero]

@[simp] theorem discInfty_of_ne_zero {w : closedBall (0 : ℂ) 1} (hw : (w : ℂ) ≠ 0) :
    discInfty w = (((w : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [discInfty_apply, invChart_symm_of_ne_zero hw]

theorem isClosedEmbedding_discZero : IsClosedEmbedding discZero :=
  discZero.continuous.isClosedEmbedding (coe_injective.comp Subtype.val_injective)

theorem isClosedEmbedding_discInfty : IsClosedEmbedding discInfty :=
  discInfty.continuous.isClosedEmbedding fun v w h ↦ Subtype.ext <|
    invChart.symm.injOn (by simp) (by simp) h

/-- The two discs cover the sphere. -/
theorem range_discZero_union_range_discInfty : range discZero ∪ range discInfty = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  induction x using OnePoint.rec with
  | infty => exact .inr ⟨⟨0, by simp⟩, by simp⟩
  | coe z =>
    rcases le_total ‖z‖ 1 with hz | hz
    · exact .inl ⟨⟨z, by simpa using hz⟩, rfl⟩
    · have hz₀ : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hz)
      refine .inr ⟨⟨z⁻¹, by simpa using inv_le_one_of_one_le₀ hz⟩, ?_⟩
      simp [hz₀]

/-- The two discs meet exactly along their boundary circles, where the point `ζ` of the boundary of
`D₀` is the point `ζ⁻¹` of the boundary of `D∞`. -/
theorem discZero_eq_discInfty_iff {z w : closedBall (0 : ℂ) 1} :
    discZero z = discInfty w ↔ ∃ ζ : Circle, circleToClosedBall zero_le_one ζ = z ∧
      circleToClosedBall zero_le_one ζ⁻¹ = w := by
  constructor
  · intro h
    have hw : (w : ℂ) ≠ 0 := fun hw ↦ by simp [hw] at h
    have hzw : (z : ℂ) = (w : ℂ)⁻¹ := by simpa [hw] using h
    have hz := mem_closedBall_zero_iff.1 z.property
    have hz' : ‖(z : ℂ)‖ = 1 := by
      refine le_antisymm hz ?_
      rw [hzw, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 hw)).2 (mem_closedBall_zero_iff.1 w.property)
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = z :=
      ⟨Circle.homeomorphSphere.symm ⟨z, mem_sphere_zero_iff_norm.2 hz'⟩,
        Circle.coe_homeomorphSphere_symm_apply _⟩
    exact ⟨ζ, Subtype.ext (by simp [hζ]), Subtype.ext (by simp [hζ, hzw])⟩
  · rintro ⟨ζ, rfl, rfl⟩
    simp

/-- **The sphere is glued from two discs.** The sphere `S²` is the pushout of `D₀` and `D∞` along
`S¹`, where the circle is the boundary of `D₀` by `ζ ↦ ζ` and the boundary of `D∞` by `ζ ↦ ζ⁻¹`. -/
theorem isPushout_disc :
    IsPushout
      (TopCat.ofHom (circleToClosedBall zero_le_one))
      (TopCat.ofHom ((circleToClosedBall zero_le_one).comp (Homeomorph.inv Circle).toContinuousMap))
      (TopCat.ofHom discZero) (TopCat.ofHom discInfty) :=
  .of_isClosedEmbedding_of_range_union_range
    (TopCat.hom_ext (ContinuousMap.ext fun ζ ↦ discZero_eq_discInfty_iff.2 ⟨ζ, rfl, rfl⟩))
    isClosedEmbedding_discZero isClosedEmbedding_discInfty range_discZero_union_range_discInfty
    fun _ _ h ↦ discZero_eq_discInfty_iff.1 h

/-- **The sphere is glued from two discs.** For every space `X`, the product `X × S²` is the pushout
of `X × D₀` and `X × D∞` along `X × S¹`, where the circle is the boundary of `D₀` by `ζ ↦ ζ` and the
boundary of `D∞` by `ζ ↦ ζ⁻¹`. -/
theorem isPushout_prod_disc (X : Type u) [TopologicalSpace X] :
    IsPushout
      (TopCat.ofHom ((ContinuousMap.id X).prodMap (circleToClosedBall zero_le_one)))
      (TopCat.ofHom ((ContinuousMap.id X).prodMap
        ((circleToClosedBall zero_le_one).comp (Homeomorph.inv Circle).toContinuousMap)))
      (TopCat.ofHom ((ContinuousMap.id X).prodMap discZero))
      (TopCat.ofHom ((ContinuousMap.id X).prodMap discInfty)) := by
  refine .of_isClosedEmbedding_of_range_union_range ?_
    (.prodMap .id isClosedEmbedding_discZero) (.prodMap .id isClosedEmbedding_discInfty) ?_ ?_
  · exact TopCat.hom_ext (ContinuousMap.ext fun p ↦
      Prod.ext rfl (discZero_eq_discInfty_iff.2 ⟨p.2, rfl, rfl⟩))
  · refine eq_univ_of_forall fun p ↦ ?_
    obtain ⟨z, hz⟩ | ⟨w, hw⟩ := range_discZero_union_range_discInfty.ge (mem_univ p.2)
    · exact .inl ⟨(p.1, z), Prod.ext rfl hz⟩
    · exact .inr ⟨(p.1, w), Prod.ext rfl hw⟩
  · rintro ⟨x, z⟩ ⟨y, w⟩ h
    have hxy : x = y := congrArg Prod.fst h
    obtain ⟨ζ, rfl, rfl⟩ := discZero_eq_discInfty_iff.1 (congrArg Prod.snd h)
    exact ⟨(x, ζ), rfl, Prod.ext hxy rfl⟩

end OnePoint

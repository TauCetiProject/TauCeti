/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import TauCeti.Topology.Covering.Pullback
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.Riemannian.Pullback
import TauCeti.Topology.VectorBundle.UnitSection

/-!
# The signed radial cover of a real line bundle

This file defines the signed radial map `sphereBundleRadialMap : S(E) × ℝ → E` of a bundle `E`
with fibrewise inner products, sending a unit vector `v` and a real number `t` to `t • v` in
the same fibre, and proves:

* `isCoveringMap_sphereBundleRadialMap`: for a real line bundle with a continuous fibre
  metric, the signed radial map is a covering map, including over the zero section;
* `natCard_sphereBundleRadialMap_preimage_singleton`: for a real line bundle, every vector has
  exactly two signed radial preimages; this uses only the fibre inner products, not continuity
  of the metric;
* `sphereBundleRadialMap_zero`: the zero slice maps onto the zero section;
* `sphereBundleRadialMap_neg_neg`: the map is invariant under simultaneous negation of the
  unit vector and the real coordinate.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3.
-/

public noncomputable section

open Bundle Function Module Set Topology

namespace TauCeti

section Radial
universe u v

variable {B : Type u} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type v) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The signed radial map sends a unit vector and a real coordinate to their product in the
same fibre. -/
@[expose] def sphereBundleRadialMap (p : sphereBundle F E × ℝ) : TotalSpace F E :=
  ⟨p.1.val.proj, p.2 • p.1.val.snd⟩

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The radial map preserves the base point and scales the unit vector by the real coordinate. -/
theorem sphereBundleRadialMap_apply (v : sphereBundle F E) (t : ℝ) :
    sphereBundleRadialMap F E (v, t) = ⟨v.val.proj, t • v.val.snd⟩ :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The radial map lies over the base point of the unit vector. -/
@[simp]
theorem sphereBundleRadialMap_proj (p : sphereBundle F E × ℝ) :
    (sphereBundleRadialMap F E p).proj = p.1.val.proj :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The fibre component of the radial map is the unit vector scaled by the real coordinate. -/
@[simp]
theorem sphereBundleRadialMap_snd (p : sphereBundle F E × ℝ) :
    (sphereBundleRadialMap F E p).snd = p.2 • p.1.val.snd :=
  (rfl)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The norm of a signed radial vector is the absolute value of its real coordinate. -/
theorem norm_sphereBundleRadialMap (v : sphereBundle F E) (t : ℝ) :
    ‖(sphereBundleRadialMap F E (v, t)).snd‖ = |t| :=
  (norm_smul t v.val.snd).trans <| by
    rw [mem_sphereBundle.1 v.property, mul_one, Real.norm_eq_abs]

private theorem exists_radialPullbackHomeomorph [IsContinuousRiemannianBundle F E]
    (hF : finrank ℝ F = 1) :
    ∃ e : sphereBundle F E × ℝ ≃ₜ Function.Pullback (π F E) (sphereBundleProj F E),
      ∀ z, (e z).fst = sphereBundleRadialMap F E z := by
  let p : C(sphereBundle F E, B) := sphereBundleProj F E
  have hp (v : sphereBundle F E) : v.val.proj = p v := (sphereBundleProj_apply F E v).symm
  let u (v : sphereBundle F E) : ((p : sphereBundle F E → B) *ᵖ E) v :=
    cast (congrArg E (hp v)) v.val.snd
  have huLift (v : sphereBundle F E) : Bundle.Pullback.lift (p : sphereBundle F E → B)
      (TotalSpace.mk' F v (u v)) = v.val :=
    TotalSpace.mk_cast (hp v) v.val.snd
  have hu : Continuous (fun v ↦ TotalSpace.mk' F v (u v)) :=
    Bundle.Pullback.continuous_iff.2 ⟨continuous_id,
      continuous_subtypeVal.congr fun v ↦ (huLift v).symm⟩
  -- Transporting `v.val.snd` along `hp v` keeps its norm, so `u` is a unit section.
  have hunit (v : sphereBundle F E) : ‖u v‖ = 1 :=
    (congrArg (fun w : TotalSpace F E ↦ ‖w.snd‖) (TotalSpace.mk_cast (hp v) v.val.snd)).trans
      (mem_sphereBundle.1 v.property)
  let ψ := VectorBundle.unitSectionHomeomorph F _ hF hu hunit
  refine ⟨ψ.trans (Bundle.Pullback.totalSpaceHomeomorph p), fun z ↦ ?_⟩
  rw [Homeomorph.trans_apply, Bundle.Pullback.totalSpaceHomeomorph_apply_fst,
    VectorBundle.unitSectionHomeomorph_apply]
  -- Both sides scale `z.1.val.snd` by `z.2`, on the left after transport along `hp z.1`.
  exact congrArg (fun w : TotalSpace F E ↦ (⟨w.proj, z.2 • w.snd⟩ : TotalSpace F E))
    (TotalSpace.mk_cast (hp z.1) z.1.val.snd)

/-- Signed radial parametrization is a covering of the total space, including over the zero
section. -/
theorem isCoveringMap_sphereBundleRadialMap [IsContinuousRiemannianBundle F E]
    (hF : finrank ℝ F = 1) : IsCoveringMap (sphereBundleRadialMap F E) := by
  have hp := isCoveringMap_sphereBundleProj F E (continuous_norm_bundle F E) hF
  obtain ⟨e, he⟩ := exists_radialPullbackHomeomorph F E hF
  have hl := (hp.pullback_fst (FiberBundle.continuous_proj F E)).comp_homeomorph e
  have he' : Function.Pullback.fst ∘ e = sphereBundleRadialMap F E := funext he
  rwa [he'] at hl

/-- Projecting a radial preimage to its unit vector identifies it with a fibre of the
unit sphere projection. The signed coefficient is the inner product with that unit vector. -/
private def sphereBundleRadialFiberEquiv (hF : finrank ℝ F = 1) (v : TotalSpace F E) :
    (sphereBundleRadialMap F E ⁻¹' {v}) ≃ (sphereBundleProj F E ⁻¹' {v.proj}) := by
  let forget (z : sphereBundleRadialMap F E ⁻¹' {v}) :
      sphereBundleProj F E ⁻¹' {v.proj} := by
    refine ⟨z.val.1, ?_⟩
    rw [mem_preimage, mem_singleton_iff, sphereBundleProj_apply,
      ← sphereBundleRadialMap_proj F E z.val]
    exact congrArg TotalSpace.proj (mem_singleton_iff.1 z.property)
  refine Equiv.ofBijective forget ⟨?_, ?_⟩
  · intro z z' he
    have hu : z.val.1 = z'.val.1 := congrArg Subtype.val he
    have hval : sphereBundleRadialMap F E z.val = sphereBundleRadialMap F E z'.val :=
      (mem_singleton_iff.1 z.property).trans (mem_singleton_iff.1 z'.property).symm
    rcases z with ⟨⟨u, t⟩, ht⟩
    rcases z' with ⟨⟨u', t'⟩, ht'⟩
    obtain rfl : u = u' := hu
    have hs : t • u.val.snd = t' • u.val.snd :=
      TotalSpace.mk_injective u.val.proj hval
    have hcoef := congrArg (fun w : E u.val.proj ↦ inner ℝ w u.val.snd) hs
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq,
      mem_sphereBundle.1 u.property, one_pow, mul_one] at hcoef
    exact Subtype.ext (Prod.ext rfl hcoef)
  · rintro ⟨⟨⟨b, u⟩, hu⟩, hb⟩
    have he : b = v.proj :=
      (sphereBundleProj_apply F E ⟨⟨b, u⟩, hu⟩).symm.trans (mem_singleton_iff.1 hb)
    obtain ⟨b', w⟩ := v
    obtain rfl : b = b' := he
    let z : sphereBundle F E := ⟨⟨b, u⟩, hu⟩
    have hz : sphereBundleRadialMap F E (z, inner ℝ w u) = ⟨b, w⟩ :=
      congrArg (TotalSpace.mk b)
        (VectorBundle.inner_smul_eq_of_finrank_eq_one F hF (mem_sphereBundle.1 hu) w)
    exact ⟨⟨(z, inner ℝ w u), mem_singleton_iff.2 hz⟩, rfl⟩

/-- There are two signed radial preimages of every vector in a real line bundle, including
over zero. This count only uses the fibre inner products. -/
theorem natCard_sphereBundleRadialMap_preimage_singleton (hF : finrank ℝ F = 1)
    (v : TotalSpace F E) : Nat.card (sphereBundleRadialMap F E ⁻¹' {v}) = 2 :=
  (Nat.card_congr (sphereBundleRadialFiberEquiv F E hF v)).trans
    (natCard_sphereBundleProj_preimage_singleton F E hF _)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- On the zero slice the radial map is the zero vector over the unit vector's base point. -/
@[simp]
theorem sphereBundleRadialMap_zero (v : sphereBundle F E) :
    sphereBundleRadialMap F E (v, 0) = zeroSection F E v.val.proj := by
  rw [sphereBundleRadialMap_apply, zero_smul, zeroSection]

/-- Simultaneous reversal of the unit vector and the real coordinate fixes the image. -/
theorem sphereBundleRadialMap_neg_neg (v : sphereBundle F E) (t : ℝ) :
    sphereBundleRadialMap F E (sphereBundleNeg F E v, -t) = sphereBundleRadialMap F E (v, t) := by
  rw [sphereBundleRadialMap_apply, sphereBundleRadialMap_apply, coe_sphereBundleNeg_apply F E v,
    neg_smul_neg]

end Radial

end TauCeti

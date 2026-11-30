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

For a metric real line bundle, the map from its unit sphere bundle times the real line given
by scalar multiplication is the pullback of the unit double cover to the total space.
The tautological unit section trivializes the pulled-back line bundle.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3.
-/

public noncomputable section

open Bundle Function Module Set Topology

namespace TauCeti

private def pullbackTotalSpaceHomeomorph {B Y F : Type*} [TopologicalSpace Y]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] (f : Y → B) :
    TotalSpace F (f *ᵖ E) ≃ₜ Pullback (π F E) f := by
  let u (z : TotalSpace F (f *ᵖ E)) : Pullback (π F E) f :=
    ⟨(Bundle.Pullback.lift f z, z.proj), rfl⟩
  let v (w : Pullback (π F E) f) : TotalSpace F (f *ᵖ E) :=
    ⟨w.snd, cast (congrArg E w.property) w.fst.snd⟩
  have hv (w : Pullback (π F E) f) : Bundle.Pullback.lift f (v w) = w.fst :=
    TotalSpace.mk_cast w.property w.fst.snd
  exact
    { toFun := u
      invFun := v
      left_inv := fun z ↦ Bundle.Pullback.totalSpace_ext rfl (hv (u z))
      right_inv := fun w ↦ Subtype.ext (Prod.ext (hv w) rfl)
      continuous_toFun := ((Pullback.continuous_lift F E f).prodMk
        (Pullback.continuous_proj F E f)).subtype_mk _
      continuous_invFun := Bundle.Pullback.continuous_iff.2 ⟨Pullback.continuous_snd,
        Pullback.continuous_fst.congr fun w ↦ (hv w).symm⟩ }

section Radial
universe u

variable {B : Type u} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type u) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E]

/-- The signed radial map sends a unit vector and a real coordinate to their product in the
same fibre. -/
@[expose] def sphereBundleRadialMap (p : sphereBundle F E × ℝ) : TotalSpace F E :=
  ⟨p.1.val.proj, p.2 • p.1.val.snd⟩

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] in
/-- The radial map preserves the base point and scales the unit vector by the real coordinate. -/
theorem sphereBundleRadialMap_apply (v : sphereBundle F E) (t : ℝ) :
    sphereBundleRadialMap F E (v, t) = ⟨v.val.proj, t • v.val.snd⟩ :=
  rfl

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] in
/-- The norm of a signed radial vector is the absolute value of its real coordinate. -/
theorem norm_sphereBundleRadialMap (v : sphereBundle F E) (t : ℝ) :
    ‖(sphereBundleRadialMap F E (v, t)).snd‖ = |t| := by
  change ‖t • v.val.snd‖ = |t|
  rw [norm_smul, mem_sphereBundle.1 v.property, mul_one, Real.norm_eq_abs]

private theorem exists_radialPullbackHomeomorph (hF : finrank ℝ F = 1) :
    ∃ e : sphereBundle F E × ℝ ≃ₜ Pullback (π F E) (sphereBundleProj F E),
      ∀ z, (e z).fst = sphereBundleRadialMap F E z := by
  let p : C(sphereBundle F E, B) := sphereBundleProj F E
  let u (v : sphereBundle F E) : ((p : sphereBundle F E → B) *ᵖ E) v :=
    cast (congrArg E (sphereBundleProj_apply F E v).symm) v.val.snd
  have huLift (v : sphereBundle F E) : Bundle.Pullback.lift (p : sphereBundle F E → B)
      (TotalSpace.mk' F v (u v)) = v.val :=
    TotalSpace.mk_cast (sphereBundleProj_apply F E v).symm v.val.snd
  have hu : Continuous (fun v ↦ TotalSpace.mk' F v (u v)) :=
    Bundle.Pullback.continuous_iff.2 ⟨continuous_id,
      continuous_subtypeVal.congr fun v ↦ (huLift v).symm⟩
  have hunit (v : sphereBundle F E) : ‖u v‖ = 1 := by
    have hv := mem_sphereBundle.1 v.property
    have hnorm (x y : B) (h : x = y) (w : E x) : ‖cast (congrArg E h) w‖ = ‖w‖ := by
      subst h
      rfl
    exact (hnorm _ _ (sphereBundleProj_apply F E v).symm v.val.snd).trans hv
  let ψ := VectorBundle.unitSectionHomeomorph F _ hF hu hunit
  refine ⟨ψ.trans (pullbackTotalSpaceHomeomorph p), fun z ↦ ?_⟩
  have hψ : ψ z = TotalSpace.mk' F z.1 (z.2 • u z.1) :=
    VectorBundle.unitSectionHomeomorph_apply hF hu hunit z
  rw [Homeomorph.trans_apply, hψ]
  change (⟨sphereBundleProj F E z.1, z.2 •
      cast (congrArg E (sphereBundleProj_apply F E z.1).symm) z.1.val.snd⟩ : TotalSpace F E) = _
  have hm (x y : B) (h : x = y) (a : ℝ) (w : E x) :
      a • cast (congrArg E h) w = cast (congrArg E h) (a • w) := by
    subst h
    rfl
  rw [hm _ _ (sphereBundleProj_apply F E z.1).symm]
  exact TotalSpace.mk_cast (sphereBundleProj_apply F E z.1).symm (z.2 • z.1.val.snd)

/-- Signed radial parametrization is a covering of the total space, including over the zero
section. -/
theorem isCoveringMap_sphereBundleRadialMap (hF : finrank ℝ F = 1) :
    IsCoveringMap (sphereBundleRadialMap F E) := by
  have hp := isCoveringMap_sphereBundleProj F E (continuous_norm_bundle F E) hF
  obtain ⟨e, he⟩ := exists_radialPullbackHomeomorph F E hF
  have hl := (hp.pullback_fst (FiberBundle.continuous_proj F E)).comp_homeomorph e
  have he' : Pullback.fst ∘ e = sphereBundleRadialMap F E := funext he
  rwa [he'] at hl

/-- The radial cover has two points in every fibre, including over zero. -/
theorem natCard_sphereBundleRadialMap_preimage_singleton (hF : finrank ℝ F = 1)
    (v : TotalSpace F E) : Nat.card (sphereBundleRadialMap F E ⁻¹' {v}) = 2 := by
  obtain ⟨e, he⟩ := exists_radialPullbackHomeomorph F E hF
  let p : sphereBundle F E → B := sphereBundleProj F E
  let π₁ : Pullback (π F E) p → TotalSpace F E := Pullback.fst
  let i : (sphereBundleRadialMap F E ⁻¹' {v}) ≃ (π₁ ⁻¹' {v}) :=
    e.toEquiv.subtypeEquiv fun z ↦ by
      change sphereBundleRadialMap F E z ∈ ({v} : Set (TotalSpace F E)) ↔
        (e z).fst ∈ ({v} : Set (TotalSpace F E))
      rw [he]
  let j : (π₁ ⁻¹' {v}) ≃ (p ⁻¹' {v.proj}) :=
    { toFun := fun z ↦ ⟨z.val.snd, z.val.property.symm.trans
        (congrArg TotalSpace.proj (mem_singleton_iff.1 z.property))⟩
      invFun := fun z ↦ ⟨⟨(v, z.val), (mem_singleton_iff.1 z.property).symm⟩, rfl⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext
        (Prod.ext (mem_singleton_iff.1 z.property).symm rfl))
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr (i.trans j)).trans (natCard_sphereBundleProj_preimage_singleton F E hF _)

omit [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E] in
/-- On the zero slice the radial map is the zero vector over the unit vector's base point. -/
theorem sphereBundleRadialMap_zero (v : sphereBundle F E) :
    sphereBundleRadialMap F E (v, 0) = zeroSection F E v.val.proj := by
  simp only [sphereBundleRadialMap, zero_smul, zeroSection]

omit [IsContinuousRiemannianBundle F E] in
/-- Simultaneous reversal of the unit vector and the real coordinate fixes the image. -/
theorem sphereBundleRadialMap_neg_neg (v : sphereBundle F E) (t : ℝ) :
    sphereBundleRadialMap F E (sphereBundleNeg F E v, -t) = sphereBundleRadialMap F E (v, t) := by
  simp only [sphereBundleRadialMap]
  change (⟨(↑(sphereBundleNeg F E v) : TotalSpace F E).proj,
    (-t) • (↑(sphereBundleNeg F E v) : TotalSpace F E).snd⟩ : TotalSpace F E) = _
  rw [coe_sphereBundleNeg_apply F E v, neg_smul_neg]

end Radial

end TauCeti

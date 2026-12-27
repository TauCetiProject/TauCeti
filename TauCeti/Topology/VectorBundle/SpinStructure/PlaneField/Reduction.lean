/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation

/-!
# `Spinᶜ` structures reduced to `SO(2)` come from plane fields

Let `t` be a `Spinᶜ` structure on a rank-three bundle `E`, with principal `Spinᶜ(3)`-bundle `P`,
and let `S ⊆ P` be a reduction of its structure group along the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` of the rotations about the first axis: a set of points
with continuous local sections, in which each fibre is one orbit of `SO(2)`. The frames of the
points of `S` over `x` differ by rotations fixing `e₀`, so they send `e₀` to one unit vector `R x`.
This file shows that `R` is continuous and that `t` is the `Spinᶜ` structure
`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure` of the oriented plane field `R^⊥`.

Indeed every positively oriented frame adapted to `R` is the frame of exactly one point of `S`: the
rotation from the frame of a point of `S` to it fixes `e₀` and has determinant one, so it acts on
`S` through the lift, and the lift is injective on rotations. The resulting map from the adapted
frames to `P` is continuous and equivariant along the lift, so it extends to an equivalence
(`TauCeti.OrthonormalFrameLift.extendSpinCEquivOfEquivariant`).

## Main results

* `TauCeti.SpinCStructure.frameAt_axisSpinCLift_smul`: `SO(2)` acts through the lift on the frames
  of a `Spinᶜ` structure by rotations about the first axis.
* `TauCeti.SpinCStructure.exists_planeFieldSpinCStructure_equiv_of_reduction`: a `Spinᶜ` structure
  with a reduction to `SO(2)` is the `Spinᶜ` structure of a plane field.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite Set Topology

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The group `Spinᶜ(3)`. -/
local notation "SpinC₃" => realCliffordSpinCGroupZero 3

namespace SpinCStructure

open OrthonormalFrameBundle

section Frames

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] (t : SpinCStructure F E 3)
  {S : Set (TotalSpace SpinC₃ t.P)}

/-- **`SO(2)` acts through the lift by rotations of the frames**: the frame of `p • σ(g)` is the
frame of `p` composed with `g`, for the lift `σ` (`TauCeti.axisSpinCLift`). -/
theorem frameAt_axisSpinCLift_smul {x : X} (p : t.P x) (g : axisRotationGroup) (v : ℝ³) :
    t.frameAt (op (axisSpinCLift g) • p) v = t.frameAt p ((g : ℝ³ →L[ℝ] ℝ³) v) := by
  have h := t.frameAt_smul p (axisSpinCLift g) (WithLp.ofLp v)
  rw [WithLp.toLp_ofLp] at h
  rw [h, MonoidHom.comp_apply, Subgroup.subtype_apply, toSpecialOrthogonal_axisSpinCLift_apply,
    WithLp.toLp_ofLp]

/-- A rotation about the first axis whose lift does not change the frame of a point is trivial. -/
theorem eq_one_of_frameAt_axisSpinCLift_smul_eq {x : X} {p : t.P x} {g : axisRotationGroup}
    (h : t.frameAt (op (axisSpinCLift g) • p) = t.frameAt p) : g = 1 := by
  refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v ↦ (t.frameAt p).injective ?_))
  rw [← t.frameAt_axisSpinCLift_smul, h, OneMemClass.coe_one, OneMemClass.coe_one,
    one_apply_eq_self]

/-- Two points over `x` of a set carried into itself exactly by the lift of `SO(2)` differ by the
lift of a rotation about the first axis. -/
private theorem exists_axisSpinCLift_smul_eq
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range) {x : X} {p q : t.P x}
    (hp : (⟨x, p⟩ : TotalSpace SpinC₃ t.P) ∈ S) (hq : (⟨x, q⟩ : TotalSpace SpinC₃ t.P) ∈ S) :
    ∃ g : axisRotationGroup, op (axisSpinCLift g) • p = q := by
  have h := PrincipalBundle.smul_division_mk (G := SpinC₃) p q
  obtain ⟨g, hg⟩ := (hS _ hp _).1 (h ▸ hq)
  exact ⟨g, hg ▸ PrincipalBundle.smul_division p q⟩

/-- In a set carried into itself exactly by the lift of `SO(2)`, points are determined by their
frames. -/
private theorem eq_of_mem_of_frameAt_eq
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range) {x : X} {p q : t.P x}
    (hp : (⟨x, p⟩ : TotalSpace SpinC₃ t.P) ∈ S) (hq : (⟨x, q⟩ : TotalSpace SpinC₃ t.P) ∈ S)
    (h : t.frameAt q = t.frameAt p) : q = p := by
  obtain ⟨g, rfl⟩ := t.exists_axisSpinCLift_smul_eq hS hp hq
  rw [t.eq_one_of_frameAt_axisSpinCLift_smul_eq h, map_one, op_one, one_smul]

/-- The points of a reduction to `SO(2)` are adapted to a continuous section of unit vectors. -/
private theorem exists_section_frameAt_eq
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range)
    (hsec : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ τ : ∀ y, t.P y,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace SpinC₃ t.P) ∈ S) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' SpinC₃ y (τ y)) U) :
    ∃ R : ∀ x, E x, (Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) ∧ (∀ x, ‖R x‖ = 1) ∧
      ∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) = R p.proj := by
  have hne (x : X) : ∃ p : t.P x, (⟨x, p⟩ : TotalSpace SpinC₃ t.P) ∈ S := by
    obtain ⟨U, -, hx, τ, hτ, -⟩ := hsec x
    exact ⟨τ x, hτ x hx⟩
  choose p₀ hp₀ using hne
  have key : ∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) =
      t.frameAt (p₀ p.proj) (EuclideanSpace.single 0 1) := by
    rintro ⟨x, p⟩ hp
    obtain ⟨g, rfl⟩ := t.exists_axisSpinCLift_smul_eq hS (hp₀ x) hp
    rw [frameAt_axisSpinCLift_smul, (mem_axisRotationGroup_iff.1 g.property).1]
  refine ⟨fun x ↦ t.frameAt (p₀ x) (EuclideanSpace.single 0 1), ?_,
    fun x ↦ by simp, key⟩
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨U, hU, hx, τ, hτS, hτ⟩ := hsec x
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hx)
  exact ((continuous_totalSpaceMk_frame (EuclideanSpace.single 0 1)).comp_continuousOn
    (t.continuousOn_mk_frameAt hτ)).congr fun y hy ↦
      congrArg (TotalSpace.mk y) (key ⟨y, τ y⟩ (hτS y hy)).symm

end Frames

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (t : SpinCStructure F E 3) {S : Set (TotalSpace SpinC₃ t.P)}

section Lift

variable {R : ∀ x, E x} (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E))
  (hR₁ : ∀ x, ‖R x‖ = 1) (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))
  (hF : finrank ℝ F = 3)

/-- The rotation from the frame of a point of the reduction to an adapted frame is a rotation about
the first axis. -/
private theorem frameDivision_mem_axisRotationGroup
    (hRS : ∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) = R p.proj)
    (hs : ∀ x, t.fiberOrientation o x = s x) {x : X} {p : t.P x}
    (hp : (⟨x, p⟩ : TotalSpace SpinC₃ t.P) ∈ S) (f : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    frameDivision (t.frameAt p) f.val.frame ∈ axisRotationGroup := by
  have hpo : (⟨x, t.frameAt p⟩ : OrthonormalFrameBundle ℝ F E ℝ³) ∈
      sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s o := by
    refine ⟨mk_mem_sectionFrames_iff.2 (hRS _ hp), mem_orientedFrames_iff.2 ?_⟩
    rw [← hs x]
    exact (t.fiberOrientation_eq_map_frameAt det_toSpecialOrthogonal_pos o p).symm
  refine (SMulMemIff.smul_mem_iff (H := axisRotationGroup) hpo).1 ?_
  rw [op_frameDivision_smul]
  exact f.property

/-- Every adapted frame is the frame of a point of the reduction, unique by
`TauCeti.SpinCStructure.eq_of_mem_of_frameAt_eq`. -/
private theorem exists_mem_frameAt_eq
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range)
    (hRS : ∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) = R p.proj)
    (hs : ∀ x, t.fiberOrientation o x = s x) {x : X} {p : t.P x}
    (hp : (⟨x, p⟩ : TotalSpace SpinC₃ t.P) ∈ S) (f : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    ∃ q : t.P x, (⟨x, q⟩ : TotalSpace SpinC₃ t.P) ∈ S ∧ t.frameAt q = f.val.frame := by
  let g : axisRotationGroup :=
    ⟨_, t.frameDivision_mem_axisRotationGroup hR hR₁ s o hF hRS hs hp f⟩
  have hg : t.frameAt (op (axisSpinCLift g) • p) = f.val.frame := by
    refine LinearIsometryEquiv.ext fun v ↦ ?_
    rw [frameAt_axisSpinCLift_smul, coe_frameDivision_apply, LinearIsometryEquiv.apply_symm_apply]
  have hgS := (hS _ hp (axisSpinCLift g)).2 ⟨g, rfl⟩
  exact ⟨_, hgS, hg⟩

/-- A map from the adapted frames to the reduction that preserves frames is continuous: near a
point it is the continuous local section of the reduction, moved by the lift of the rotation to the
adapted frame. -/
private theorem continuous_of_frameAt_eq
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range)
    (hsec : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ τ : ∀ y, t.P y,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace SpinC₃ t.P) ∈ S) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' SpinC₃ y (τ y)) U)
    (hRS : ∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) = R p.proj)
    (hs : ∀ x, t.fiberOrientation o x = s x)
    {φ : ∀ x, (planeFieldFrameLift s o hR hR₁ hF).P x → t.P x}
    (hφS : ∀ x f, (⟨x, φ x f⟩ : TotalSpace SpinC₃ t.P) ∈ S)
    (hφ : ∀ x f, t.frameAt (φ x f) = f.val.frame) :
    Continuous fun f : TotalSpace axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P ↦
      TotalSpace.mk' SpinC₃ f.proj (φ f.proj f.snd) := by
  classical
  refine continuous_iff_continuousAt.2 fun f₀ ↦ ?_
  obtain ⟨U, hU, hx, τ, hτS, hτ⟩ := hsec f₀.proj
  let L := planeFieldFrameLift s o hR hR₁ hF
  have hproj : Continuous (TotalSpace.proj : TotalSpace axisRotationGroup L.P → X) :=
    FiberBundle.continuous_proj _ _
  let U' : Set (TotalSpace axisRotationGroup L.P) := TotalSpace.proj ⁻¹' U
  -- The rotation from the frame of the local section to an adapted frame.
  let g : TotalSpace axisRotationGroup L.P → axisRotationGroup := fun f ↦
    if h : f.proj ∈ U then
      ⟨_, t.frameDivision_mem_axisRotationGroup hR hR₁ s o hF hRS hs (hτS _ h) f.snd⟩ else 1
  have hg : ContinuousOn g U' := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
    have hτ' : ContinuousOn (fun f : TotalSpace axisRotationGroup L.P ↦
        (⟨f.proj, t.frameAt (τ f.proj)⟩ : OrthonormalFrameBundle ℝ F E ℝ³)) U' :=
      (t.continuousOn_mk_frameAt hτ).comp hproj.continuousOn fun _ h ↦ h
    have hw : Continuous fun f : TotalSpace axisRotationGroup L.P ↦
        (⟨f.proj, f.snd.val.frame v⟩ : TotalSpace F E) :=
      (continuous_totalSpaceMk_frame v).comp L.continuous_toFrame
    refine (continuousOn_frame_symm_apply hτ' (w := fun f ↦ f.snd.val.frame v)
      hw.continuousOn).congr fun f hf ↦ ?_
    simp only [Function.comp_apply, g, dite_eq_left (show f.proj ∈ U from hf),
      coe_frameDivision_apply]
  have hc : ContinuousOn (fun f ↦ TotalSpace.mk' SpinC₃ f.proj
      (op (axisSpinCLift (g f)) • τ f.proj)) U' :=
    (hτ.comp hproj.continuousOn fun _ h ↦ h).totalSpaceMk_smul
      (continuous_axisSpinCLift.comp_continuousOn hg)
  refine (hc.congr fun f hf ↦ ?_).continuousAt ((hU.preimage hproj).mem_nhds hx)
  have hτf := hτS f.proj hf
  refine congrArg (TotalSpace.mk' SpinC₃ f.proj) (t.eq_of_mem_of_frameAt_eq hS
    ((hS _ hτf (axisSpinCLift (g f))).2 ⟨g f, rfl⟩) (hφS _ _) (LinearIsometryEquiv.ext fun v ↦ ?_))
  rw [hφ, frameAt_axisSpinCLift_smul]
  simp only [g, dite_eq_left (show f.proj ∈ U from hf), coe_frameDivision_apply,
    LinearIsometryEquiv.apply_symm_apply]

end Lift

/-- **A `Spinᶜ` structure reduced to `SO(2)` is that of a plane field.** Let `S` be a set of points
of a `Spinᶜ` structure `t` on a rank-three bundle that is carried into itself exactly by the image
of the lift `TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)`, and that contains a continuous local section
near every point. Then there is a continuous section `R` of unit vectors to which all points of `S`
are adapted, and for the orientation `s` of the bundle induced by `t`, the `Spinᶜ` structure of the
oriented plane field `R^⊥` is equivalent to `t`. -/
theorem exists_planeFieldSpinCStructure_equiv_of_reduction
    (hS : ∀ p ∈ S, ∀ g : SpinC₃, op g • p ∈ S ↔ g ∈ axisSpinCLift.range)
    (hsec : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ τ : ∀ y, t.P y,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace SpinC₃ t.P) ∈ S) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' SpinC₃ y (τ y)) U)
    (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))
    (hs : ∀ x, t.fiberOrientation o x = s x) (hF : finrank ℝ F = 3) :
    ∃ (R : ∀ x, E x) (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E))
      (hR₁ : ∀ x, ‖R x‖ = 1),
      (∀ p ∈ S, t.frameAt p.snd (EuclideanSpace.single 0 1) = R p.proj) ∧
        Nonempty ((planeFieldSpinCStructure s o hR hR₁ hF).Equiv t) := by
  obtain ⟨R, hR, hR₁, hRS⟩ := t.exists_section_frameAt_eq hS hsec
  refine ⟨R, hR, hR₁, hRS, ?_⟩
  -- The point of the reduction over an adapted frame.
  have hex (x : X) (f : (planeFieldFrameLift s o hR hR₁ hF).P x) :
      ∃ q : t.P x, (⟨x, q⟩ : TotalSpace SpinC₃ t.P) ∈ S ∧ t.frameAt q = f.val.frame := by
    obtain ⟨U, -, hx, τ, hτ, -⟩ := hsec x
    exact t.exists_mem_frameAt_eq hR hR₁ s o hF hS hRS hs (hτ x hx) f
  choose φ hφS hφ using hex
  have hφg (x : X) (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (g : axisRotationGroup) :
      φ x (op g • f) = op (axisSpinCLift g) • φ x f := by
    refine t.eq_of_mem_of_frameAt_eq hS ((hS _ (hφS x f) (axisSpinCLift g)).2 ⟨g, rfl⟩) (hφS _ _)
      (LinearIsometryEquiv.ext fun v ↦ ?_)
    rw [hφ, frameAt_axisSpinCLift_smul, hφ]
    -- The fibre of `planeFieldFrameLift` is the reduction fibre only up to unfolding it
    -- (`planeFieldFrameLift_P`), so `rw` cannot see the subgroup action: `g` acts on adapted
    -- frames as an orthogonal transformation (`ReductionFiber.val_smul`), which precomposes the
    -- frame with `g` (`Fiber.frame_smul_apply`).
    exact (congrArg (·.frame v) (ReductionFiber.val_smul (op g) f)).trans
      (Fiber.frame_smul_apply _ _ _)
  refine ⟨(planeFieldFrameLift s o hR hR₁ hF).extendSpinCEquivOfEquivariant axisSpinCLift
    continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift t φ hφg
    (t.continuous_of_frameAt_eq hR hR₁ s o hF hS hsec hRS hs hφS hφ) fun x f ↦ ?_⟩
  rw [t.toFrame_mk, hφ]
  exact (planeFieldFrameLift_toFrame s o hR hR₁ hF ⟨x, f⟩).symm

end SpinCStructure

end TauCeti

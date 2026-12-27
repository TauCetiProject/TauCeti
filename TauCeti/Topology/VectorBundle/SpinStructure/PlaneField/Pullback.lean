/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension.Pullback
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic

/-!
# The `Spinᶜ` structure of an oriented plane field commutes with pullback

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products and `R` a
continuous section of unit vectors, with plane field `ξ = R^⊥` and `Spinᶜ` structure
`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`. For a continuous map `f : Y → X`, the
pullback bundle `f *ᵖ E`, with the pulled-back orientation and the pulled-back unit section
`R'`, `R' y = R (f y)`, is again an oriented rank-three bundle with a unit section, so it has its
own plane-field `Spinᶜ` structure. This file shows that it is the pullback of the one on `X`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv`). The pulled-back section
is any section `R'` of `f *ᵖ E` agreeing with `R ∘ f`, together with its continuity and unit
length, as the plane-field construction takes them.

The positively oriented frames of `f *ᵖ E` at `y` adapted to `R'` are exactly the
positively oriented frames of `E` at `f y` adapted to `R`, so the reduction to `SO(2)` given by the
pulled-back plane field is the pullback of the reduction given by `ξ`
(`TauCeti.OrthonormalFrameBundle.planeFieldFrameLiftPullbackEquiv`, an instance of
`TauCeti.OrthonormalFrameBundle.reductionLiftPullbackEquiv`). Extending along the lift
`TauCeti.axisSpinCLift : SO(2) → Spinᶜ(3)` commutes with pullback
(`TauCeti.OrthonormalFrameLift.extendPullbackEquiv`), which gives the comparison of `Spinᶜ`
structures; it sends `[p, h]` to `[p, h]`.

For a product `S¹ × Y` with the projection `S¹ × Y → Y`, this identifies the plane-field `Spinᶜ`
structure of the pulled-back tangent bundle of a three-manifold `Y` with the pullback of the
plane-field `Spinᶜ` structure on `Y`: the equality of the lifts themselves, not only of their
determinant lines.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.planeFieldFrameLiftPullbackEquiv`: the adapted frames of the
  pulled-back plane field are the pullback of the adapted frames.
* `TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv`: the `Spinᶜ` structure of
  the pulled-back plane field is the pullback of the `Spinᶜ` structure of the plane field.

## Main results

* `TauCeti.OrthonormalFrameBundle.frame_planeFieldFrameLiftPullbackEquiv_toEquiv`,
  `TauCeti.OrthonormalFrameBundle.frame_planeFieldFrameLiftPullbackEquiv_toEquiv_symm`: the first
  equivalence and its inverse keep the frame.
* `TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv_toEquiv_mk`,
  `TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv_toEquiv_inl`: the second
  sends `[p, h]` to `[p, h]`, and in particular `[p, 1]` to `[p, 1]`.
* `TauCeti.OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_pullback_equiv`: the `Spinᶜ`
  structure of a pulled-back nowhere vanishing section is the pullback of its `Spinᶜ` structure.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module TauCeti.PrincipalBundle

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3) {Y : Type*} [TopologicalSpace Y] (f : C(Y, X))
  {R' : ∀ y, ((f : Y → X) *ᵖ E) y}
  (hR' : Continuous fun y ↦ (⟨y, R' y⟩ : TotalSpace F ((f : Y → X) *ᵖ E)))
  (hR'₁ : ∀ y, ‖R' y‖ = 1) (hRR' : ∀ y, R' y = R (f y))

include hRR' in
/-- **The adapted frames of a pulled-back plane field are the pullback of the adapted frames.**
For a continuous map `f : Y → X` and the pulled-back unit section `R'` of `f *ᵖ E`,
`R' y = R (f y)`, the positively oriented frames of `f *ᵖ E` adapted to `R'`, for the pulled-back
orientation, form the pullback along `f` of the reduction to `SO(2)` given by the plane field
`R^⊥`. Over `y`, an adapted frame is sent to the same frame, read as an adapted frame of `E` at
`f y`. -/
def planeFieldFrameLiftPullbackEquiv :
    (planeFieldFrameLift (s.pullback f) o hR' hR'₁ hF).Equiv
      ((planeFieldFrameLift s o hR hR₁ hF).pullback f) :=
  reductionLiftPullbackEquiv _ f _ fun y φ ↦ by
    simp only [Set.mem_inter_iff, mem_orientedFrames_iff, VectorBundleOrientation.pullback_apply]
    exact and_congr_left' <| mk_mem_sectionFrames_iff.trans <| by
      rw [hRR']
      exact mk_mem_sectionFrames_iff.symm

/-- The equivalence of `TauCeti.OrthonormalFrameBundle.planeFieldFrameLiftPullbackEquiv` keeps the
frame. -/
theorem frame_planeFieldFrameLiftPullbackEquiv_toEquiv {y : Y}
    (p : (planeFieldFrameLift (s.pullback f) o hR' hR'₁ hF).P y) :
    ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y p).val.frame =
      p.val.frame :=
  frame_reductionLiftPullbackEquiv_toEquiv _ _ _ _ p

/-- The inverse of the equivalence of
`TauCeti.OrthonormalFrameBundle.planeFieldFrameLiftPullbackEquiv` keeps the frame. -/
theorem frame_planeFieldFrameLiftPullbackEquiv_toEquiv_symm {y : Y}
    (q : ((planeFieldFrameLift s o hR hR₁ hF).pullback f).P y) :
    (((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y).symm
      q).val.frame = q.val.frame :=
  frame_reductionLiftPullbackEquiv_toEquiv_symm _ _ _ _ q

/-- **The `Spinᶜ` structure of a pulled-back plane field is the pullback of the `Spinᶜ` structure
of the plane field.** For a continuous map `f : Y → X` and the pulled-back unit section `R'` of
`f *ᵖ E`, `R' y = R (f y)`, the `Spinᶜ` structure of the plane field `R'^⊥`, for the pulled-back
orientation, is equivalent to the pullback along `f` of the `Spinᶜ` structure of the plane field
`R^⊥`. Over `y`, both principal bundles are `P_{f y} ×_{SO(2)} Spinᶜ(3)` for the adapted frames
`P` of `E`, and the equivalence is `[p, h] ↦ [p, h]`. -/
def planeFieldSpinCStructurePullbackEquiv :
    (planeFieldSpinCStructure (s.pullback f) o hR' hR'₁ hF).Equiv
      ((planeFieldSpinCStructure s o hR hR₁ hF).pullback f) :=
  ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').extend axisSpinCLift
      continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply
      spinCGroup.continuous_toSpecialOrthogonal_apply).trans
    ((planeFieldFrameLift s o hR hR₁ hF).extendPullbackEquiv axisSpinCLift
      continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift
      spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
      f)

/-- The equivalence of `TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv`
sends `[p, h]` to `[p, h]`. -/
theorem planeFieldSpinCStructurePullbackEquiv_toEquiv_mk {y : Y}
    (p : (planeFieldFrameLift (s.pullback f) o hR' hR'₁ hF).P y)
    (h : spinCGroup (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero) :
    (planeFieldSpinCStructurePullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y
        (Extend.mk axisSpinCLift continuous_axisSpinCLift p h) =
      Extend.mk (P := (planeFieldFrameLift s o hR hR₁ hF).P) axisSpinCLift continuous_axisSpinCLift
        ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y p) h :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    (OrthonormalFrameLift.Equiv.extend_toEquiv_mk _ _ _ _ _ _ y p h)
    (OrthonormalFrameLift.extendPullbackEquiv_toEquiv_mk _ _ _ _ _ _ f y _ h)

/-- The equivalence of `TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv`
sends `[p, 1]` to `[p, 1]`. -/
theorem planeFieldSpinCStructurePullbackEquiv_toEquiv_inl {y : Y}
    (p : (planeFieldFrameLift (s.pullback f) o hR' hR'₁ hF).P y) :
    (planeFieldSpinCStructurePullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y
        (planeFieldSpinCStructureInl (s.pullback f) o hR' hR'₁ hF p) =
      planeFieldSpinCStructureInl s o hR hR₁ hF
        ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y p) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    (OrthonormalFrameLift.Equiv.extend_toEquiv_inl _ _ _ _ _ _ y p)
    (OrthonormalFrameLift.extendPullbackEquiv_toEquiv_inl _ _ _ _ _ _ f y _)

/-- **The `Spinᶜ` structure of a pulled-back vector field is the pullback of its `Spinᶜ`
structure.** For a continuous map `f : Y → X`, a continuous nowhere vanishing section `V` of `E` and
the pulled-back section `V'` of `f *ᵖ E`, `V' y = V (f y)`, the `Spinᶜ` structure of `V'`, for the
pulled-back orientation, is equivalent to the pullback along `f` of the `Spinᶜ` structure of
`V`. -/
theorem nonempty_vectorFieldSpinCStructure_pullback_equiv {V : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    {V' : ∀ y, ((f : Y → X) *ᵖ E) y}
    (hV' : Continuous fun y ↦ (⟨y, V' y⟩ : TotalSpace F ((f : Y → X) *ᵖ E)))
    (hV'₀ : ∀ y, V' y ≠ 0) (hVV' : ∀ y, V' y = V (f y)) :
    Nonempty ((vectorFieldSpinCStructure (s.pullback f) o hV' hV'₀ hF).Equiv
      ((vectorFieldSpinCStructure s o hV hV₀ hF).pullback f)) := by
  rw [vectorFieldSpinCStructure_eq, vectorFieldSpinCStructure_eq]
  exact ⟨planeFieldSpinCStructurePullbackEquiv s o _ _ hF f _ _ fun y ↦
    congrArg NormedSpace.normalize (hVV' y)⟩

end OrthonormalFrameBundle

end TauCeti

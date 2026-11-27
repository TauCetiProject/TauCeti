/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.UnitSection
import TauCeti.Geometry.Symplectic.Complex.SphereCentralizer

/-!
# The canonical `Spinᶜ` structure from a unit section

Let `E → X` be a rank-four real vector bundle with fibre inner products, a continuous fibrewise
orthogonal complex structure `J` and a continuous section `T` of unit vectors, such as the tangent
bundle of `S¹ × Y` with the vector field `∂ₛ` and an almost complex structure sending `∂ₛ` into
`TY`. Fix an orthogonal complex structure `J₀` on `ℝ⁴` and a unitary frame `e` of it,
`J₀ e₀ = e₁` and `J₀ e₂ = e₃`.

**The circle reduction.** The unitary frames of `J` sending `e₀` to `T`,
`unitaryFrames F J J₀ ∩ sectionFrames F T (e 0)`, are carried into themselves exactly by the
unitary transformations of `(ℝ⁴, J₀)` fixing `e₀`, the group
`Subgroup.centralizer {J₀} ⊓ MulAction.stabilizer _ (e 0)`. Such a transformation also fixes
`e₁ = J₀ e₀`, so it is a rotation of the plane `⟨e₂, e₃⟩`: this is the circle `U(1)` of matrices
`diag (1, z)` in the complex coordinates of `e`. The frames are locally trivial with this fibre
(`TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_unitaryFrames_inter_sectionFrames`):
over a neighbourhood with a continuous local unitary frame `τ`, the section read in `τ` is a
continuous family `u` of unit vectors of `ℝ⁴`, and composing `τ` with the unitary transformation
`OrthonormalBasis.sphereCentralizer e u` sending `e₀` to `u` gives a continuous local frame sending
`e₀` to `T`. So these frames are a lift of the orthonormal frame bundle along the circle
(`TauCeti.OrthonormalFrameBundle.unitarySectionFrameLift`): the reduction of the structure group
from `U(2)` to `U(1)` given by `T`. The vector `J T` is the second frame vector, and the planes
orthogonal to `T` and `J T` carry the remaining rotation.

**The canonical `Spinᶜ` structure.** Restricting the lift `TauCeti.unitarySpinCLift` of `U(2)` to
the circle gives a lift `TauCeti.unitarySectionSpinCLift` of the circle to `Spinᶜ(4)`, and the
`Spinᶜ` structure it induces from the circle reduction
(`TauCeti.OrthonormalFrameBundle.unitarySectionSpinCStructure`) is equivalent to the canonical
`Spinᶜ` structure of `J` (`TauCeti.OrthonormalFrameBundle.unitarySectionSpinCStructureEquiv`), by
`[p, h] ↦ [p, 1] • h` on the points over a frame `p` of the reduction. So the canonical `Spinᶜ`
structure of `J` is determined by the circle bundle of frames adapted to `T` and by the restriction
of the lift to the circle. In the complex coordinates of `e` the circle consists of the matrices
`diag (1, z)`, on which the lift is the `Spinᶜ` lift of the rotations of the plane `⟨e₂, e₃⟩`
(`OrthonormalBasis.spinCUnitary_unitaryTorusHom_mulSingle_one`).

The intended application is a product `X = S¹ × Y` with `T = ∂ₛ`, where the plane field
`ξ ⊆ TY` orthogonal to `J ∂ₛ` carries its own `Spinᶜ` structure
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.unitarySectionFrameLift`: the unitary frames sending `e₀` to a
  unit section, as a lift of the orthonormal frame bundle along the circle `U(1) ⊆ U(2) ⊆ SO(4)`.
* `TauCeti.unitarySectionSpinCLift`: the restriction of `TauCeti.unitarySpinCLift` to the unitary
  transformations fixing `e₀`.
* `TauCeti.OrthonormalFrameBundle.unitarySectionSpinCStructure`: the `Spinᶜ` structure induced
  from the circle reduction by that lift.
* `TauCeti.OrthonormalFrameBundle.unitarySectionSpinCStructureEquiv`: its equivalence with the
  canonical `Spinᶜ` structure of `J`.

## Main results

* `TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_unitaryFrames_inter_sectionFrames`:
  the unitary frames sending `e₀` to a continuous unit section are locally trivial with fibre the
  circle.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (reduction and extension of the structure group).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822 (the canonical `Spinᶜ` structure of a symplectic four-manifold).
-/

public section

noncomputable section

open Bundle Set MulOpposite Module Metric CliffordAlgebra

namespace TauCeti

/-! ### The lift of the circle -/

section CircleLift

variable {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)

/-- **The `Spinᶜ` lift of the unitary transformations fixing `e₀`**: the restriction of the lift
`TauCeti.unitarySpinCLift` of `U(ℝ⁴, J₀)` to the subgroup fixing `e₀`, the circle of rotations of
the plane `⟨e₂, e₃⟩`. -/
def unitarySectionSpinCLift :
    (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0) :
      Subgroup (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)))) →*
      spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero :=
  (unitarySpinCLift hJ₀ e h₀ h₂).comp (Subgroup.inclusion inf_le_left)

/-- `unitarySectionSpinCLift g` is the lift of `g` as an element of `U(ℝ⁴, J₀)`. -/
@[simp]
theorem unitarySectionSpinCLift_apply
    (g : (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0) :
      Subgroup (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))))) :
    unitarySectionSpinCLift hJ₀ e h₀ h₂ g =
      unitarySpinCLift hJ₀ e h₀ h₂ (Subgroup.inclusion inf_le_left g) :=
  (rfl)

/-- The lift of the unitary transformations fixing `e₀` is continuous. -/
theorem continuous_unitarySectionSpinCLift : Continuous (unitarySectionSpinCLift hJ₀ e h₀ h₂) :=
  (continuous_unitarySpinCLift hJ₀ e h₀ h₂).comp (continuous_inclusion inf_le_left)

/-- `unitarySectionSpinCLift` lifts the inclusion of the unitary transformations fixing `e₀` into
the linear automorphisms of `ℝ⁴` along the rotation homomorphism of `Spinᶜ(4)`. -/
theorem toSpecialOrthogonal_comp_unitarySectionSpinCLift :
    ((QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm 4 0) _)).comp
          (unitarySectionSpinCLift hJ₀ e h₀ h₂) =
      (euclideanLinearEquivHom ℝ (Fin 4)).comp
        (Subgroup.centralizer {J₀} ⊓
          MulAction.stabilizer
            (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0)).subtype := by
  rw [unitarySectionSpinCLift, ← MonoidHom.comp_assoc,
    toSpecialOrthogonal_comp_unitarySpinCLift hJ₀ e h₀ h₂, MonoidHom.comp_assoc,
    Subgroup.subtype_comp_inclusion]

end CircleLift

namespace OrthonormalFrameBundle

/-! ### The circle reduction -/

section Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ b, E b ≃ₗᵢ[ℝ] E b}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))} {T : ∀ b, E b}

/-- **The unitary frames sending `e₀` to a continuous unit section are locally trivial.** For a
rank-four bundle with continuous fibre norms, a continuous fibrewise orthogonal complex structure
`J`, a continuous section `T` of unit vectors and a unitary frame `e` of the model complex
structure `J₀`, the unitary frames of `J` sending `e₀` to `T` are a locally trivial reduction of
the orthonormal frame bundle to the unitary transformations of `(ℝ⁴, J₀)` fixing `e₀`. -/
theorem isLocallyTrivialReduction_unitaryFrames_inter_sectionFrames
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
    (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
    (hT : Continuous fun b ↦ (⟨b, T b⟩ : TotalSpace F E)) (hT₁ : ∀ b, ‖T b‖ = 1) :
    IsLocallyTrivialReduction
      (proj : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin 4)) → B)
      (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0))
      (unitaryFrames F J J₀ ∩ sectionFrames F T (e 0)) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  refine isLocallyTrivialReduction_of_forall_exists_section fun x ↦ ?_
  -- A continuous local unitary frame `τ` near `x`.
  obtain ⟨t, hxt, -⟩ :=
    exists_trivialization_unitaryFrames hJ hJ₂ hJ₀ finrank_euclideanSpace_fin hF x
  let τ : B → OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin 4)) := fun b ↦
    (t.toOpenPartialHomeomorph.symm (b, 1) : unitaryFrames F J J₀)
  have hτ : ContinuousOn τ t.baseSet :=
    continuous_subtypeVal.comp_continuousOn
      (t.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hb ↦ t.mem_target.2 hb)
  have hτU (b : B) : τ b ∈ unitaryFrames F J J₀ := (t.toOpenPartialHomeomorph.symm (b, 1)).property
  have hτp {b : B} (hb : b ∈ t.baseSet) : (τ b).proj = b := t.proj_symm_apply' hb
  -- The section read in `τ` is a continuous family of unit vectors.
  let u : B → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun b ↦
    ⟨(τ b).frame.symm (T (τ b).proj), mem_sphere_zero_iff_norm.2 (by
      rw [LinearIsometryEquiv.norm_map, hT₁])⟩
  have hu : ContinuousOn u t.baseSet :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_frame_symm_apply hτ ((hT.comp continuous_proj).comp_continuousOn hτ))
  -- Correcting `τ` by the unitary transformation sending `e₀` to `u` adapts it to `T`.
  let g : B → unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := fun b ↦
    e.sphereCentralizer hJ₀ h₀ h₂ (u b)
  have hg : ContinuousOn g t.baseSet :=
    continuous_subtypeVal.comp_continuousOn
      ((e.continuous_sphereCentralizer hJ₀ h₀ h₂).comp_continuousOn hu)
  refine ⟨t.baseSet, t.open_baseSet, hxt, fun b ↦ op (g b) • τ b, fun b hb ↦ ⟨⟨?_, ?_⟩, ?_⟩,
    (continuous_op.comp_continuousOn hg).smul hτ⟩
  · exact (smul_mem_unitaryFrames_iff (hτU b)).2 (e.sphereCentralizer hJ₀ h₀ h₂ (u b)).property
  · -- By definition, `op (g b) • τ b` lies over the base point of `τ b`, and its frame is that of
    -- `τ b` composed with `g b` (`proj_smul`, `frame_smul_apply`).
    rw [mem_sectionFrames_iff]
    exact (congrArg (τ b).frame (e.sphereCentralizer_apply_zero hJ₀ h₀ h₂ (u b))).trans
      (LinearIsometryEquiv.apply_symm_apply _ _)
  · rw [proj_smul, hτp hb]

end Trivialization

/-! ### The circle reduction as a lift of the orthonormal frame bundle -/

section Lift

universe w

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))} {T : ∀ x, E x}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F E)) (hT₁ : ∀ x, ‖T x‖ = 1)

/-- **The unitary frames sending `e₀` to a unit section**, as a lift of the orthonormal frame
bundle along the unitary transformations of `(ℝ⁴, J₀)` fixing `e₀`, the circle of rotations of the
plane `⟨e₂, e₃⟩`: the reduction of the structure group from `U(2)` to `U(1)` given by a continuous
unit section `T` of a rank-four bundle with a continuous fibrewise orthogonal complex structure. -/
@[expose] def unitarySectionFrameLift :
    OrthonormalFrameLift F E 4
      ↥(Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0))
      ((euclideanLinearEquivHom ℝ (Fin 4)).comp
        (Subgroup.centralizer {J₀} ⊓
          MulAction.stabilizer
            (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0)).subtype) :=
  reductionLift <|
    isLocallyTrivialReduction_unitaryFrames_inter_sectionFrames hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁

@[simp]
theorem unitarySectionFrameLift_P :
    (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P =
      ReductionFiber (unitaryFrames F J J₀ ∩ sectionFrames F T (e 0)) :=
  (rfl)

/-- The frame of a point of the circle reduction is that unitary frame itself. -/
@[simp]
theorem unitarySectionFrameLift_toFrame
    (p : TotalSpace
      (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0) :
        Subgroup (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))))
      (ReductionFiber (unitaryFrames F J J₀ ∩ sectionFrames F T (e 0)))) :
    (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).toFrame p = ⟨p.proj, p.snd.val.frame⟩ :=
  (rfl)

end Lift

/-! ### The canonical `Spinᶜ` structure from the circle reduction -/

section SpinC

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))} {T : ∀ x, E x}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F E)) (hT₁ : ∀ x, ‖T x‖ = 1)

/-- **The `Spinᶜ` structure of the circle reduction**: the `Spinᶜ` structure induced from the
unitary frames sending `e₀` to the unit section `T` by the lift `TauCeti.unitarySectionSpinCLift`
of the circle to `Spinᶜ(4)`. It is equivalent to the canonical `Spinᶜ` structure of `J`
(`TauCeti.OrthonormalFrameBundle.unitarySectionSpinCStructureEquiv`). -/
@[expose] def unitarySectionSpinCStructure : SpinCStructure F E 4 :=
  (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).extendSpinC
    (unitarySectionSpinCLift hJ₀ e h₀ h₂) (continuous_unitarySectionSpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySectionSpinCLift hJ₀ e h₀ h₂)

/-- A frame of the circle reduction, as a unitary frame. -/
private def toUnitaryFrame {x : X}
    (p : (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P x) :
    (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x :=
  ⟨p.val, p.property.1⟩

/-- The point of the canonical `Spinᶜ` structure over a frame of the circle reduction. -/
private def toCanonicalSpinC (x : X)
    (p : (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P x :=
  canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ (toUnitaryFrame hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ p)

/-- `toUnitaryFrame` is equivariant along the inclusion of the circle into `U(ℝ⁴, J₀)`: both
sides are the frame of `p` composed with `g`. -/
private theorem toUnitaryFrame_smul {x : X}
    (p : (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P x)
    (g : (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0) :
      Subgroup (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))))) :
    toUnitaryFrame hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ (op g • p) =
      op (Subgroup.inclusion inf_le_left g) • toUnitaryFrame hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ p :=
  Subtype.ext (rfl)

private theorem toCanonicalSpinC_smul (x : X)
    (p : (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P x)
    (g : (Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0) :
      Subgroup (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))))) :
    toCanonicalSpinC hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ x (op g • p) =
      op (unitarySectionSpinCLift hJ₀ e h₀ h₂ g) •
        toCanonicalSpinC hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ x p := by
  rw [toCanonicalSpinC, toCanonicalSpinC, unitarySectionSpinCLift_apply,
    ← canonicalSpinCStructureInl_smul, toUnitaryFrame_smul]

private theorem continuous_toCanonicalSpinC :
    Continuous fun p : TotalSpace
        ↥(Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0))
        (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P ↦
      (⟨p.proj, toCanonicalSpinC hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ p.proj p.snd⟩ :
        TotalSpace (spinCGroup (realCliffordForm 4 0) _)
          (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P) := by
  -- Read on the sets of frames, the map to the unitary frames is the inclusion of the frames
  -- sending `e₀` to `T` into the unitary frames.
  have hincl : Continuous fun p : TotalSpace
        ↥(Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0))
        (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P ↦
      (⟨p.proj, toUnitaryFrame hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁ p.snd⟩ :
        TotalSpace (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF).P) :=
    by
    refine (Topology.IsInducing.subtypeVal.comp (reductionTotalSpaceHomeomorph
      (Subgroup.centralizer {J₀}) (unitaryFrames F J J₀)).isInducing).continuous_iff.2 ?_
    refine (continuous_coe_reductionTotalSpaceEquiv (H := Subgroup.centralizer {J₀} ⊓
        MulAction.stabilizer
          (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (e 0))
      (S := unitaryFrames F J J₀ ∩ sectionFrames F T (e 0))).congr fun p ↦ ?_
    simp only [Function.comp_def, coe_reductionTotalSpaceHomeomorph,
      coe_reductionTotalSpaceEquiv_apply]
    dsimp only [Function.comp, toUnitaryFrame]
  exact (continuous_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂).comp hincl

/-- **The canonical `Spinᶜ` structure from a unit section.** For a rank-four bundle with a
continuous fibrewise orthogonal complex structure `J` and a continuous unit section `T`, the
`Spinᶜ` structure induced from the unitary frames sending `e₀` to `T` by the lift of the circle
`TauCeti.unitarySectionSpinCLift` is equivalent to the canonical `Spinᶜ` structure of `J`, by
`[p, h] ↦ [p, 1] • h` (`unitarySectionSpinCStructureEquiv_toEquiv_mk`). -/
def unitarySectionSpinCStructureEquiv :
    (unitarySectionSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂) :=
  (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).extendSpinCEquivOfEquivariant
    (unitarySectionSpinCLift hJ₀ e h₀ h₂) (continuous_unitarySectionSpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySectionSpinCLift hJ₀ e h₀ h₂)
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂)
    (toCanonicalSpinC hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁)
    (toCanonicalSpinC_smul hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁)
    (continuous_toCanonicalSpinC hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁)
    fun x _ ↦ toFrame_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ x _

/-- The equivalence `unitarySectionSpinCStructureEquiv` sends the point `[p, h]` over a frame `p`
of the circle reduction to `[p, 1] • h`, where `[p, 1]` is the point of the canonical `Spinᶜ`
structure over the unitary frame `p`. -/
@[simp]
theorem unitarySectionSpinCStructureEquiv_toEquiv_mk (x : X)
    (p : (unitarySectionFrameLift hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).P x)
    (h : spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero) :
    (unitarySectionSpinCStructureEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ hT hT₁).toEquiv x
        (PrincipalBundle.Extend.mk (unitarySectionSpinCLift hJ₀ e h₀ h₂)
          (continuous_unitarySectionSpinCLift hJ₀ e h₀ h₂) p h) =
      op h • canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ ⟨p.val, p.property.1⟩ :=
  OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_mk _ _ _ _ _ _ _ _ _ x p h

end SpinC

end OrthonormalFrameBundle

end TauCeti

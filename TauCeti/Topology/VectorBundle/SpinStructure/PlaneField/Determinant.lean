/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.ExtendDeterminant
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic

/-!
# The determinant line of the `Spinᶜ` structure of an oriented plane field

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products and `R` a
continuous section of unit vectors, with plane field `ξ = R^⊥`. Its `Spinᶜ` structure `𝔰_ξ`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`) is the extension of the frames `P`
adapted to `R`, the positively oriented frames `(R, f₁, f₂)`, along the lift
`σ : SO(2) → Spinᶜ(3)` (`TauCeti.axisSpinCLift`, bundled as the continuous homomorphism
`TauCeti.axisSpinCLiftContinuousMonoidHom`). This file identifies the determinant line of `𝔰_ξ`
with the plane field `ξ`, regarded as a complex line by the rotation `f₁ ↦ f₂`.

**The associated line.** The determinant character of `σ` is the angle of the rotation
(`TauCeti.det_axisSpinCLift`), so the determinant line of `𝔰_ξ` is the line `P ×_{angle} ℂ`
associated to the adapted frames by the angle
(`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv`, with the action computed in
`TauCeti.toComplex_smul_axisSpinCLiftContinuousMonoidHom`), and the first Chern class of `𝔰_ξ` is
that of this line bundle
(`TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure`).

**The plane field.** An adapted frame `p` sends the plane `⟨e₁, e₂⟩` of `ℝ³`, read as `ℂ` through
`w ↦ Re w e₁ + Im w e₂` (`TauCeti.axisPlaneInclusion`), onto the plane `ξ_x = (ℝ R x)^⊥`, since it
is an isometry sending `e₀` to `R x`. Changing the frame by a rotation `g` about the first axis
turns `⟨e₁, e₂⟩` by the angle of `g` (`TauCeti.axisRotation_axisPlaneInclusion`), which is the
character defining `P ×_{angle} ℂ`. Hence `[p, w] ↦ p (Re w e₁ + Im w e₂)` is a well-defined real
linear isomorphism `P ×_{angle} ℂ ≃ ξ_x` on every fibre
(`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv`). It sends `[p, 1]` to `p e₁` and `[p, i]` to
`p e₂` (`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`), so multiplication by `i` is the
rotation of `ξ_x` carrying `p e₁` to `p e₂`, for every adapted frame `p`; with `(R, p e₁, p e₂)`
positively oriented, this is the complex structure of the oriented plane field. The comparison is
continuous on total spaces, with values in the total space of `E`
(`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDetEquiv`). Composing the two identifications,
the determinant line of `𝔰_ξ` is `ξ`
(`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`), by `[[p, 1], w] ↦ p (Re w e₁
+ Im w e₂)`.

The plane field `ξ` is not itself constructed here as a vector bundle; the comparison lands in its
fibres, the subspaces `(ℝ R x)^⊥` of `E x`, continuously in the total space of `E`. That `ξ` is a
subbundle of `E` is `TauCeti.hasLocalSubbundleFrames_orthogonal_span_singleton`. If `𝔰_ξ` is built
from the standard orientation of `ℝ³`, its first Chern class is the Euler class of `ξ`
(`TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure_eq_orthogonalEulerClass`);
for the opposite orientation it is minus the Euler class
(`TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure_neg_orientation`). Both
are in `TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.FirstChernClass`.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv`: the fibrewise identification of
  the determinant line of the `Spinᶜ` structure of a plane field with `P ×_{angle} ℂ`.
* `TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv`: the isomorphism `P ×_{angle} ℂ ≃ ξ_x`,
  `[p, w] ↦ p (Re w e₁ + Im w e₂)`.
* `TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`: the isomorphism of the
  determinant line of the `Spinᶜ` structure of the plane field with `ξ_x`.

## Main results

* `TauCeti.toComplex_smul_axisSpinCLiftContinuousMonoidHom`: a rotation about the first axis acts
  on the model of `P ×_{angle} ℂ` by its angle.
* `TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure`: the first Chern class
  of the `Spinᶜ` structure of the plane field is that of `P ×_{angle} ℂ`.
* `TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`,
  `TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane_mk_inl`: the formulas
  `[p, w] ↦ p (Re w e₁ + Im w e₂)` and `[[p, 1], w] ↦ p (Re w e₁ + Im w e₂)`, with the inverse
  `TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_symm_apply`.
* `TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_I_smul_mk`: multiplication by `i` is the
  quarter turn of the plane carrying `p e₁` to `p e₂`.
* `TauCeti.OrthonormalFrameBundle.continuous_planeFieldDetEquiv`,
  `TauCeti.OrthonormalFrameBundle.continuous_planeFieldDeterminantLineEquivPlane`: continuity on
  total spaces.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field,
  whose determinant line is the plane field).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **The determinant character of the plane lift is the angle**: a rotation `g` about the first
axis acts on the model of `P ×_{angle} ℂ` by multiplication by its angle. -/
theorem toComplex_smul_axisSpinCLiftContinuousMonoidHom (g : axisRotationGroup)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    SpinCStructure.LiftDeterminantModel.toComplex (g • w) =
      (axisRotationAngle g : ℂ) * SpinCStructure.LiftDeterminantModel.toComplex w := by
  rw [SpinCStructure.LiftDeterminantModel.toComplex_smul, axisSpinCLiftContinuousMonoidHom_apply,
    det_axisSpinCLift]

namespace OrthonormalFrameBundle

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)

/-! ### The determinant line as the line associated by the angle -/

/-- **The determinant line of the `Spinᶜ` structure of a plane field**, at a fibre: it is
identified with the line `P ×_{angle} ℂ` associated to the adapted frames `P` by the angle, by
`[[p, 1], w] ↦ [p, w]` (`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv_mk_inl`). -/
def planeFieldDeterminantLineEquiv (x : X) :
    (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine x ≃L[ℂ]
      AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift x

/-- The identification of determinant lines sends `[[p, 1], w]` to `[p, w]`. -/
@[simp]
theorem planeFieldDeterminantLineEquiv_mk_inl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (w : SpinCStructure.DeterminantModel 3) :
    planeFieldDeterminantLineEquiv s o hR hR₁ hF x
        (AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p) w) =
      AssociatedBundle.mk _ p
        (SpinCStructure.LiftDeterminantModel.ofDeterminantModel
          axisSpinCLiftContinuousMonoidHom w) :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv_mk_inl
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift p w

/-- The inverse identification of determinant lines sends `[p, w]` to `[[p, 1], w]`. -/
@[simp]
theorem planeFieldDeterminantLineEquiv_symm_mk {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDeterminantLineEquiv s o hR hR₁ hF x).symm (AssociatedBundle.mk _ p w) =
      AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p)
        ((SpinCStructure.LiftDeterminantModel.ofDeterminantModel
          axisSpinCLiftContinuousMonoidHom).symm w) :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv_symm_mk
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift p w

/-- **The identification of determinant lines is continuous** on total spaces. -/
theorem continuous_planeFieldDeterminantLineEquiv :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 3)
        (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine ↦
      TotalSpace.mk' (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        v.proj (planeFieldDeterminantLineEquiv s o hR hR₁ hF v.proj v.snd) :=
  (planeFieldFrameLift s o hR hR₁ hF).continuous_determinantLineExtendSpinCEquiv
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift

/-- **The first Chern class of the `Spinᶜ` structure of a plane field** is the first Chern class
of the line bundle `P ×_{angle} ℂ` associated to the adapted frames by the angle. -/
theorem firstChernClass_planeFieldSpinCStructure :
    (planeFieldSpinCStructure s o hR hR₁ hF).firstChernClass =
      lineFirstChernClass (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        (AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
          (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom))
        (SpinCStructure.LiftDeterminantModel.finrank_eq_one _) :=
  (planeFieldFrameLift s o hR hR₁ hF).firstChernClass_extendSpinC
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift

/-! ### The line associated by the angle is the plane field -/

variable {s o hR hR₁ hF}

/-- **An adapted frame changes on the plane by the angle**: the image of
`Re w e₁ + Im w e₂` under the frame `p • g` is the image of `Re (z w) e₁ + Im (z w) e₂` under `p`,
where `z` is the angle of `g`. -/
theorem frame_smul_axisPlaneInclusion {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (g : axisRotationGroup) (w : ℂ) :
    (op g • p).val.frame (axisPlaneInclusion w) =
      p.val.frame (axisPlaneInclusion (axisRotationAngle g * w)) := by
  rw [← axisRotation_axisPlaneInclusion]
  -- The fibre `P x` is the reduction fibre only up to unfolding `planeFieldFrameLift`
  -- (`planeFieldFrameLift_P`), so `rw` cannot see the subgroup action: `g` acts on adapted frames
  -- as an orthogonal transformation (`ReductionFiber.val_smul`), which precomposes the frame with
  -- `g` (`Fiber.frame_smul_apply`).
  exact (congrArg (·.frame (axisPlaneInclusion w)) (ReductionFiber.val_smul (op g) p)).trans
    (Fiber.frame_smul_apply _ _ _)

/-- **An adapted frame reads orthogonality to `R x` as orthogonality to `e₀`**: since the frame
is an isometry sending `e₀` to `R x`, a vector `v` is orthogonal to `R x` exactly when `p⁻¹ v` is
orthogonal to `e₀`. -/
theorem planeFieldFrameLift_frame_symm_mem_orthogonal_iff {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (v : E x) :
    p.val.frame.symm v ∈ (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ ↔ v ∈ (ℝ ∙ R x)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF p,
    LinearIsometryEquiv.inner_map_eq_flip]

/-- **An adapted frame carries the plane `⟨e₁, e₂⟩` onto the plane field**: the image of
`Re w e₁ + Im w e₂` under an adapted frame at `x` is orthogonal to `R x`, and every vector
orthogonal to `R x` is such an image. -/
theorem mem_orthogonal_iff_exists_frame_axisPlaneInclusion {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (v : E x) :
    v ∈ (ℝ ∙ R x)ᗮ ↔ ∃ w, p.val.frame (axisPlaneInclusion w) = v := by
  rw [← planeFieldFrameLift_frame_symm_mem_orthogonal_iff p, ← range_axisPlaneInclusion,
    LinearMap.mem_range]
  exact exists_congr fun w ↦ p.val.frame.eq_symm_apply

variable (s o hR hR₁ hF) in
/-- The real linear map `[p, w] ↦ p (Re w e₁ + Im w e₂)` from `P ×_{angle} ℂ` to `E x`, descended
from the frames (`planeFieldDetLinearMap_mk`). -/
private def planeFieldDetLinearMap (x : X) :
    AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x →ₗ[ℝ] E x :=
  AssociatedBundle.descendLinearMap ℂ axisRotationGroup _ fun p ↦
    p.val.frame.toLinearEquiv.toLinearMap ∘ₗ (axisPlaneInclusion : ℂ →ₗ[ℝ] ℝ³) ∘ₗ
      (SpinCStructure.LiftDeterminantModel.toComplex (σ := axisSpinCLiftContinuousMonoidHom)
        |>.toLinearEquiv.toLinearMap.restrictScalars ℝ)

/-- The comparison sends `[p, w]` to `p (Re w e₁ + Im w e₂)`, in every adapted frame `p`. -/
private theorem planeFieldDetLinearMap_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    planeFieldDetLinearMap s o hR hR₁ hF x (AssociatedBundle.mk _ p w) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  refine AssociatedBundle.descendLinearMap_mk (fun q g w ↦ ?_) p w
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe]
  rw [toComplex_smul_axisSpinCLiftContinuousMonoidHom, frame_smul_axisPlaneInclusion]

/-- The comparison is injective: frames and `axisPlaneInclusion` are injective. -/
private theorem planeFieldDetLinearMap_injective (x : X) :
    Function.Injective (planeFieldDetLinearMap s o hR hR₁ hF x) :=
  AssociatedBundle.descendLinearMap_injective fun p ↦ p.val.frame.injective.comp
    (axisPlaneInclusion_injective.comp SpinCStructure.LiftDeterminantModel.toComplex.injective)

/-- The image of the comparison is the plane `(ℝ R x)^⊥`. -/
private theorem range_planeFieldDetLinearMap (x : X) :
    LinearMap.range (planeFieldDetLinearMap s o hR hR₁ hF x) = (ℝ ∙ R x)ᗮ := by
  ext v
  let p₀ : (planeFieldFrameLift s o hR hR₁ hF).P x := Classical.arbitrary _
  rw [LinearMap.mem_range, mem_orthogonal_iff_exists_frame_axisPlaneInclusion p₀]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk u
    rw [planeFieldDetLinearMap_mk, ← (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p₀ _)]
    exact (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p _).2 ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨AssociatedBundle.mk _ p₀ (SpinCStructure.LiftDeterminantModel.toComplex.symm w), ?_⟩
    rw [planeFieldDetLinearMap_mk, LinearIsometryEquiv.apply_symm_apply]

variable (s o hR hR₁ hF) in
/-- **The line `P ×_{angle} ℂ` is the plane field** `ξ = R^⊥`, at a fibre: the real linear
isomorphism onto `(ℝ R x)^⊥` sending `[p, w]` to `p (Re w e₁ + Im w e₂)` in every adapted frame
`p` (`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`). -/
def planeFieldDetEquiv (x : X) :
    AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x ≃ₗ[ℝ]
      (ℝ ∙ R x)ᗮ :=
  (LinearEquiv.ofInjective _ (planeFieldDetLinearMap_injective x)).trans
    (LinearEquiv.ofEq _ _ (range_planeFieldDetLinearMap x))

/-- **The plane-field comparison** sends `[p, w]` to `p (Re w e₁ + Im w e₂)`; in particular it
sends `[p, 1]` to `p e₁` and `[p, i]` to `p e₂`, so multiplication by `i` is the rotation of the
plane carrying `p e₁` to `p e₂`. -/
@[simp]
theorem planeFieldDetEquiv_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDetEquiv s o hR hR₁ hF x (AssociatedBundle.mk _ p w) : E x) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  simp [planeFieldDetEquiv, planeFieldDetLinearMap_mk]

/-- **The inverse of the plane-field comparison** reads a vector `v` of the plane `(ℝ R x)^⊥` in
an adapted frame `p`: it is `[p, a + b i]`, where `a` and `b` are the `e₁`- and `e₂`-coordinates of
`p⁻¹ v`. -/
theorem planeFieldDetEquiv_symm_apply {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (v : (ℝ ∙ R x)ᗮ) :
    (planeFieldDetEquiv s o hR hR₁ hF x).symm v =
      AssociatedBundle.mk _ p (SpinCStructure.LiftDeterminantModel.toComplex.symm
        ⟨p.val.frame.symm v 1, p.val.frame.symm v 2⟩) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  obtain ⟨w, hw⟩ := (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p v).1 v.property
  rw [planeFieldDetEquiv_mk, LinearIsometryEquiv.apply_symm_apply, ← hw,
    LinearIsometryEquiv.symm_apply_apply]
  simp

/-- **Multiplication by `i` on the line `P ×_{angle} ℂ` is the quarter turn of the plane field**:
for every adapted frame `p`, if `[p, w]` goes to `p (a e₁ + b e₂)` then `i [p, w]` goes to
`p (-b e₁ + a e₂)`. -/
theorem planeFieldDetEquiv_I_smul_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDetEquiv s o hR hR₁ hF x (Complex.I • AssociatedBundle.mk _ p w) : E x) =
      p.val.frame (axisPlaneInclusion
        (Complex.I * SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  rw [← AssociatedBundle.mk_smul_scalar, planeFieldDetEquiv_mk, LinearIsometryEquiv.map_smul,
    smul_eq_mul]

/-- **The plane-field comparison is continuous** on total spaces, with values in the total space
of `E`. -/
theorem continuous_planeFieldDetEquiv :
    Continuous fun v : TotalSpace
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        (AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
          (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)) ↦
      TotalSpace.mk' F v.proj (planeFieldDetEquiv s o hR hR₁ hF v.proj v.snd : E v.proj) := by
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk _ _ _).isQuotientMap.continuous_iff.2
    ?_
  have hframe : Continuous fun q : TotalSpace axisRotationGroup
      (planeFieldFrameLift s o hR hR₁ hF).P × ℝ³ ↦
        TotalSpace.mk' F q.1.proj (q.1.snd.val.frame q.2) :=
    continuous_totalSpaceMk_frame_apply.comp
      (((planeFieldFrameLift s o hR hR₁ hF).continuous_toFrame.comp continuous_fst).prodMk
        continuous_snd)
  refine (hframe.comp (continuous_fst.prodMk (axisPlaneInclusion.continuous.comp
    (SpinCStructure.LiftDeterminantModel.toComplex.continuous.comp continuous_snd)))).congr
    fun q ↦ ?_
  simp [planeFieldDetEquiv_mk]

/-! ### The determinant line is the plane field -/

variable (s o hR hR₁ hF) in
/-- **The determinant line of the `Spinᶜ` structure of a plane field is the plane field**
`ξ = R^⊥`, at a fibre: the real linear isomorphism onto `(ℝ R x)^⊥` sending `[[p, 1], w]` to
`p (Re w e₁ + Im w e₂)` for every adapted frame `p`
(`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane_mk_inl`). It is continuous on
total spaces (`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDeterminantLineEquivPlane`). -/
def planeFieldDeterminantLineEquivPlane (x : X) :
    (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine x ≃ₗ[ℝ] (ℝ ∙ R x)ᗮ :=
  ((planeFieldDeterminantLineEquiv s o hR hR₁ hF x).toLinearEquiv.restrictScalars ℝ).trans
    (planeFieldDetEquiv s o hR hR₁ hF x)

/-- The determinant line comparison sends `[[p, 1], w]` to `p (Re w e₁ + Im w e₂)`. -/
@[simp]
theorem planeFieldDeterminantLineEquivPlane_mk_inl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (w : SpinCStructure.DeterminantModel 3) :
    (planeFieldDeterminantLineEquivPlane s o hR hR₁ hF x
        (AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p) w) : E x) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.DeterminantModel.toComplex w)) := by
  simp [planeFieldDeterminantLineEquivPlane]

/-- **The determinant line comparison is continuous** on total spaces, with values in the total
space of `E`. -/
theorem continuous_planeFieldDeterminantLineEquivPlane :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 3)
        (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine ↦
      TotalSpace.mk' F v.proj (planeFieldDeterminantLineEquivPlane s o hR hR₁ hF v.proj v.snd :
        E v.proj) :=
  continuous_planeFieldDetEquiv.comp (continuous_planeFieldDeterminantLineEquiv s o hR hR₁ hF)

end OrthonormalFrameBundle

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.StabilizedAxisLift
public import TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.Stabilization

/-!
# The stabilized `Spinᶜ` structure of a plane field is the canonical one

Let `E → X` be an oriented rank-three bundle with fibre inner products and a continuous section `R`
of unit vectors, so that `ξ = R^⊥` is an oriented plane field, and let `E' → X` be a rank-four
bundle with fibre inner products, a continuous fibrewise orthogonal complex structure `J` and a
continuous section `T` of unit vectors. Let `ι x : E x → E' x` be continuous fibrewise linear
isometries onto the orthogonal complement of `T`, with

* `J T = ι R`, and
* `J (ι f₁) = ι f₂` for every positively oriented orthonormal frame `(R, f₁, f₂)` of `E`,

so that `J` turns `ι ξ` by a right angle in the orientation of `ξ`. This is the situation of
`X = S¹ × Y` with the product metric, `T = ∂ₛ`, `E` the pulled-back tangent bundle of an oriented
Riemannian three-manifold `Y` with a unit vector field `R`, and the almost complex structure with
`J ∂ₛ = R` that rotates the plane field positively.

Then `E'` carries two `Spinᶜ` structures: the canonical `Spinᶜ` structure of `J`
(`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`), induced from the unitary frames by the
lift `U(2) → Spinᶜ(4)`, and the stabilization (`TauCeti.SpinCStructure.stabilize`) by the line
`ℝ T` of the `Spinᶜ` structure of the plane field
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`), induced from the frames `(R, f₁, f₂)`
adapted to `R` by the lift `SO(2) → Spinᶜ(3)`. They have the same determinant line, but that alone
does not identify them. This file proves that they are equivalent
(`TauCeti.OrthonormalFrameBundle.stabilizedPlaneFieldSpinCStructureEquiv`).

**The frames.** The stabilization of an adapted frame `(R, f₁, f₂)` is the frame
`(T, ι R, ι f₁, ι f₂) = (T, J T, ι f₁, J ι f₁)` of `E'`, which is unitary for `J` and the model
complex structure `J₀` on `ℝ⁴` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`
(`TauCeti.OrthonormalFrameBundle.stabilize_mem_unitaryFrames`). A rotation `g` of the plane
`⟨e₁, e₂⟩` of `ℝ³` acts on these frames through its stabilization `1 ⊕ g`, a unitary
transformation of `(ℝ⁴, J₀)` (`TauCeti.stabilizedAxisRotation`).

**The lifts.** On structure groups the two `Spinᶜ` lifts agree: the stabilization
`Spinᶜ(3) → Spinᶜ(4)` of the plane-field lift `exp(iθ) ↦ [exp(θ e₂e₁ / 2), exp(iθ / 2)]` is the
canonical lift of `1 ⊕ g` (`TauCeti.realCliffordSpinCFirstInclusion_axisSpinCLift`). Hence
`[[p, 1], 1] ↦ [stabilized p, 1]` extends to an equivalence of the two `Spinᶜ` structures, by the
universal property of the extension of structure group
(`TauCeti.OrthonormalFrameLift.extendSpinCEquivOfEquivariant`), applied once to compare the
stabilization with the extension of the stabilized adapted frames along `SO(2) → Spinᶜ(4)`, and
once to compare that extension with the canonical structure.

**Pulled-back plane fields.** The plane field `ξ` lives on the bundle `E` over the same base as
`E'`; for `X = S¹ × Y` this is the pulled-back tangent bundle of `Y`. When `E = f *ᵖ E₀` is
pulled back along a continuous map `f`, with the pulled-back section and orientation, the
plane-field structure of `E` is the pullback of the plane-field structure of `E₀`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructurePullbackEquiv`). Stabilizing that
equivalence and composing gives the comparison on the base of `E₀`: the canonical `Spinᶜ`
structure of `J` is equivalent to the stabilization of the pullback along `f` of the `Spinᶜ`
structure of the plane field of `E₀`
(`TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv`). For the
projection `f : S¹ × Y → Y` this is the statement that the canonical `Spinᶜ` structure of the
almost complex structure with `J ∂ₛ = R` is the stabilization of the pullback of the `Spinᶜ`
structure of the oriented plane field `R^⊥` of `Y`.

When the rank-four bundle, its unit section `T` and the isometries `ι` are pulled back from the
base of `E` as well, stabilization commutes with the pullback
(`TauCeti.SpinCStructure.stabilizePullbackEquiv`), and the canonical `Spinᶜ` structure of `J` is
equivalent to the pullback of the stabilized `Spinᶜ` structure of the plane field
(`TauCeti.OrthonormalFrameBundle.pullbackStabilizedPlaneFieldSpinCStructureEquiv`). Only `J` lives
on the new base. For `S¹ × Y` this applies once the tangent bundle of `S¹ × Y`, with `∂ₛ`, is read
as the pullback of `ℝ ⊕ TY`, with the unit of the trivial line; that identification of bundles is
not made here.

## Main results

* `TauCeti.OrthonormalFrameBundle.stabilize_mem_unitaryFrames`: the stabilization of a frame
  `(R, f₁, f₂)` with `J T = ι R` and `J ι f₁ = ι f₂` is unitary.
* `TauCeti.OrthonormalFrameBundle.stabilizedPlaneFieldSpinCStructureEquiv`: the stabilized
  `Spinᶜ` structure of the plane field is equivalent to the canonical `Spinᶜ` structure of `J`.
* `TauCeti.OrthonormalFrameBundle.stabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl`: the
  equivalence sends `[[p, 1], 1]` to the point `[q, 1]` over the stabilized unitary frame `q` of
  `p`.
* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv`: for a bundle
  pulled back along `f`, the stabilized pullback of the `Spinᶜ` structure of the plane field is
  equivalent to the canonical `Spinᶜ` structure of `J`.
* `TauCeti.OrthonormalFrameBundle.stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  this equivalence sends `[[p, 1], 1]` to the point `[q, 1]` over the stabilized unitary frame `q`
  of the adapted frame `p`.
* `TauCeti.OrthonormalFrameBundle.pullbackStabilizedPlaneFieldSpinCStructureEquiv`: when the
  rank-four bundle, `T` and `ι` are pulled back too, the pullback of the stabilized `Spinᶜ`
  structure of the plane field is equivalent to the canonical `Spinᶜ` structure of `J`.
* `TauCeti.OrthonormalFrameBundle.pullbackStabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl`:
  this equivalence sends `[[p, 1], 1]` to the point `[q, 1]` over the stabilized unitary frame `q`
  of the adapted frame `p`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field and
  of an almost complex structure).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite
open scoped InnerProductSpace

universe w

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

namespace OrthonormalFrameBundle

/-! ### The stabilized adapted frames are unitary -/

section Unitary

variable {X : Type*} {F : Type*} {E : X → Type w} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace X] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {E' : X → Type w} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] {J : ∀ x, E' x ≃ₗᵢ[ℝ] E' x} {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)} {R : ∀ x, E x}
  {T : ∀ x, E' x} {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}

/-- **The stabilized adapted frames are unitary.** Let `J` be a fibrewise complex structure on
`E'`, `T` a section of unit vectors of `E'` and `ι` fibrewise linear isometries from `E` with
ranges orthogonal to `T`, with `J T = ι R`. If an orthonormal frame `φ` of `E x` sends `e₀` to
`R x` and `J (ι (φ e₁)) = ι (φ e₂)`, then its stabilization `(T, ι R, ι (φ e₁), ι (φ e₂))` is a
unitary frame for `J` and the model complex structure `J₀` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`. -/
theorem stabilize_mem_unitaryFrames (hJ₂ : ∀ x v, J x (J x v) = -v)
    (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
    (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
      EuclideanSpace.basisFun (Fin 4) ℝ 1)
    (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
      EuclideanSpace.basisFun (Fin 4) ℝ 3)
    (hT₁ : ∀ x, ‖T x‖ = 1) (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) (hF' : finrank ℝ F' = 4)
    (hJT : ∀ x, J x (T x) = ι x (R x)) {x : X} (φ : ℝ³ ≃ₗᵢ[ℝ] E x)
    (hφ₀ : φ (EuclideanSpace.single 0 1) = R x)
    (hφJ : J x (ι x (φ (EuclideanSpace.single 1 1))) = ι x (φ (EuclideanSpace.single 2 1))) :
    stabilize (F := F) hT₁ hTι hF' ⟨x, φ⟩ ∈ unitaryFrames F' J J₀ := by
  set q := stabilize (F := F) hT₁ hTι hF' ⟨x, φ⟩
  -- The stabilized frame is `(T, ι R, ι (φ e₁), ι (φ e₂))`.
  have e₀ : q.frame (EuclideanSpace.single 0 1) = T x := stabilize_frame_single_zero _ _ _ _
  have e₁ : q.frame (EuclideanSpace.single 1 1) = ι x (R x) := by
    rw [← hφ₀]
    exact stabilize_frame_single_succ (F := F) hT₁ hTι hF' ⟨x, φ⟩ 0
  have e₂ : q.frame (EuclideanSpace.single 2 1) = ι x (φ (EuclideanSpace.single 1 1)) :=
    stabilize_frame_single_succ (F := F) hT₁ hTι hF' ⟨x, φ⟩ 1
  have e₃ : q.frame (EuclideanSpace.single 3 1) = ι x (φ (EuclideanSpace.single 2 1)) :=
    stabilize_frame_single_succ (F := F) hT₁ hTι hF' ⟨x, φ⟩ 2
  -- The model complex structure `J₀` on the standard basis.
  simp only [EuclideanSpace.basisFun_apply] at h₀ h₂
  have h₁ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 1 1) = -EuclideanSpace.single 0 1 := by
    rw [← h₀, hJ₀]
  have h₃ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 3 1) = -EuclideanSpace.single 2 1 := by
    rw [← h₂, hJ₀]
  -- `q ∘ J₀ = J ∘ q` on the standard basis.
  have c₀ : q.frame ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 0 1)) =
      J x (q.frame (EuclideanSpace.single 0 1)) := by
    rw [h₀, e₁, e₀, hJT]
  have c₁ : q.frame ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 1 1)) =
      J x (q.frame (EuclideanSpace.single 1 1)) := by
    rw [h₁, map_neg, e₀, e₁, ← hJT, hJ₂]
    -- The fibre of `q` is `E' x` once `q` is unfolded.
    rfl
  have c₂ : q.frame ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 2 1)) =
      J x (q.frame (EuclideanSpace.single 2 1)) := by
    rw [h₂, e₃, e₂, hφJ]
  have c₃ : q.frame ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.single 3 1)) =
      J x (q.frame (EuclideanSpace.single 3 1)) := by
    rw [h₃, map_neg, e₂, e₃, ← hφJ, hJ₂]
    -- The fibre of `q` is `E' x` once `q` is unfolded.
    rfl
  -- Both `q ∘ J₀` and `J ∘ q` are linear, so they agree everywhere.
  have key : q.frame.toLinearMap ∘ₗ (J₀ : ℝ⁴ →L[ℝ] ℝ⁴).toLinearMap =
      (J x).toLinearMap ∘ₗ q.frame.toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.coe_comp,
      Function.comp_apply]
    fin_cases i
    exacts [c₀, c₁, c₂, c₃]
  exact mem_unitaryFrames_iff.2 fun v ↦ LinearMap.congr_fun key v

end Unitary

/-! ### The equivalence with the canonical `Spinᶜ` structure -/

section SpinC

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E']
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)
  {J : ∀ x, E' x ≃ₗᵢ[ℝ] E' x}
  (hJ : Continuous fun v : TotalSpace F' E' ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F' E'))
  (hJ₂ : ∀ x v, J x (J x v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (hF' : finrank ℝ F' = 4)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  {T : ∀ x, E' x} (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E')) (hT₁ : ∀ x, ‖T x‖ = 1)
  {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}
  (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))
  (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) (hJT : ∀ x, J x (T x) = ι x (R x))
  (hJι : ∀ x (φ : ℝ³ ≃ₗᵢ[ℝ] E x), φ (EuclideanSpace.single 0 1) = R x →
    Orientation.map (Fin 3) φ.toLinearEquiv o = s x →
      J x (ι x (φ (EuclideanSpace.single 1 1))) = ι x (φ (EuclideanSpace.single 2 1)))

/-- **The stabilized frame of an adapted frame**, as a unitary frame: the frame
`(T, ι R, ι f₁, ι f₂)` of `E'` built from a positively oriented frame `(R, f₁, f₂)` of `E` adapted
to `R`. -/
def stabilizedPlaneFieldUnitaryFrame {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (unitaryFrameLift hJ hJ₂ hJ₀ hF').P x :=
  ⟨.ofFrame (stabilize (F := F) hT₁ hTι hF' ⟨x, p.val.frame⟩).frame,
    stabilize_mem_unitaryFrames hJ₂ hJ₀ h₀ h₂ hT₁ hTι hF' hJT p.val.frame
      (planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF p)
      (hJι x _ (planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF p)
        (orientation_map_planeFieldFrameLift_frame s o hR hR₁ hF p))⟩

/-- The frame of `stabilizedPlaneFieldUnitaryFrame p` is the stabilization of the adapted
frame `p`. -/
@[simp]
theorem stabilizedPlaneFieldUnitaryFrame_frame {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι
        p).val.frame =
      (stabilize (F := F) hT₁ hTι hF' ⟨x, p.val.frame⟩).frame :=
  (rfl)

/-- `stabilizedPlaneFieldUnitaryFrame` is equivariant along the stabilization
`g ↦ 1 ⊕ g` of the rotations about the first axis into the unitary group of `(ℝ⁴, J₀)`. -/
theorem stabilizedPlaneFieldUnitaryFrame_smul {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (g : axisRotationGroup) :
    stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι
        (op g • p) =
      op (stabilizedAxisRotation hJ₀ h₀ h₂ g) •
        stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι p := by
  have h := stabilize_smul (F := F) hT₁ hTι hF' (g : unitary (ℝ³ →L[ℝ] ℝ³)) ⟨x, p.val.frame⟩
  rw [← coe_stabilizedAxisRotation_apply hJ₀ h₀ h₂] at h
  exact Subtype.ext (congrArg Fiber.ofFrame (mk_eq_mk_iff.1 h))

include hT hι in
/-- **The stabilized unitary frames depend continuously on the adapted frames**: the map
`p ↦ stabilizedPlaneFieldUnitaryFrame p` of total spaces is continuous. -/
theorem continuous_stabilizedPlaneFieldUnitaryFrame :
    Continuous fun p : TotalSpace axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P ↦
      (⟨p.proj, stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT
          hJι p.snd⟩ :
        TotalSpace (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF').P) := by
  -- Read on the sets of frames, the map is the stabilization of the adapted frames.
  refine (Topology.IsInducing.subtypeVal.comp (reductionTotalSpaceHomeomorph
    (Subgroup.centralizer {J₀}) (unitaryFrames F' J J₀)).isInducing).continuous_iff.2 ?_
  refine ((continuous_stabilize (F := F) hT₁ hTι hF' hT hι).comp
    (planeFieldFrameLift s o hR hR₁ hF).continuous_toFrame).congr fun p ↦ ?_
  simp only [Function.comp_def, coe_reductionTotalSpaceHomeomorph,
    coe_reductionTotalSpaceEquiv_apply]
  -- The fibres `(unitaryFrameLift …).P` and `ReductionFiber (unitaryFrames …)` agree only after
  -- unfolding, so `stabilizedPlaneFieldUnitaryFrame_frame` cannot rewrite this goal; `rfl` unfolds
  -- `stabilizedPlaneFieldUnitaryFrame`, `Fiber.ofFrame` and the frame map of the adapted lift.
  rfl

/-- The rotation of the stabilized plane-field lift `SO(2) → Spinᶜ(3) → Spinᶜ(4)` fixes the first
coordinate and rotates the others as the rotation of `ℝ³`. -/
private theorem toSpecialOrthogonal_stabilizedAxisSpinCLift_cons (g : axisRotationGroup) (r : ℝ)
    (v : Fin 3 → ℝ) :
    ((((QuadraticMap.specialOrthogonalGroup (realCliffordForm (3 + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (3 + 1) 0) _)).comp
          ((realCliffordSpinCFirstInclusion 3).comp axisSpinCLift)) g) (Fin.cons r v) =
      Fin.cons r (((euclideanLinearEquivHom ℝ (Fin 3)).comp axisRotationGroup.subtype) g v) := by
  have h := DFunLike.congr_fun toSpecialOrthogonal_comp_axisSpinCLift g
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at h ⊢
  rw [toSpecialOrthogonal_realCliffordSpinCFirstInclusion_cons, h]

/-- The adapted frames of the plane field, stabilized by `T`, as a lift of the orthonormal frame
bundle of `E'` along `SO(2) → Spinᶜ(4) → SO(4)`. -/
private def stabilizedPlaneFieldFrameLift :
    OrthonormalFrameLift F' E' (3 + 1) axisRotationGroup
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm (3 + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (3 + 1) 0) _)).comp
          ((realCliffordSpinCFirstInclusion 3).comp axisSpinCLift)) :=
  (planeFieldFrameLift s o hR hR₁ hF).stabilize hT₁ hTι hF'
    toSpecialOrthogonal_stabilizedAxisSpinCLift_cons hT hι

/-- The `Spinᶜ` structure induced from the stabilized adapted frames by `SO(2) → Spinᶜ(4)`. -/
private def stabilizedPlaneFieldSpinC : SpinCStructure F' E' (3 + 1) :=
  (stabilizedPlaneFieldFrameLift s o hR hR₁ hF hF' hT hT₁ hι hTι).extendSpinC
    ((realCliffordSpinCFirstInclusion 3).comp axisSpinCLift)
    ((continuous_realCliffordSpinCFirstInclusion 3).comp continuous_axisSpinCLift) rfl

/-- The `Spinᶜ` structure induced from the stabilized adapted frames is the canonical `Spinᶜ`
structure of `J`, by `[p, 1] ↦ [stabilized p, 1]`. -/
private def stabilizedPlaneFieldSpinCEquivCanonical :
    (stabilizedPlaneFieldSpinC s o hR hR₁ hF hF' hT hT₁ hι hTι).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF' (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  (stabilizedPlaneFieldFrameLift s o hR hR₁ hF hF' hT hT₁ hι hTι).extendSpinCEquivOfEquivariant
    _ _ rfl _
    (fun _ p ↦ canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂
      (stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι p))
    (fun _ p g ↦ by
      have h := canonicalSpinCStructureInl_smul hJ hJ₂ hJ₀ hF' _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι p)
        (stabilizedAxisRotation hJ₀ h₀ h₂ g)
      rw [← realCliffordSpinCFirstInclusion_axisSpinCLift hJ₀ h₀ h₂] at h
      exact (congrArg (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂)
        (stabilizedPlaneFieldUnitaryFrame_smul s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι
          p g)).trans h)
    ((continuous_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂).comp
      (continuous_stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT hT₁ hι hTι
        hJT hJι))
    -- The frame of `[q, 1]` is the stabilized frame `q`, by definition the stabilization of `p`.
    (fun x p ↦ (toFrame_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂ x _).trans rfl)

/-- The `Spinᶜ` structure induced from the stabilized adapted frames is the stabilization of the
`Spinᶜ` structure of the plane field, by `[p, 1] ↦ [[p, 1], 1]`. -/
private def stabilizedPlaneFieldSpinCEquivStabilize :
    (stabilizedPlaneFieldSpinC s o hR hR₁ hF hF' hT hT₁ hι hTι).Equiv
      ((planeFieldSpinCStructure s o hR hR₁ hF).stabilize hT₁ hTι hF' hT hι) :=
  (stabilizedPlaneFieldFrameLift s o hR hR₁ hF hF' hT hT₁ hι hTι).extendSpinCEquivOfEquivariant
    _ _ rfl _
    (fun _ p ↦ PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion 3)
      (continuous_realCliffordSpinCFirstInclusion 3) (planeFieldSpinCStructureInl s o hR hR₁ hF p))
    (fun _ p g ↦ (congrArg (PrincipalBundle.Extend.inl _ _)
      (planeFieldSpinCStructureInl_smul s o hR hR₁ hF p g)).trans
        (PrincipalBundle.Extend.inl_smul _ _ _ _))
    ((PrincipalBundle.Extend.continuous_inl (planeFieldSpinCStructure s o hR hR₁ hF).P _
      (continuous_realCliffordSpinCFirstInclusion 3)).comp
        (continuous_planeFieldSpinCStructureInl s o hR hR₁ hF))
    (fun x p ↦ (SpinCStructure.toFrame_stabilize_inl hT₁ hTι hF' hT hι _ x _).trans
      (congrArg (stabilize hT₁ hTι hF') (toFrame_planeFieldSpinCStructureInl s o hR hR₁ hF x p)))

/-- **The stabilized `Spinᶜ` structure of a plane field is the canonical `Spinᶜ` structure.** Let
`E` be an oriented rank-three bundle with a continuous unit section `R` and `E'` a rank-four bundle
with a continuous orthogonal complex structure `J`, a continuous unit section `T` and continuous
fibrewise linear isometries `ι : E → E'` onto the orthogonal complement of `T`, with `J T = ι R` and
`J (ι f₁) = ι f₂` for the positively oriented frames `(R, f₁, f₂)`. Then the stabilization by
`ℝ T` of the `Spinᶜ` structure of the oriented plane field `R^⊥` is equivalent to the canonical
`Spinᶜ` structure of `J`, for the model complex structure `J₀` with `J₀ e₀ = e₁` and
`J₀ e₂ = e₃`. The equivalence sends `[[p, 1], 1]` to the point `[q, 1]` over the stabilized
unitary frame `q = (T, ι R, ι f₁, ι f₂)` of an adapted frame `p = (R, f₁, f₂)`
(`stabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl`). -/
def stabilizedPlaneFieldSpinCStructureEquiv :
    ((planeFieldSpinCStructure s o hR hR₁ hF).stabilize hT₁ hTι hF' hT hι).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF' (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  (stabilizedPlaneFieldSpinCEquivStabilize s o hR hR₁ hF hF' hT hT₁ hι hTι).symm.trans
    (stabilizedPlaneFieldSpinCEquivCanonical s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT hT₁ hι hTι hJT
      hJι)

/-- The equivalence `stabilizedPlaneFieldSpinCStructureEquiv` sends the point `[[p, 1], 1]` over an
adapted frame `p = (R, f₁, f₂)` to the point `[q, 1]` of the canonical `Spinᶜ` structure over the
stabilized unitary frame `q = (T, ι R, ι f₁, ι f₂)`. -/
@[simp]
theorem stabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl (x : X)
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (stabilizedPlaneFieldSpinCStructureEquiv s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT hT₁ hι hTι hJT
        hJι).toEquiv x
        (PrincipalBundle.Extend.inl (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF p)) =
      canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame s o hR hR₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι hJT hJι p) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    (OrthonormalFrameLift.Equiv.symm_toEquiv_apply_of_eq _
      (OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_inl
        (stabilizedPlaneFieldFrameLift s o hR hR₁ hF hF' hT hT₁ hι hTι) _ _ _ _ _ _ _ _ x p))
    (OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_inl
      (stabilizedPlaneFieldFrameLift s o hR hR₁ hF hF' hT hT₁ hι hTι) _ _ _ _ _ _ _ _ x p)

end SpinC

/-! ### Pulled-back plane fields -/

section Pullback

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
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : Y → Type} [∀ y, NormedAddCommGroup (E' y)] [∀ y, InnerProductSpace ℝ (E' y)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E']
  {J : ∀ y, E' y ≃ₗᵢ[ℝ] E' y}
  (hJ : Continuous fun v : TotalSpace F' E' ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F' E'))
  (hJ₂ : ∀ y v, J y (J y v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (hF' : finrank ℝ F' = 4)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  {T : ∀ y, E' y} (hT : Continuous fun y ↦ (⟨y, T y⟩ : TotalSpace F' E')) (hT₁ : ∀ y, ‖T y‖ = 1)
  {ι : ∀ y, ((f : Y → X) *ᵖ E) y →ₗᵢ[ℝ] E' y}
  (hι : Continuous fun v : TotalSpace F ((f : Y → X) *ᵖ E) ↦
    (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))
  (hTι : ∀ y v, ⟪T y, ι y v⟫_ℝ = 0) (hJT : ∀ y, J y (T y) = ι y (R' y))
  (hJι : ∀ y (φ : ℝ³ ≃ₗᵢ[ℝ] ((f : Y → X) *ᵖ E) y), φ (EuclideanSpace.single 0 1) = R' y →
    Orientation.map (Fin 3) φ.toLinearEquiv o = s.pullback f y →
      J y (ι y (φ (EuclideanSpace.single 1 1))) = ι y (φ (EuclideanSpace.single 2 1)))

/-- **The canonical `Spinᶜ` structure is the stabilized pullback of the `Spinᶜ` structure of a
plane field.** Let `E` be an oriented rank-three bundle over `X` with a continuous unit section `R`,
let `f : Y → X` be continuous, and let `E'` be a rank-four bundle over `Y` with a continuous
orthogonal complex structure `J`, a continuous unit section `T` and continuous fibrewise linear
isometries `ι : f *ᵖ E → E'` onto the orthogonal complement of `T`, with `J T = ι (R ∘ f)` and
`J (ι f₁) = ι f₂` for the frames `(R ∘ f, f₁, f₂)` positively oriented for the pulled-back
orientation. Then the stabilization by `ℝ T` of the pullback along `f` of the `Spinᶜ` structure of
the oriented plane field `R^⊥` is equivalent to the canonical `Spinᶜ` structure of `J`, for the
model complex structure `J₀` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`. The pulled-back section is
passed as a section `R'` of `f *ᵖ E` with `R' y = R (f y)`.

For `Y = S¹ × Y₀` mapping to `X = Y₀` by the projection, `T = ∂ₛ` and `E` the tangent bundle of an
oriented Riemannian three-manifold `Y₀`, this identifies the canonical `Spinᶜ` structure of the
almost complex structure with `J ∂ₛ = R` with the pullback of the `Spinᶜ` structure of the plane
field `R^⊥` of `Y₀`, stabilized by the line `ℝ ∂ₛ`. -/
def stabilizedPullbackPlaneFieldSpinCStructureEquiv :
    (SpinCStructure.stabilize hT₁ hTι hF' hT hι
        ((planeFieldSpinCStructure s o hR hR₁ hF).pullback f)).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF' (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  ((planeFieldSpinCStructurePullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').symm.stabilizeSpinC
      hT₁ hTι hF' hT hι).trans
    (stabilizedPlaneFieldSpinCStructureEquiv (s.pullback f) o hR' hR'₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT
      hT₁ hι hTι hJT hJι)

/-- The equivalence `stabilizedPullbackPlaneFieldSpinCStructureEquiv` sends the point
`[[p, 1], 1]`, for an adapted frame `p = (R ∘ f, f₁, f₂)` of `f *ᵖ E` read as an adapted frame of
`E`, to the point `[q, 1]` of the canonical `Spinᶜ` structure over the stabilized unitary frame
`q = (T, ι (R ∘ f), ι f₁, ι f₂)`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side, as for
-- `planeFieldSpinCStructurePullbackEquiv_toEquiv_inl`.
theorem stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl (y : Y)
    (p : (planeFieldFrameLift (s.pullback f) o hR' hR'₁ hF).P y) :
    (stabilizedPullbackPlaneFieldSpinCStructureEquiv s o hR hR₁ hF f hR' hR'₁ hRR' hJ hJ₂ hJ₀ hF'
        h₀ h₂ hT hT₁ hι hTι hJT hJι).toEquiv y
        (PrincipalBundle.Extend.inl (P := ((planeFieldSpinCStructure s o hR hR₁ hF).pullback f).P)
          (b := y) (realCliffordSpinCFirstInclusion 3)
          (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF
            ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').toEquiv y p))) =
      canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame (s.pullback f) o hR' hR'₁ hF hJ hJ₂ hJ₀ hF' h₀ h₂ hT₁ hTι
          hJT hJι p) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    ((OrthonormalFrameLift.Equiv.stabilizeSpinC_toEquiv_inl hT₁ hTι hF' hT hι
        (planeFieldSpinCStructurePullbackEquiv s o hR hR₁ hF f hR' hR'₁ hRR').symm y _).trans
      (congrArg (PrincipalBundle.Extend.inl _ _)
        (OrthonormalFrameLift.Equiv.symm_toEquiv_apply_of_eq _
          (planeFieldSpinCStructurePullbackEquiv_toEquiv_inl s o hR hR₁ hF f hR' hR'₁ hRR' p))))
    (stabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl (s.pullback f) o hR' hR'₁ hF hJ hJ₂ hJ₀
      hF' h₀ h₂ hT hT₁ hι hTι hJT hJι y p)

end Pullback

/-! ### Pullbacks of stabilized plane fields -/

section PullbackStabilize

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3) {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] (hF' : finrank ℝ F' = 4)
  {T : ∀ x, E' x} (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E')) (hT₁ : ∀ x, ‖T x‖ = 1)
  {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}
  (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))
  (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) {Y : Type*} [TopologicalSpace Y] (f : C(Y, X))
  {J : ∀ y, ((f : Y → X) *ᵖ E') y ≃ₗᵢ[ℝ] ((f : Y → X) *ᵖ E') y}
  (hJ : Continuous fun v : TotalSpace F' ((f : Y → X) *ᵖ E') ↦
    (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F' ((f : Y → X) *ᵖ E')))
  (hJ₂ : ∀ y v, J y (J y v) = -v) {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)
  (hJT : ∀ y, J y (T (f y)) = ι (f y) (R (f y)))
  (hJι : ∀ y (φ : ℝ³ ≃ₗᵢ[ℝ] ((f : Y → X) *ᵖ E) y), φ (EuclideanSpace.single 0 1) = R (f y) →
    Orientation.map (Fin 3) φ.toLinearEquiv o = s.pullback f y →
      J y (ι (f y) (φ (EuclideanSpace.single 1 1))) = ι (f y) (φ (EuclideanSpace.single 2 1)))

/-- **The canonical `Spinᶜ` structure is the pullback of the stabilized `Spinᶜ` structure of a
plane field.** Let `E` be an oriented rank-three bundle over `X` with a continuous unit section `R`,
and let `E'` be a rank-four bundle over `X` with a continuous unit section `T` and continuous
fibrewise linear isometries `ι : E → E'` onto the orthogonal complement of `T`. For a continuous
map `f : Y → X` and a continuous orthogonal complex structure `J` on `f *ᵖ E'` with
`J T = ι R` and `J (ι f₁) = ι f₂` for the frames `(R, f₁, f₂)` positively oriented for the
pulled-back orientation, the canonical `Spinᶜ` structure of `J` is equivalent to the pullback along
`f` of the stabilization by `ℝ T` of the `Spinᶜ` structure of the plane field `R^⊥`, for the model
complex structure `J₀` with `J₀ e₀ = e₁` and `J₀ e₂ = e₃`.

For the projection `f : S¹ × Y → Y`, `E` the tangent bundle of an oriented Riemannian
three-manifold `Y` and `E' = ℝ ⊕ TY` with `T` the unit of the trivial line, the pullback
`f *ᵖ E'` models the tangent bundle of `S¹ × Y` with `T = ∂ₛ`, and the equivalence identifies the
canonical `Spinᶜ` structure of an almost complex structure with `J ∂ₛ = R` with a `Spinᶜ` structure
pulled back from `Y`. -/
def pullbackStabilizedPlaneFieldSpinCStructureEquiv :
    ((SpinCStructure.stabilize hT₁ hTι hF' hT hι
        (planeFieldSpinCStructure s o hR hR₁ hF)).pullback f).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀ hF' (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂) :=
  (SpinCStructure.stabilizePullbackEquiv hT₁ hTι hF' hT hι
      (planeFieldSpinCStructure s o hR hR₁ hF) f).symm.trans
    (stabilizedPullbackPlaneFieldSpinCStructureEquiv s o hR hR₁ hF f
      (Pullback.continuous_section_comp hR f.continuous) (fun y ↦ hR₁ (f y)) (fun _ ↦ rfl) hJ hJ₂
      hJ₀ hF' h₀ h₂ (Pullback.continuous_section_comp hT f.continuous) (fun y ↦ hT₁ (f y))
      (Pullback.continuous_fiberwise (Φ := fun x ↦ ι x) hι f) (fun y v ↦ hTι (f y) v) hJT hJι)

/-- The equivalence `pullbackStabilizedPlaneFieldSpinCStructureEquiv` sends the point `[[p, 1], 1]`
over `y`, for an adapted frame `p = (R (f y), f₁, f₂)` of `E` at `f y`, to the point `[q, 1]` of
the canonical `Spinᶜ` structure over the stabilized unitary frame
`q = (T (f y), ι (R (f y)), ι f₁, ι f₂)`. The frame `p` is given as an adapted frame of `f *ᵖ E`
at `y`. -/
theorem pullbackStabilizedPlaneFieldSpinCStructureEquiv_toEquiv_inl (y : Y)
    (p : (planeFieldFrameLift (s.pullback f) o (Pullback.continuous_section_comp hR f.continuous)
      (fun y ↦ hR₁ (f y)) hF).P y) :
    (pullbackStabilizedPlaneFieldSpinCStructureEquiv s o hR hR₁ hF hF' hT hT₁ hι hTι f hJ hJ₂ hJ₀
        h₀ h₂ hJT hJι).toEquiv y
        (PrincipalBundle.Extend.inl (P := (planeFieldSpinCStructure s o hR hR₁ hF).P) (b := f y)
          (realCliffordSpinCFirstInclusion 3) (continuous_realCliffordSpinCFirstInclusion 3)
          (planeFieldSpinCStructureInl s o hR hR₁ hF
            ((planeFieldFrameLiftPullbackEquiv s o hR hR₁ hF f
              (Pullback.continuous_section_comp hR f.continuous) (fun y ↦ hR₁ (f y))
              (fun _ ↦ rfl)).toEquiv y p))) =
      canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF' _ h₀ h₂
        (stabilizedPlaneFieldUnitaryFrame (s.pullback f) o
          (Pullback.continuous_section_comp hR f.continuous) (fun y ↦ hR₁ (f y)) hF hJ hJ₂ hJ₀
          hF' h₀ h₂ (fun y ↦ hT₁ (f y)) (fun y v ↦ hTι (f y) v) hJT hJι p) :=
  OrthonormalFrameLift.Equiv.trans_toEquiv_apply_of_eq _ _
    (OrthonormalFrameLift.Equiv.symm_toEquiv_apply_of_eq _
      (SpinCStructure.stabilizePullbackEquiv_toEquiv_inl ..))
    (stabilizedPullbackPlaneFieldSpinCStructureEquiv_toEquiv_inl ..)

end PullbackStabilize

end OrthonormalFrameBundle

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.IsoClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Pullback

/-!
# The `Spinᶜ` structure of an oriented plane field commutes with isometries

Let `E` and `E'` be oriented rank-three real vector bundles over `X` with fibre inner products, and
let `Φ x : E x ≃ₗᵢ[ℝ] E' x` be orientation-preserving isometries forming a continuous map of total
spaces. If `Φ` carries the unit section `R` of `E` to the unit section `R'` of `E'`, then the
transport along `Φ` of the `Spinᶜ` structure of the plane field `R^⊥`
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`) is the `Spinᶜ` structure of `R'^⊥`: if
`p` is a positively oriented frame of `E` adapted to `R`, then `Φ ∘ p` is a positively oriented
frame of `E'` adapted to `R'`, and `[p, h] ↦ [Φ ∘ p, h]` is the equivalence. The same holds for the
`Spinᶜ` structures of nowhere vanishing sections.

Together with the compatibility with pullback, this gives the `Spinᶜ` structure of a section of a
bundle `E'` over `Y` which a bundle map over `f : Y → X`, isometric on the fibres, makes the
pullback of a section over `X`. For instance, a frame of `E'` makes every section of unit vectors of
`E'` the pullback of the tautological section `x ↦ x` of the trivial bundle over the unit sphere,
along its Gauss map.

## Main results

* `TauCeti.OrthonormalFrameBundle.nonempty_planeFieldSpinCStructure_map_equiv`: transport of the
  `Spinᶜ` structure of a plane field.
* `TauCeti.OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_map_equiv`: transport of the
  `Spinᶜ` structure of a nowhere vanishing section.
* `TauCeti.OrthonormalFrameBundle.map_pullback_mk_vectorFieldSpinCStructure`: the class of the
  `Spinᶜ` structure of a section is natural under fibrewise isometric bundle maps.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite TauCeti.PrincipalBundle

namespace TauCeti.OrthonormalFrameBundle

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Map

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] (s' : VectorBundleOrientation F' E' (Fin 3))
  (hF : finrank ℝ F = 3) (hF' : finrank ℝ F' = 3)
  {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
  (hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E'))
  (hs : ∀ x, Orientation.map (Fin 3) (Φ x).toLinearEquiv (s x) = s' x)
  {R : ∀ x, E x} (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  {R' : ∀ x, E' x} (hR' : Continuous fun x ↦ (⟨x, R' x⟩ : TotalSpace F' E'))
  (hR'₁ : ∀ x, ‖R' x‖ = 1) (hRR' : ∀ x, Φ x (R x) = R' x)

omit [ContinuousFiberNorm F' E'] in
include hs hRR' in
/-- The image under `Φ` of a frame adapted to `R` is adapted to `Φ R`. -/
private theorem trans_mem_planeFieldFrames {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (⟨x, p.val.frame.trans (Φ x)⟩ : OrthonormalFrameBundle ℝ F' E' ℝ³) ∈
      sectionFrames F' R' (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s' o := by
  refine ⟨mk_mem_sectionFrames_iff.2 ?_, mem_orientedFrames_iff.2 ?_⟩
  · rw [LinearIsometryEquiv.trans_apply,
      planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF p, hRR']
  · rw [← hs x, ← orientation_map_planeFieldFrameLift_frame s o hR hR₁ hF p]
    exact Orientation.map_trans p.val.frame.toLinearEquiv (Φ x).toLinearEquiv o

include hs hRR' in
/-- **The `Spinᶜ` structure of a plane field is carried along isometries.** Let
`Φ x : E x ≃ₗᵢ[ℝ] E' x` be orientation-preserving isometries forming a continuous map of total
spaces, and `R`, `R'` continuous sections of unit vectors of `E` and `E'` with `Φ x (R x) = R' x`.
Then the transport along `Φ` of the `Spinᶜ` structure of `R^⊥` is equivalent to the `Spinᶜ`
structure of `R'^⊥`. -/
theorem nonempty_planeFieldSpinCStructure_map_equiv :
    Nonempty (((planeFieldSpinCStructure s o hR hR₁ hF).map Φ hΦ).Equiv
      (planeFieldSpinCStructure s' o hR' hR'₁ hF')) := by
  let T' := sectionFrames F' R' (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s' o
  -- The image under `Φ` of a frame adapted to `R`, as a frame adapted to `R'`.
  let φ (x : X) (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
      (planeFieldFrameLift s' o hR' hR'₁ hF').P x :=
    ⟨.ofFrame (p.val.frame.trans (Φ x)),
      trans_mem_planeFieldFrames s o s' hF hs hR hR₁ hRR' p⟩
  have hφ (x : X) (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (g : axisRotationGroup) :
      φ x (op g • p) = op g • φ x p := by
    refine Subtype.ext (Fiber.ext (LinearIsometryEquiv.ext fun v ↦ ?_))
    have h₁ := ReductionFiber.frame_smul_apply p g (WithLp.ofLp v)
    have h₂ := ReductionFiber.frame_smul_apply (φ x p) g (WithLp.ofLp v)
    exact (congrArg (Φ x) h₁).trans h₂.symm
  have hφc : Continuous fun p : TotalSpace axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P ↦
      (⟨p.proj, φ p.proj p.snd⟩ :
        TotalSpace axisRotationGroup (planeFieldFrameLift s' o hR' hR'₁ hF').P) := by
    have h : Continuous fun p : TotalSpace axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P ↦
        (⟨p.proj, p.snd.val.frame.trans (Φ p.proj)⟩ : OrthonormalFrameBundle ℝ F' E' ℝ³) :=
      ((continuous_map hΦ).comp (planeFieldFrameLift s o hR hR₁ hF).continuous_toFrame).congr
        fun p ↦ map_mk Φ _ _
    exact ((reductionTotalSpaceHomeomorph axisRotationGroup T').symm.continuous.comp
      (h.subtype_mk fun p ↦ (φ p.proj p.snd).property)).congr fun p ↦
        (congrFun coe_reductionTotalSpaceHomeomorph_symm _).trans
          (reductionTotalSpaceEquiv_symm_apply _)
  rw [planeFieldSpinCStructure_eq, ← OrthonormalFrameLift.extendSpinC_map]
  exact ⟨((planeFieldFrameLift s o hR hR₁ hF).map Φ hΦ).extendSpinCEquivOfEquivariant axisSpinCLift
    continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift
    (planeFieldSpinCStructure s' o hR' hR'₁ hF')
    (fun x p ↦ planeFieldSpinCStructureInl s' o hR' hR'₁ hF' (φ x p))
    (fun x p g ↦ (congrArg _ (hφ x p g)).trans
      (planeFieldSpinCStructureInl_smul s' o hR' hR'₁ hF' (φ x p) g))
    ((continuous_planeFieldSpinCStructureInl s' o hR' hR'₁ hF').comp hφc)
    fun x p ↦ (toFrame_planeFieldSpinCStructureInl s' o hR' hR'₁ hF' x (φ x p)).trans
      (map_mk Φ x _).symm⟩

include hs in
/-- **The `Spinᶜ` structure of a vector field is carried along isometries.** For
orientation-preserving isometries `Φ x : E x ≃ₗᵢ[ℝ] E' x` forming a continuous map of total spaces
and nowhere vanishing continuous sections `V`, `V'` with `Φ x (V x) = V' x`, the transport along `Φ`
of the `Spinᶜ` structure of `V` is equivalent to the `Spinᶜ` structure of `V'`. -/
theorem nonempty_vectorFieldSpinCStructure_map_equiv {V : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    {V' : ∀ x, E' x} (hV' : Continuous fun x ↦ (⟨x, V' x⟩ : TotalSpace F' E'))
    (hV'₀ : ∀ x, V' x ≠ 0) (hVV' : ∀ x, Φ x (V x) = V' x) :
    Nonempty (((vectorFieldSpinCStructure s o hV hV₀ hF).map Φ hΦ).Equiv
      (vectorFieldSpinCStructure s' o hV' hV'₀ hF')) := by
  rw [vectorFieldSpinCStructure_eq, vectorFieldSpinCStructure_eq]
  refine nonempty_planeFieldSpinCStructure_map_equiv s o s' hF hF' hΦ hs _ _ _ _ fun x ↦ ?_
  rw [← hVV', NormedSpace.normalize, NormedSpace.normalize, LinearIsometryEquiv.norm_map]
  exact (Φ x).toLinearEquiv.map_smul _ _

end Map

section Pullback

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {Y : Type*} [TopologicalSpace Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : Y → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] (s' : VectorBundleOrientation F' E' (Fin 3))
  (hF : finrank ℝ F = 3) (hF' : finrank ℝ F' = 3) {K : Type*} [FunLike K Y X]
  [ContinuousMapClass K Y X] (f : K)
  {Φ : ∀ y, ((f : Y → X) *ᵖ E) y ≃ₗᵢ[ℝ] E' y}
  (hΦ : Continuous fun v : TotalSpace F ((f : Y → X) *ᵖ E) ↦
    (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E'))
  (hs : ∀ y, Orientation.map (Fin 3) (Φ y).toLinearEquiv (s (f y)) = s' y)

include hs in
/-- **The `Spinᶜ` structure of a vector field is natural under isometric bundle maps.** Let
`Φ y : E (f y) ≃ₗᵢ[ℝ] E' y` be orientation-preserving isometries over a continuous map `f : Y → X`,
forming a continuous map of total spaces, and `V`, `V'` nowhere vanishing continuous sections of `E`
and `E'` with `Φ y (V (f y)) = V' y`. Then the transport along `Φ` of the pullback along `f` of the
class of the `Spinᶜ` structure of `V` is the class of the `Spinᶜ` structure of `V'`. -/
theorem map_pullback_mk_vectorFieldSpinCStructure {V : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    {V' : ∀ y, E' y} (hV' : Continuous fun y ↦ (⟨y, V' y⟩ : TotalSpace F' E'))
    (hV'₀ : ∀ y, V' y ≠ 0) (hVV' : ∀ y, Φ y (V (f y)) = V' y) :
    ((OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s o hV hV₀ hF)).pullback f).map
        Φ hΦ =
      OrthonormalFrameLift.IsoClass.mk (vectorFieldSpinCStructure s' o hV' hV'₀ hF') := by
  have hU : Continuous fun y ↦ (⟨y, V (f y)⟩ : TotalSpace F ((f : Y → X) *ᵖ E)) :=
    Pullback.continuous_iff.2 ⟨continuous_id, hV.comp (map_continuous f)⟩
  have hU₀ (y : Y) : (V (f y) : ((f : Y → X) *ᵖ E) y) ≠ 0 := hV₀ (f y)
  have h := OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2
    (nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF ⟨f, map_continuous f⟩ hV hV₀ hU hU₀
      fun _ ↦ rfl)
  rw [OrthonormalFrameLift.IsoClass.pullback_mk]
  refine (congrArg (OrthonormalFrameLift.IsoClass.map · Φ hΦ) h.symm).trans ?_
  rw [OrthonormalFrameLift.IsoClass.map_mk]
  exact OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2
    (nonempty_vectorFieldSpinCStructure_map_equiv (s.pullback ⟨f, map_continuous f⟩) o s' hF hF'
      hΦ (fun y ↦ (congrArg _ (s.pullback_apply _ y)).trans (hs y)) hU hU₀ hV' hV'₀ hVV')

end Pullback

end TauCeti.OrthonormalFrameBundle

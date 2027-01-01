/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Spinor
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic
import TauCeti.Analysis.InnerProductSpace.UnitVector

/-!
# The section of the twisting line given by two vector fields

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products, let `R` be a
continuous section of unit vectors, and let `𝔰(R)` be the `Spinᶜ` structure of its plane field
(`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`). Let `Q` be a principal circle bundle,
with line `L = Q ×_{U(1)} ℂ`. A spinor field `φ` of the twist `𝔰(R) ⊗ Q` has a vector field `W`
(`TauCeti.SpinCStructure.vectorField`). This file constructs from `φ` a section of the line `L`
(`TauCeti.SpinCStructure.planeFieldTwistSection`) which vanishes exactly at the points where `W` is
a nonnegative multiple of `-R`.

In a frame `f` of `E` adapted to `R` and a point `ℓ` of `Q`, the spinor field is a spinor
`(α, β) ∈ ℂ²` (`TauCeti.ThreeSpinor.fst`, `TauCeti.ThreeSpinor.snd`). The stabilizer of the axis
fixes `α`, so `α` does not depend on `f`, and the section is `[ℓ, α]`.

Let `f` be a continuous family of adapted frames along a map, and
`W = w₀ f(e₀) + w₁ f(e₁) + w₂ f(e₂)`. Since `w₁ - i w₂ = 2 i α conj β`, wherever `W` is not a
nonnegative multiple of `R` the section is `w₁ - i w₂` in the local frame `[ℓ, (2 i conj β)⁻¹]` of
`L`.
So `w₁ - i w₂` is a local equation of the set where `W` is opposite to `R`, and the first Chern
class of `L`, which measures the difference of the `Spinᶜ` structures of `R` and `W`, can be
computed from that set.

## Main definitions

* `TauCeti.SpinCStructure.planeFieldTwistSection`: the section of the twisting line.

## Main results

* `TauCeti.SpinCStructure.planeFieldTwistSection_eq_mk`: its value in any adapted frame.
* `TauCeti.SpinCStructure.continuous_planeFieldTwistSection`: it is continuous.
* `TauCeti.SpinCStructure.planeFieldTwistSection_eq_zero_iff`: it vanishes exactly where the vector
  field is opposite to `R` or zero.
* `TauCeti.SpinCStructure.exists_planeFieldTwistSection_eq_smul`: its coordinate `w₁ - i w₂` in a
  local frame.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones Mathematicae
  130 (1997), 209–255.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite Set Topology
open TauCeti.OrthonormalFrameBundle TauCeti.PrincipalBundle

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The group `Spinᶜ(3)`. -/
local notation "Spinᶜ₃" => realCliffordSpinCGroupZero 3

/-- The proof that the standard form on `ℝ³` is nonzero, on which `Spinᶜ(3)` depends. -/
local notation "hQ₃" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 3 0)

namespace SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)
  {Q : X → Type} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]

/-- The point `[[f, 1], ℓ]` of the principal bundle of `𝔰(R) ⊗ Q` over a frame `f` adapted to `R`
and a point `ℓ` of `Q`. -/
private def twistPoint {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) :
    ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).P x :=
  (planeFieldSpinCStructure s o hR hR₁ hF).twistInl Q x
    (.mk (planeFieldSpinCStructureInl s o hR hR₁ hF f) l)

private theorem frameAt_twistPoint {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) :
    ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).frameAt (twistPoint s o hR hR₁ hF f l) =
      f.val.frame := by
  rw [twistPoint, frameAt_twist_twistInl, FiberProd.fst_mk, frameAt_planeFieldSpinCStructureInl]

private theorem twistPoint_smul {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x)
    (g : axisRotationGroup) (z : Circle) :
    twistPoint s o hR hR₁ hF (op g • f) (op z • l) =
      op (axisSpinCLift g * spinCGroup.ofCircle _ hQ₃ z) • twistPoint s o hR hR₁ hF f l := by
  rw [twistPoint, planeFieldSpinCStructureInl_smul, ← FiberProd.op_smul_mk, twistInl_op_smul,
    spinCGroup.mulCircle_apply, twistPoint]

private theorem continuousOn_twistPoint {A : Type*} [TopologicalSpace A] {U : Set A} {g : A → X}
    {f : ∀ a, (planeFieldFrameLift s o hR hR₁ hF).P (g a)} {l : ∀ a, Q (g a)}
    (hf : ContinuousOn (fun a ↦ TotalSpace.mk' axisRotationGroup (g a) (f a)) U)
    (hl : ContinuousOn (fun a ↦ TotalSpace.mk' Circle (g a) (l a)) U) :
    ContinuousOn (fun a ↦ TotalSpace.mk' Spinᶜ₃ (g a) (twistPoint s o hR hR₁ hF (f a) (l a)))
      U := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hl ⊢
  have h₁ := (continuous_planeFieldSpinCStructureInl s o hR hR₁ hF).comp hf
  exact (continuous_twistInl Q _).comp (h₁.totalSpaceMk_fiberProdMk hl)

variable (φ : ∀ x, ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).ThreeSpinorBundle x)

/-- The spinor field `φ` read in a frame adapted to `R` and a point of `Q`. -/
private def spinorAt {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) :
    ThreeSpinor :=
  AssociatedBundle.sectionFunction φ ⟨x, twistPoint s o hR hR₁ hF f l⟩

private theorem spinorAt_smul {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x)
    (g : axisRotationGroup) (z : Circle) :
    spinorAt s o hR hR₁ hF φ (op g • f) (op z • l) =
      axisSpinCLift g⁻¹ • spinCGroup.ofCircle _ hQ₃ z⁻¹ • spinorAt s o hR hR₁ hF φ f l := by
  rw [spinorAt, twistPoint_smul, AssociatedBundle.sectionFunction_smul, mul_inv_rev, mul_smul,
    ← map_inv, ← map_inv, ← spinorAt, ← mul_smul, ← mul_smul]
  congr 1
  exact ((Subgroup.mem_center_iff.1 (spinCGroup.ofCircle_mem_center _ hQ₃ z⁻¹)) _).symm

private theorem toVector_spinorAt {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) :
    (spinorAt s o hR hR₁ hF φ f l).toVector = f.val.frame.symm (vectorField φ x) := by
  rw [vectorField_eq φ (twistPoint s o hR hR₁ hF f l), frameAt_twistPoint,
    LinearIsometryEquiv.symm_apply_apply, spinorAt]

/-- The first component of the vector of the spinor field in an adapted frame. -/
private theorem toVector_spinorAt_zero {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) :
    (spinorAt s o hR hR₁ hF φ f l).toVector 0 = inner ℝ (R x) (vectorField φ x) := by
  have h := f.val.frame.inner_map_eq_flip (EuclideanSpace.single 0 1) (vectorField φ x)
  rw [planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF f,
    EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [toVector_spinorAt, h]

private theorem norm_toVector_spinorAt {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) : ‖(spinorAt s o hR hR₁ hF φ f l).toVector‖ = ‖vectorField φ x‖ := by
  rw [toVector_spinorAt, LinearIsometryEquiv.norm_map]

private theorem fst_spinorAt_eq_zero_iff {x : X}
    (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) :
    (spinorAt s o hR hR₁ hF φ f l).fst = 0 ↔ SameRay ℝ (R x) (-vectorField φ x) := by
  rw [ThreeSpinor.fst_eq_zero_iff, toVector_spinorAt_zero, norm_toVector_spinorAt,
    ← real_inner_eq_norm_iff_sameRay_of_norm_eq_one (hR₁ x), inner_neg_right, norm_neg,
    neg_eq_iff_eq_neg]

private theorem snd_spinorAt_eq_zero_iff {x : X}
    (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) :
    (spinorAt s o hR hR₁ hF φ f l).snd = 0 ↔ SameRay ℝ (R x) (vectorField φ x) := by
  rw [ThreeSpinor.snd_eq_zero_iff, toVector_spinorAt_zero, norm_toVector_spinorAt,
    real_inner_eq_norm_iff_sameRay_of_norm_eq_one (hR₁ x)]

/-- The first coordinate of the spinor field does not depend on the adapted frame. -/
private theorem fst_spinorAt_eq {x : X} (f f' : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) : (spinorAt s o hR hR₁ hF φ f l).fst = (spinorAt s o hR hR₁ hF φ f' l).fst := by
  obtain ⟨u, rfl⟩ : ∃ u : axisRotationGroup, op u • f = f' :=
    ⟨_, smul_division (G := axisRotationGroup) _ _⟩
  have h := spinorAt_smul s o hR hR₁ hF φ f l u 1
  rw [op_one, one_smul, inv_one, map_one, one_smul] at h
  rw [h, ThreeSpinor.fst_axisSpinCLift_smul]

/-- A function of the spinor field in a fixed frame which is equivariant for the central circle is
inverse-equivariant in the point of `Q`, as the functions representing sections of the line are. -/
private theorem coord_spinorAt_smul {c : ThreeSpinor → ℂ}
    (hc : ∀ z ψ, c (spinCGroup.ofCircle (realCliffordForm 3 0) hQ₃ z • ψ) = z * c ψ) {x : X}
    (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) (z : Circle) :
    c (spinorAt s o hR hR₁ hF φ f (op z • l)) = z⁻¹ • c (spinorAt s o hR hR₁ hF φ f l) := by
  have h := spinorAt_smul s o hR hR₁ hF φ f l 1 z
  rw [op_one, one_smul, inv_one, map_one, one_smul] at h
  rw [h, hc, Circle.smul_def, smul_eq_mul]

/-- **The section of the twisting line given by a spinor field.** Let `R` be a continuous section of
unit vectors of an oriented rank-three bundle, with `Spinᶜ` structure `𝔰(R)`, and let `φ` be a
spinor field of the twist `𝔰(R) ⊗ Q` by a principal circle bundle. In a frame adapted to `R` and a
point `ℓ` of `Q`, the spinor field is a spinor `(α, β)`, and this section of the line
`Q ×_{U(1)} ℂ` is `[ℓ, α]`, which depends on neither choice. -/
def planeFieldTwistSection : ∀ x, AssociatedBundle Circle Q ℂ x :=
  AssociatedBundle.sectionEquiv.symm
    ⟨fun l ↦ (spinorAt s o hR hR₁ hF φ (Classical.arbitrary _) l.snd).fst,
      fun _ l z ↦ coord_spinorAt_smul s o hR hR₁ hF φ ThreeSpinor.fst_ofCircle_smul _ l z⟩

/-- The section `planeFieldTwistSection` in any adapted frame and any point of `Q`. -/
private theorem planeFieldTwistSection_eq_mk_spinorAt {x : X}
    (f : (planeFieldFrameLift s o hR hR₁ hF).P x) (l : Q x) :
    planeFieldTwistSection s o hR hR₁ hF φ x =
      AssociatedBundle.mk Circle l (spinorAt s o hR hR₁ hF φ f l).fst := by
  rw [planeFieldTwistSection, AssociatedBundle.sectionEquiv_symm_apply _ l, fst_spinorAt_eq]

/-- The section of the twisting line in any adapted frame `f` and any point `ℓ` of `Q`: it is
`[ℓ, α]`, where `α` is the first coordinate of the spinor field at the point `[[f, 1], ℓ]` of the
principal bundle of the twist. -/
theorem planeFieldTwistSection_eq_mk {x : X} (f : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (l : Q x) :
    planeFieldTwistSection s o hR hR₁ hF φ x =
      AssociatedBundle.mk Circle l (AssociatedBundle.sectionFunction φ
        ⟨x, (planeFieldSpinCStructure s o hR hR₁ hF).twistInl Q x
          (.mk (planeFieldSpinCStructureInl s o hR hR₁ hF f) l)⟩).fst := by
  rw [planeFieldTwistSection_eq_mk_spinorAt s o hR hR₁ hF φ f l, spinorAt, twistPoint]

/-- The section of the twisting line vanishes exactly where the vector field of the spinor field is
a nonnegative multiple of `-R`. -/
theorem planeFieldTwistSection_eq_zero_iff {x : X} :
    planeFieldTwistSection s o hR hR₁ hF φ x = 0 ↔ SameRay ℝ (R x) (-vectorField φ x) := by
  rw [planeFieldTwistSection_eq_mk_spinorAt s o hR hR₁ hF φ (Classical.arbitrary _)
    (nonempty_fiber_of_nonempty Circle Q x).some]
  exact (AssociatedBundle.mk_eq_zero_iff _ _).trans (fst_spinorAt_eq_zero_iff ..)

variable {φ} (hφ : Continuous fun x ↦ (⟨x, φ x⟩ : TotalSpace ThreeSpinor
  ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).ThreeSpinorBundle))
include hφ

/-- The spinor field of a continuous spinor field, read in a continuous family of adapted frames
along a map and a continuous family of points of `Q`, is continuous. -/
private theorem continuousOn_spinorAt {A : Type*} [TopologicalSpace A] {U : Set A} {g : A → X}
    {f : ∀ a, (planeFieldFrameLift s o hR hR₁ hF).P (g a)} {l : ∀ a, Q (g a)}
    (hf : ContinuousOn (fun a ↦ TotalSpace.mk' axisRotationGroup (g a) (f a)) U)
    (hl : ContinuousOn (fun a ↦ TotalSpace.mk' Circle (g a) (l a)) U) :
    ContinuousOn (fun a ↦ spinorAt s o hR hR₁ hF φ (f a) (l a)) U :=
  (AssociatedBundle.continuous_sectionFunction φ hφ).comp_continuousOn
    (continuousOn_twistPoint s o hR hR₁ hF hf hl)

/-- The section of the twisting line given by a continuous spinor field is continuous. -/
theorem continuous_planeFieldTwistSection :
    Continuous fun x ↦ TotalSpace.mk' ℂ x (planeFieldTwistSection s o hR hR₁ hF φ x) := by
  rw [← AssociatedBundle.continuous_sectionFunction_iff, planeFieldTwistSection,
    AssociatedBundle.sectionFunction_sectionEquiv_symm]
  refine continuous_iff_continuousAt.2 fun l₀ ↦ ?_
  -- Near `l₀`, read the spinor field in a local section of the bundle of adapted frames.
  let e := trivializationAt axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P l₀.proj
  have hπ := FiberBundle.continuous_proj Circle Q
  have hf : ContinuousOn (fun l : TotalSpace Circle Q ↦
      TotalSpace.mk' axisRotationGroup l.proj (e.symm l.proj 1)) (TotalSpace.proj ⁻¹' e.baseSet) :=
    fun l hl ↦ (e.continuousAt_totalSpaceMk_symm hl 1).comp_continuousWithinAt hπ.continuousWithinAt
  have h := ThreeSpinor.fst.continuous.comp_continuousOn
    (continuousOn_spinorAt s o hR hR₁ hF hφ hf continuous_id.continuousOn)
  exact (h.congr fun l _ ↦ fst_spinorAt_eq s o hR hR₁ hF φ _ _ l.snd).continuousAt
    (hπ.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)))

/-- **A frame of the line from a function of spinors.** Let `c` be a function of spinors which is
equivariant for the central circle, and let `p` be a continuous family of adapted frames along a
continuous map `g`. If `c` is continuous at the spinors of `φ` in the frames `p`, there is a
continuous family `τ` of points of the line along `g` with `τ a = [ℓ, c ψ]`, where `ψ` is the
spinor field in the frame `p a` and the point `ℓ`, for every point `ℓ` of `Q`. It is the continuous
section of the line of the pullback `g^* Q` whose representing function is `ℓ ↦ c ψ`. -/
private theorem exists_mk_coord_spinorAt {A : Type*} [TopologicalSpace A] {g : A → X}
    {p : ∀ a, (planeFieldFrameLift s o hR hR₁ hF).P (g a)}
    (hp : Continuous fun a ↦ TotalSpace.mk' axisRotationGroup (g a) (p a)) {c : ThreeSpinor → ℂ}
    (hc : ∀ z ψ, c (spinCGroup.ofCircle (realCliffordForm 3 0) hQ₃ z • ψ) = z * c ψ)
    (hcc : ∀ a l, ContinuousAt c (spinorAt s o hR hR₁ hF φ (p a) l)) :
    ∃ τ : ∀ a, AssociatedBundle Circle Q ℂ (g a),
      (Continuous fun a ↦ TotalSpace.mk' ℂ (g a) (τ a)) ∧
        ∀ a l, τ a = AssociatedBundle.mk Circle l (c (spinorAt s o hR hR₁ hF φ (p a) l)) := by
  have := nonempty_fiber_of_nonempty Circle Q
  let g' : C(A, X) := ⟨g, (FiberBundle.continuous_proj axisRotationGroup _).comp hp⟩
  have hu : Continuous fun l : TotalSpace Circle ((g' : A → X) *ᵖ Q) ↦
      c (spinorAt s o hR hR₁ hF φ (p l.proj) l.snd) := by
    refine continuous_iff_continuousAt.2 fun l ↦ ContinuousAt.comp (g := c) (hcc _ _) ?_
    exact (continuousOn_univ.1 (continuousOn_spinorAt s o hR hR₁ hF hφ
      (hp.comp (FiberBundle.continuous_proj Circle _)).continuousOn
        (Pullback.continuous_lift Circle Q g').continuousOn)).continuousAt
  let σ := AssociatedBundle.continuousSectionEquiv.symm
    ⟨⟨_, hu⟩, fun a l z ↦ coord_spinorAt_smul s o hR hR₁ hF φ hc (p a) l z⟩
  let τ (a : A) : AssociatedBundle Circle Q ℂ (g a) := AssociatedBundle.pullbackEquiv g' a (σ.val a)
  refine ⟨τ, ((Pullback.continuous_lift ℂ _ g').comp
    ((AssociatedBundle.pullbackHomeomorph g').continuous.comp σ.property)).congr fun a ↦ ?_,
      fun a l ↦ ?_⟩
  · -- The pullback comparison sends `σ a` to `τ a`, and the lift places it over `g' a = g a`.
    rw [Function.comp_apply, Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
    exact Pullback.lift_mk (F := ℂ) (g' : A → X) a (τ a)
  · exact (congrArg (AssociatedBundle.pullbackEquiv g' a)
      (AssociatedBundle.continuousSectionEquiv_symm_apply (b := a) _ l)).trans
        (AssociatedBundle.pullbackEquiv_mk g' a l _)

/-- **The local equation of the zeros of the section of the twisting line.** Let `f` be a continuous
family of positively oriented orthonormal frames of `E` along a map `g : A → X`, with
`f(e₀) = R`, and suppose that the vector field `W` of the spinor field `φ` is nowhere a nonnegative
multiple of `R` along `g`. Write `W = w₀ f(e₀) + w₁ f(e₁) + w₂ f(e₂)`. Then the line has a
continuous frame `τ` along `g` in which the section given by `φ` is `w₁ - i w₂`. -/
theorem exists_planeFieldTwistSection_eq_smul {A : Type*} [TopologicalSpace A] {g : A → X}
    {f : ∀ a, ℝ³ ≃ₗᵢ[ℝ] E (g a)}
    (hf : Continuous fun a ↦ (⟨g a, f a⟩ : OrthonormalFrameBundle ℝ F E ℝ³))
    (hfR : ∀ a, f a (EuclideanSpace.single 0 1) = R (g a))
    (hfo : ∀ a, Orientation.map (Fin 3) (f a).toLinearEquiv o = s (g a))
    (hW : ∀ a, ¬SameRay ℝ (R (g a)) (vectorField φ (g a))) :
    ∃ τ : ∀ a, AssociatedBundle Circle Q ℂ (g a),
      (Continuous fun a ↦ TotalSpace.mk' ℂ (g a) (τ a)) ∧ ∀ a, τ a ≠ 0 ∧
        planeFieldTwistSection s o hR hR₁ hF φ (g a) =
          starRingEnd ℂ ⟨(f a).symm (vectorField φ (g a)) 1,
            (f a).symm (vectorField φ (g a)) 2⟩ • τ a := by
  -- The frames `f` as a continuous family of points of the bundle of adapted frames.
  let p (a : A) : (planeFieldFrameLift s o hR hR₁ hF).P (g a) :=
    ⟨.ofFrame (f a), mk_mem_sectionFrames_iff.2 (hfR a), mem_orientedFrames_iff.2 (hfo a)⟩
  -- `planeFieldFrameLift` is by definition a `reductionLift`, whose frame map is continuous and
  -- inducing, and it sends `p a` to its frame `f a` (`planeFieldFrameLift_toFrame`).
  have hp : Continuous fun a ↦ TotalSpace.mk' axisRotationGroup (g a) (p a) :=
    (isInducing_reductionLift_toFrame
      (isLocallyTrivialReduction_planeFieldFrames s o hR hR₁ hF)).continuous_iff.2
        (hf.congr fun a ↦ (planeFieldFrameLift_toFrame s o hR hR₁ hF ⟨g a, p a⟩).symm)
  -- The frame is `[ℓ, (2 i conj β)⁻¹]`, since `w₁ - i w₂ = 2 i α conj β`.
  let c (ψ : ThreeSpinor) : ℂ := (2 * Complex.I * starRingEnd ℂ ψ.snd)⁻¹
  have hc (z : Circle) (ψ : ThreeSpinor) :
      c (spinCGroup.ofCircle (realCliffordForm 3 0) hQ₃ z • ψ) = z * c ψ := by
    simp only [c, ThreeSpinor.snd_ofCircle_smul, map_mul, mul_inv, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_inv, inv_inv]
    ring
  have h₀ (a : A) (l : Q (g a)) :
      2 * Complex.I * starRingEnd ℂ (spinorAt s o hR hR₁ hF φ (p a) l).snd ≠ 0 := by
    simpa using mt (snd_spinorAt_eq_zero_iff s o hR hR₁ hF φ (p a) l).1 (hW a)
  obtain ⟨τ, hτc, hτ⟩ := exists_mk_coord_spinorAt s o hR hR₁ hF hφ hp hc
    fun a l ↦ ContinuousAt.inv₀ (by fun_prop) (h₀ a l)
  refine ⟨τ, hτc, fun a ↦ ⟨?_, ?_⟩⟩
  · rw [hτ a (nonempty_fiber_of_nonempty Circle Q (g a)).some, ne_eq,
      AssociatedBundle.mk_eq_zero_iff]
    exact inv_ne_zero (h₀ a _)
  · let l := (nonempty_fiber_of_nonempty Circle Q (g a)).some
    have hw := toVector_spinorAt s o hR hR₁ hF φ (p a) l
    rw [Fiber.frame_ofFrame] at hw
    rw [planeFieldTwistSection_eq_mk_spinorAt s o hR hR₁ hF φ (p a) l, hτ a l,
      AssociatedBundle.smul_mk, ← hw, ThreeSpinor.conj_toVector, smul_eq_mul]
    refine congrArg _ ?_
    rw [mul_left_comm, mul_inv_cancel_right₀ (h₀ a _)]

end SpinCStructure

end TauCeti

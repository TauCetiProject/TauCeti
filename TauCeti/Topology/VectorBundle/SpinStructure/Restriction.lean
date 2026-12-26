/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.Topology.FiberBundle.SubsetFiber
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.SectionComplement
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.UnitSection
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Restricting a `Spinᶜ` structure to the complement of a unit section

Let `s` be a `Spinᶜ` structure of rank `n + 1` on a vector bundle `E` with fibre inner products,
with principal `Spinᶜ(n + 1)`-bundle `P`, and let `σ` be a continuous section of unit vectors of
`E`. Let `W` be a vector bundle of rank `n` with fibre inner products and `ι x : W x → E x`
fibrewise linear isometries, continuous on total spaces, whose ranges are orthogonal to `σ`, so
that `E = ι W ⊕ ℝ σ`. For the tangent bundle of a manifold along its boundary, `W` is the tangent
bundle of the boundary and `σ` the outward normal.

The points of `P` whose frames send the last coordinate vector to `σ`
(`TauCeti.SpinCStructure.sectionPoints`) form, fibre by fibre, the fibres
`TauCeti.SpinCStructure.SectionFiber s σ` (a `TauCeti.SubsetFiber`), on which `Spinᶜ(n)` acts
through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)` (`CliffordAlgebra.realCliffordSpinCInclusion`).
They form a principal `Spinᶜ(n)`-bundle (`TauCeti.SpinCStructure.sectionFiberBundle`,
`TauCeti.SpinCStructure.principalBundle_sectionFiber`): the adapted points are a locally trivial
reduction of `P` to the last-vector stabilizer
(`TauCeti.SpinCStructure.isLocallyTrivialReduction_sectionPoints`), which the inclusion identifies
with `Spinᶜ(n)` (`CliffordAlgebra.realCliffordSpinCContinuousMulEquivLastStabilizer`).

The **restriction** `TauCeti.SpinCStructure.restrict` is the `Spinᶜ` structure on `W` with this
principal bundle, whose frame at an adapted point `p` is the frame `ψ : ℝⁿ ≃ W x` with
`ι (ψ v) = φ (v, 0)` for the frame `φ` of `p` (`TauCeti.OrthonormalFrameBundle.complementFrame`,
`TauCeti.SpinCStructure.restrict_frameAt_toLp`).

The determinant line of `s` is the determinant line of the restriction, by `[p, w] ↦ [p, w]` for
adapted points `p` (`TauCeti.SpinCStructure.determinantLineRestrictEquiv`), continuously on total
spaces, so the restriction has the same first Chern class as `s`
(`TauCeti.SpinCStructure.firstChernClass_restrict`). The adapted points are a lift of the frame
bundle of `E` along `Spinᶜ(n) → Spinᶜ(n + 1) → SO(n + 1)`
(`TauCeti.SpinCStructure.sectionLift`), whose induced `Spinᶜ` structure is `s` again
(`TauCeti.SpinCStructure.sectionLiftEquiv`); so the determinant line of `s` is the line associated
to the extension of the adapted points along `Spinᶜ(n) → Spinᶜ(n + 1)`, which is the determinant
line of the restriction (`TauCeti.PrincipalBundle.Extend.associatedEquivOfEquivariant`) because this
inclusion preserves the determinant character (`CliffordAlgebra.det_realCliffordSpinCInclusion`).

## Main definitions

* `TauCeti.SpinCStructure.SectionFiber s σ`: the points of `s` adapted to `σ`, with the right
  action of `Spinᶜ(n)`.
* `TauCeti.SpinCStructure.sectionFiberBundle`: the adapted points as a fibre bundle with fibre
  `Spinᶜ(n)`.
* `TauCeti.SpinCStructure.sectionLift`: the adapted points as a lift of the frame bundle of `E`
  along `Spinᶜ(n) → SO(n + 1)`.
* `TauCeti.SpinCStructure.sectionLiftEquiv`: the `Spinᶜ` structure induced by this lift is `s`.
* `TauCeti.SpinCStructure.restrict`: the restriction of `s` to a `Spinᶜ` structure on `W`.
* `TauCeti.SpinCStructure.determinantLineRestrictEquiv`: the determinant line of `s` is that of
  its restriction.

## Main results

* `TauCeti.SpinCStructure.principalBundle_sectionFiber`: the adapted points form a principal
  `Spinᶜ(n)`-bundle.
* `TauCeti.SpinCStructure.restrict_frameAt_toLp`: the frame of the restriction at `p` sends `v` to
  the frame of `p` applied to `(v, 0)`, read in `E` through `ι`.
* `TauCeti.SpinCStructure.continuous_determinantLineRestrictEquiv`: the identification of
  determinant lines is continuous on total spaces.
* `TauCeti.SpinCStructure.firstChernClass_restrict`: the restriction has the same first Chern
  class.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces) and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite Set Topology
open scoped RealInnerProductSpace

universe w

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ} (s : SpinCStructure F E (n + 1)) (σ : ∀ x, E x)

/-! ### The adapted points as a principal `Spinᶜ(n)`-bundle -/

section Fiber

/-- The points of `s` over `x` adapted to `σ`: those whose frames send the last coordinate vector
to `σ x`. With the subspace topology of the fibre of `s`, and the right action of `Spinᶜ(n)`
through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`, they are the fibres of a principal
`Spinᶜ(n)`-bundle when `n ≥ 1` and `σ` is a continuous section of unit vectors
(`TauCeti.SpinCStructure.principalBundle_sectionFiber`). -/
abbrev SectionFiber (x : X) : Type w :=
  SubsetFiber (s.sectionPoints σ) x

variable {s σ} [NeZero n]

/-- `Spinᶜ(n)` acts on the adapted points through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`, whose
image is the last-vector stabilizer, which keeps them adapted: the restricted action of the
stabilizer (`TauCeti.reductionMulAction`) along `Spinᶜ(n) ≃ Stab`. -/
instance SectionFiber.instMulAction (x : X) :
    MulAction (realCliffordSpinCGroupZero n)ᵐᵒᵖ (s.SectionFiber σ x) :=
  letI := reductionMulAction (H := realCliffordSpinCLastStabilizer n)
    (S := {p : s.P x | (⟨x, p⟩ : TotalSpace _ s.P) ∈ s.sectionPoints σ})
    fun _ hp _ hg ↦ smul_mem_sectionPoints _ hp _ hg
  MulAction.compHom _ (MonoidHom.op (realCliffordSpinCEquivLastStabilizer n).toMonoidHom)

/-- `g ∈ Spinᶜ(n)` acts on an adapted point as its image in `Spinᶜ(n + 1)`. -/
@[simp]
theorem SectionFiber.val_smul {x : X} (g : (realCliffordSpinCGroupZero n)ᵐᵒᵖ)
    (p : s.SectionFiber σ x) :
    (g • p).val = op (realCliffordSpinCInclusion n g.unop) • p.val :=
  letI := reductionMulAction (H := realCliffordSpinCLastStabilizer n)
    (S := {p : s.P x | (⟨x, p⟩ : TotalSpace _ s.P) ∈ s.sectionPoints σ})
    fun _ hp _ hg ↦ smul_mem_sectionPoints _ hp _ hg
  (congrArg Subtype.val (MulAction.compHom_smul_def
    (MonoidHom.op (realCliffordSpinCEquivLastStabilizer n).toMonoidHom) g
    (p : {p : s.P x | (⟨x, p⟩ : TotalSpace _ s.P) ∈ s.sectionPoints σ}))).trans
    ((coe_reductionMulAction_smul _ _ _).trans
      (congrArg (op · • p.val) (coe_realCliffordSpinCEquivLastStabilizer_apply n g.unop)))

/-- `Spinᶜ(n)` acts on `s.sectionPoints σ` through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`: the
restricted action of the last-vector stabilizer along `Spinᶜ(n) ≃ Stab`. -/
@[instance_reducible]
private def sectionPointsMulAction :
    MulAction (realCliffordSpinCGroupZero n)ᵐᵒᵖ (s.sectionPoints σ) :=
  letI := reductionMulAction (smul_mem_sectionPoints (s := s) (σ := σ))
  MulAction.compHom _ (MonoidHom.op (realCliffordSpinCEquivLastStabilizer n).toMonoidHom)

/-- `g ∈ Spinᶜ(n)` acts on a point of `s.sectionPoints σ` as its image in `Spinᶜ(n + 1)`. -/
private theorem coe_sectionPointsMulAction_smul (g : (realCliffordSpinCGroupZero n)ᵐᵒᵖ)
    (p : s.sectionPoints σ) :
    letI := sectionPointsMulAction (s := s) (σ := σ)
    ((g • p : s.sectionPoints σ) : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) =
      op (realCliffordSpinCInclusion n g.unop) • (p : TotalSpace _ s.P) :=
  letI := reductionMulAction (smul_mem_sectionPoints (s := s) (σ := σ))
  (congrArg Subtype.val (MulAction.compHom_smul_def
    (MonoidHom.op (realCliffordSpinCEquivLastStabilizer n).toMonoidHom) g p)).trans
    ((coe_reductionMulAction_smul _ _ p).trans
      (congrArg (op · • p.val) (coe_realCliffordSpinCEquivLastStabilizer_apply n g.unop)))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E))
  (hσ₁ : ∀ y, ‖σ y‖ = 1)

variable (s) in
include hσ hσ₁ in
/-- The atlas of the adapted points with fibre `Spinᶜ(n)`: the equivariant trivializations with
fibre the last-vector stabilizer (`TauCeti.SpinCStructure.isLocallyTrivialReduction_sectionPoints`),
followed by the identification of the stabilizer with `Spinᶜ(n)`. -/
private def sectionAtlas :
    MapFiber.Atlas (realCliffordSpinCGroupZero n)
      (fun p : s.sectionPoints σ ↦
        (p : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P).proj) :=
  MapFiber.Atlas.ofTrivAt
    (fun x ↦ Trivialization.transFiberHomeomorph
      ((isLocallyTrivialReduction_sectionPoints (s := s) hσ hσ₁).atlas.trivAt x)
      (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.toHomeomorph)
    (isLocallyTrivialReduction_sectionPoints (s := s) hσ hσ₁).atlas.mem_baseSet_trivAt

private theorem sectionAtlas_charts :
    (sectionAtlas s hσ hσ₁).charts = range fun x ↦ Trivialization.transFiberHomeomorph
      ((isLocallyTrivialReduction_sectionPoints (s := s) hσ hσ₁).atlas.trivAt x)
      (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.toHomeomorph :=
  MapFiber.Atlas.charts_ofTrivAt _ _

variable (s) in
/-- **The adapted points form a fibre bundle** with fibre `Spinᶜ(n)`, for a continuous section of
unit vectors. -/
@[instance_reducible]
def sectionFiberBundle : FiberBundle (realCliffordSpinCGroupZero n) (s.SectionFiber σ) :=
  (sectionAtlas s hσ hσ₁).fiberBundleOfHomeomorph
    (SubsetFiber.totalSpaceHomeomorph (s.sectionPoints σ) (realCliffordSpinCGroupZero n))
    (fun _ ↦ rfl) SubsetFiber.isInducing_totalSpaceMk

variable (s) in
/-- **The adapted points form a principal `Spinᶜ(n)`-bundle**, for a continuous section of unit
vectors: the trivializations of the reduction to the last-vector stabilizer turn its action into
right multiplication, and the identification of the stabilizer with `Spinᶜ(n)` is a group
isomorphism. -/
theorem principalBundle_sectionFiber :
    letI := s.sectionFiberBundle hσ hσ₁
    PrincipalBundle (realCliffordSpinCGroupZero n) (s.SectionFiber σ) := by
  let := sectionPointsMulAction (s := s) (σ := σ)
  refine (sectionAtlas s hσ hσ₁).principalBundle_of_homeomorph _ _ _
    (fun x q g ↦ Subtype.ext ((congrArg (TotalSpace.mk x) (SectionFiber.val_smul g q)).trans
      (coe_sectionPointsMulAction_smul g
        (SubsetFiber.totalSpaceHomeomorph _ (realCliffordSpinCGroupZero n) ⟨x, q⟩)).symm))
    fun t ht p hp g ↦ ?_
  rw [sectionAtlas_charts] at ht
  obtain ⟨x, rfl⟩ := ht
  let ψ := realCliffordSpinCContinuousMulEquivLastStabilizer n
  have hgp : op ((ψ g : realCliffordSpinCLastStabilizer n) : realCliffordSpinCGroupZero (n + 1)) •
      (p : TotalSpace _ s.P) ∈ s.sectionPoints σ :=
    smul_mem_sectionPoints _ p.property _ (ψ g).property
  have hsmul : op g • p = ⟨_, hgp⟩ := by
    let := reductionMulAction (smul_mem_sectionPoints (s := s) (σ := σ))
    rw [MulAction.compHom_smul_def, ← realCliffordSpinCContinuousMulEquivLastStabilizer_toMulEquiv]
    exact reductionMulAction_smul_eq_mk smul_mem_sectionPoints (ψ g) p hgp
  simp only [Bundle.Trivialization.transFiberHomeomorph_apply, hsmul,
    (isLocallyTrivialReduction_sectionPoints (s := s) hσ hσ₁).atlas_trivAt_mk_smul x (ψ g) p hgp hp]
  exact (map_mul ψ.symm _ _).trans (congrArg (_ * ·) (ψ.symm_apply_apply g))

/-! ### The adapted points as a lift of the frame bundle of `E` -/

/-- The proof that the standard form on `ℝⁿ⁺¹` is nonzero, on which `Spinᶜ(n + 1)` depends. -/
local notation "hQ₁" =>
  QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm (n + 1) 0)

variable (s) in
/-- **The adapted points of `s` as a lift of the frame bundle of `E`** along
`Spinᶜ(n) → Spinᶜ(n + 1) → SO(n + 1)`: its frame at an adapted point is the frame of that point in
`s`. -/
@[expose] def sectionLift :
    OrthonormalFrameLift F E (n + 1) (realCliffordSpinCGroupZero n)
      (((QuadraticMap.specialOrthogonalGroup (realCliffordForm (n + 1) 0)).subtype.comp
        (spinCGroup.toSpecialOrthogonal (realCliffordForm (n + 1) 0) hQ₁)).comp
          (realCliffordSpinCInclusionContinuousMonoidHom n : realCliffordSpinCGroupZero n →*
            realCliffordSpinCGroupZero (n + 1))) where
  P := s.SectionFiber σ
  fiberBundle := s.sectionFiberBundle hσ hσ₁
  principal := s.principalBundle_sectionFiber hσ hσ₁
  toFrame p := ⟨p.proj, s.frameAt p.snd.val⟩
  continuous_toFrame :=
    (s.continuous_toFrame.comp SubsetFiber.continuous_totalSpaceMk_val).congr fun _ ↦ s.toFrame_mk _
  proj_toFrame _ := rfl
  toFrame_smul x p g v := by
    refine congrArg (TotalSpace.mk' F x) ?_
    simp only [SectionFiber.val_smul, unop_op]
    exact s.frameAt_smul p.val (realCliffordSpinCInclusion n g) v

@[simp]
theorem sectionLift_P : (s.sectionLift hσ hσ₁).P = s.SectionFiber σ :=
  (rfl)

/-- The frame of an adapted point in the lift is its frame in `s`. -/
@[simp]
theorem sectionLift_toFrame (p : TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :
    (s.sectionLift hσ hσ₁).toFrame p = ⟨p.proj, s.frameAt p.snd.val⟩ :=
  (rfl)

/-- The frame of an adapted point `p` in the lift is the frame of `p` in `s`. -/
@[simp]
theorem frameAt_sectionLift {x : X} (p : (s.sectionLift hσ hσ₁).P x) :
    (s.sectionLift hσ hσ₁).frameAt p = s.frameAt p.val :=
  OrthonormalFrameBundle.mk_eq_mk_iff.1 ((OrthonormalFrameLift.toFrame_mk _ p).symm.trans
    (s.sectionLift_toFrame hσ hσ₁ ⟨x, p⟩))

end Fiber

/-! ### The `Spinᶜ` structure of the adapted points -/

section Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  {n : ℕ} [NeZero n] (s : SpinCStructure F E (n + 1)) {σ : ∀ x, E x}
  (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1)

/-- **The adapted points recover `s`**: the `Spinᶜ` structure induced by the lift of the adapted
points along `Spinᶜ(n) → Spinᶜ(n + 1)` is equivalent to `s`, by `[p, h] ↦ p • h`. -/
noncomputable def sectionLiftEquiv :
    ((s.sectionLift hσ hσ₁).extendSpinC
      (realCliffordSpinCInclusionContinuousMonoidHom n : realCliffordSpinCGroupZero n →*
        realCliffordSpinCGroupZero (n + 1))
      (realCliffordSpinCInclusionContinuousMonoidHom n).continuous rfl).Equiv s :=
  (s.sectionLift hσ hσ₁).extendSpinCEquivOfEquivariant _ _ rfl s (fun _ p ↦ p.val)
    (fun _ p g ↦ SectionFiber.val_smul (op g) p) SubsetFiber.continuous_totalSpaceMk_val
    fun _ p ↦ s.toFrame_mk p.val

/-- The equivalence with `s` sends `[p, h]` to `p • h`. -/
@[simp]
theorem sectionLiftEquiv_toEquiv_mk (x : X) (p : (s.sectionLift hσ hσ₁).P x)
    (h : realCliffordSpinCGroupZero (n + 1)) :
    (s.sectionLiftEquiv hσ hσ₁).toEquiv x
        (PrincipalBundle.Extend.mk
          (realCliffordSpinCInclusionContinuousMonoidHom n : realCliffordSpinCGroupZero n →*
            realCliffordSpinCGroupZero (n + 1))
          (realCliffordSpinCInclusionContinuousMonoidHom n).continuous p h) = op h • p.val :=
  OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_mk (s.sectionLift hσ hσ₁) _ _ _ s _ _
    _ _ x p h

/-- The equivalence with `s` sends the class `[p, 1]` of an adapted point `p` to `p` itself. -/
@[simp]
theorem sectionLiftEquiv_toEquiv_inl (x : X) (p : (s.sectionLift hσ hσ₁).P x) :
    (s.sectionLiftEquiv hσ hσ₁).toEquiv x
        (PrincipalBundle.Extend.inl
          (realCliffordSpinCInclusionContinuousMonoidHom n : realCliffordSpinCGroupZero n →*
            realCliffordSpinCGroupZero (n + 1))
          (realCliffordSpinCInclusionContinuousMonoidHom n).continuous p) = p.val :=
  OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_inl (s.sectionLift hσ hσ₁) _ _ _ s _
    _ _ _ x p

end Equiv

/-! ### The restriction to the complement of the section -/

section Restrict

variable [NeZero n] {σ} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1)
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {W : X → Type w}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  {ι : ∀ x, W x →ₗᵢ[ℝ] E x} (hισ : ∀ x w, ⟪ι x w, σ x⟫ = 0) (hF' : finrank ℝ F' = n)
  (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))

omit [NeZero n] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] in
/-- The frame of an adapted point is adapted to `σ`. -/
theorem SectionFiber.mk_frameAt_mem_sectionFrames {x : X} (p : s.SectionFiber σ x) :
    (⟨x, s.frameAt p.val⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin (n + 1)))) ∈
      OrthonormalFrameBundle.sectionFrames F σ (WithLp.toLp 2 (Pi.single (Fin.last n) 1)) :=
  OrthonormalFrameBundle.mk_mem_sectionFrames_iff.2 (mk_mem_sectionPoints_iff.1 p.property)

/-- **The restriction of a `Spinᶜ` structure to the complement of a unit section.** For a
continuous section `σ` of unit vectors of `E` and fibrewise linear isometries `ι x : W x → E x`,
continuous on total spaces, whose ranges are orthogonal to `σ`, with `W` of rank `n`, a `Spinᶜ`
structure `s` on `E` of rank `n + 1` restricts to the `Spinᶜ` structure on `W` whose principal
`Spinᶜ(n)`-bundle consists of the points of `s` adapted to `σ`, and whose frame at such a point,
with frame `φ` in `s`, is the frame `ψ` of `W` with `ι (ψ v) = φ (v, 0)`
(`TauCeti.SpinCStructure.restrict_frameAt_toLp`). -/
@[expose] def restrict : SpinCStructure F' W n where
  P := s.SectionFiber σ
  fiberBundle := s.sectionFiberBundle hσ hσ₁
  principal := s.principalBundle_sectionFiber hσ hσ₁
  toFrame p := OrthonormalFrameBundle.complementFrame F' hισ
    (SectionFiber.mk_frameAt_mem_sectionFrames s p.snd)
    fun x ↦ (VectorBundle.finrank_eq ℝ F' W x).trans hF'
  continuous_toFrame :=
    have : FiniteDimensional ℝ F' := Module.finite_of_finrank_pos (hF' ▸ NeZero.pos n)
    (OrthonormalFrameBundle.continuous_complementFrame hισ
      (fun x ↦ (VectorBundle.finrank_eq ℝ F' W x).trans hF') hι).comp
      ((s.sectionLift hσ hσ₁).continuous_toFrame.subtype_mk
        fun p ↦ SectionFiber.mk_frameAt_mem_sectionFrames s p.snd)
  proj_toFrame _ := rfl
  toFrame_smul x p g v := by
    have hW (y : X) : finrank ℝ (W y) = n := (VectorBundle.finrank_eq ℝ F' W y).trans hF'
    refine congrArg (TotalSpace.mk' F' x) ((ι x).injective ?_)
    refine (OrthonormalFrameBundle.complementFrame_frame_toLp hισ
      (SectionFiber.mk_frameAt_mem_sectionFrames s (op g • p)) hW v).trans
      (Eq.trans ?_ (OrthonormalFrameBundle.complementFrame_frame_toLp hισ
        (SectionFiber.mk_frameAt_mem_sectionFrames s p) hW _).symm)
    rw [SectionFiber.val_smul, unop_op, s.frameAt_smul]
    simp

@[simp]
theorem restrict_P : (s.restrict hσ hσ₁ hισ hF' hι).P = s.SectionFiber σ :=
  (rfl)

/-- The frame of an adapted point in the restriction is the restriction of its frame in `s` to the
complement of `σ`. -/
@[simp]
theorem restrict_toFrame (p : TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :
    (s.restrict hσ hσ₁ hισ hF' hι).toFrame p = OrthonormalFrameBundle.complementFrame F' hισ
      (SectionFiber.mk_frameAt_mem_sectionFrames s p.snd)
      fun x ↦ (VectorBundle.finrank_eq ℝ F' W x).trans hF' :=
  (rfl)

/-- **The frame of the restriction** at an adapted point `p`, read in `E` through `ι`, sends `v` to
the frame of `p` in `s` applied to `(v, 0)`. -/
@[simp]
theorem restrict_frameAt_toLp {x : X} (p : s.SectionFiber σ x) (v : Fin n → ℝ) :
    ι x ((s.restrict hσ hσ₁ hισ hF' hι).frameAt p (WithLp.toLp 2 v)) =
      s.frameAt p.val (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) v 0)) := by
  have h := (s.restrict hσ hσ₁ hισ hF' hι).toFrame_mk p
  refine (congrArg (ι x) (TotalSpace.mk_inj.1 (congrArg (fun q ↦
    (⟨q.proj, q.frame (WithLp.toLp 2 v)⟩ : TotalSpace F' W)) h)).symm).trans ?_
  exact OrthonormalFrameBundle.complementFrame_frame_toLp (F' := F') hισ
    (SectionFiber.mk_frameAt_mem_sectionFrames s p)
    (fun y ↦ (VectorBundle.finrank_eq ℝ F' W y).trans hF') v

end Restrict

/-! ### The determinant line of the restriction -/

section DeterminantLine

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  {n : ℕ} [NeZero n] (s : SpinCStructure F E (n + 1)) {σ : ∀ x, E x}
  (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1)
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {W : X → Type}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  {ι : ∀ x, W x →ₗᵢ[ℝ] E x} (hισ : ∀ x w, ⟪ι x w, σ x⟫ = 0) (hF' : finrank ℝ F' = n)
  (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))

/-- The identity of `ℂ`, from the determinant model of `Spinᶜ(n)` to that of `Spinᶜ(n + 1)`. -/
private def determinantModelEquiv : DeterminantModel n ≃L[ℂ] DeterminantModel (n + 1) :=
  DeterminantModel.toComplex.toContinuousLinearEquiv.trans
    DeterminantModel.toComplex.symm.toContinuousLinearEquiv

/-- The inclusion `Spinᶜ(n) → Spinᶜ(n + 1)` preserves the determinant character, so the identity of
`ℂ` is equivariant from the determinant model of `Spinᶜ(n)` to that of `Spinᶜ(n + 1)`. -/
private theorem determinantModelEquiv_smul (g : realCliffordSpinCGroupZero n)
    (w : DeterminantModel n) :
    determinantModelEquiv (g • w) = realCliffordSpinCInclusionContinuousMonoidHom n g •
      determinantModelEquiv w :=
  DeterminantModel.toComplex.injective (by
    simp [determinantModelEquiv, DeterminantModel.toComplex_smul])

/-- **The determinant line of `s` is the determinant line of its restriction**, at a fibre:
`[p, w] ↦ [p, w]` for an adapted point `p`
(`TauCeti.SpinCStructure.determinantLineRestrictEquiv_mk`). The equivalence of `s` with the
`Spinᶜ` structure induced by the adapted points (`TauCeti.SpinCStructure.sectionLiftEquiv`)
identifies the determinant line of `s` with the line associated to the extension of the adapted
points along `Spinᶜ(n) → Spinᶜ(n + 1)`, which is the determinant line of the restriction
(`TauCeti.PrincipalBundle.Extend.associatedEquivOfEquivariant`) since this inclusion preserves the
determinant character (`CliffordAlgebra.det_realCliffordSpinCInclusion`). -/
def determinantLineRestrictEquiv (x : X) :
    s.determinantLine x ≃L[ℂ] (s.restrict hσ hσ₁ hισ hF' hι).determinantLine x :=
  ((s.sectionLiftEquiv hσ hσ₁).toPrincipalBundleEquiv.associatedContinuousLinearEquiv ℂ
      (DeterminantModel (n + 1)) x).symm.trans
    (PrincipalBundle.Extend.associatedEquivOfEquivariant (P := (s.restrict hσ hσ₁ hισ hF' hι).P)
      (realCliffordSpinCInclusionContinuousMonoidHom n :
        realCliffordSpinCGroupZero n →* realCliffordSpinCGroupZero (n + 1))
      (realCliffordSpinCInclusionContinuousMonoidHom n).continuous determinantModelEquiv
      determinantModelEquiv_smul x).symm

/-- The identification of determinant lines sends `[p, w]` to `[p, w]` for an adapted point
`p`. -/
@[simp]
theorem determinantLineRestrictEquiv_mk {x : X} (p : (s.restrict hσ hσ₁ hισ hF' hι).P x)
    (w : DeterminantModel (n + 1)) :
    s.determinantLineRestrictEquiv hσ hσ₁ hισ hF' hι x
        (AssociatedBundle.mk (realCliffordSpinCGroupZero (n + 1)) p.val w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero n) p
        (DeterminantModel.toComplex.symm (DeterminantModel.toComplex w)) := by
  let incl := realCliffordSpinCInclusionContinuousMonoidHom n
  -- The two identifications composing `determinantLineRestrictEquiv`, applied in turn.
  have h₁ : ((s.sectionLiftEquiv hσ hσ₁).toPrincipalBundleEquiv.associatedContinuousLinearEquiv ℂ
      (DeterminantModel (n + 1)) x).symm
        (AssociatedBundle.mk (realCliffordSpinCGroupZero (n + 1)) p.val w) =
      AssociatedBundle.mk (realCliffordSpinCGroupZero (n + 1))
        (PrincipalBundle.Extend.inl (incl : realCliffordSpinCGroupZero n →*
          realCliffordSpinCGroupZero (n + 1)) incl.continuous p) w := by
    rw [← sectionLiftEquiv_toEquiv_inl s hσ hσ₁ x p]
    exact PrincipalBundle.Equiv.associatedContinuousLinearEquiv_symm_mk _ _ _
  have h₂ := PrincipalBundle.Extend.associatedEquivOfEquivariant_symm_mk
    (P := (s.restrict hσ hσ₁ hισ hF' hι).P)
    (incl : realCliffordSpinCGroupZero n →* realCliffordSpinCGroupZero (n + 1)) incl.continuous
    determinantModelEquiv determinantModelEquiv_smul p 1 w
  rw [one_smul, ← PrincipalBundle.Extend.inl_def] at h₂
  exact (congrArg (PrincipalBundle.Extend.associatedEquivOfEquivariant
    (P := (s.restrict hσ hσ₁ hισ hF' hι).P)
    (incl : realCliffordSpinCGroupZero n →* realCliffordSpinCGroupZero (n + 1)) incl.continuous
    determinantModelEquiv determinantModelEquiv_smul x).symm h₁).trans h₂

/-- **The identification of determinant lines is continuous** on total spaces, as a composite of
two identifications of associated bundles that are. -/
theorem continuous_determinantLineRestrictEquiv :
    Continuous fun v : TotalSpace (DeterminantModel (n + 1)) s.determinantLine ↦
      TotalSpace.mk' (DeterminantModel n) v.proj
        (s.determinantLineRestrictEquiv hσ hσ₁ hισ hF' hι v.proj v.snd) := by
  have h₁ := PrincipalBundle.Equiv.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ)
    (F := DeterminantModel (n + 1)) (s.sectionLiftEquiv hσ hσ₁).toPrincipalBundleEquiv.symm
  simp only [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_symm] at h₁
  exact (PrincipalBundle.Extend.continuous_associatedEquivOfEquivariant_symm
    (P := (s.restrict hσ hσ₁ hισ hF' hι).P) _
    (realCliffordSpinCInclusionContinuousMonoidHom n).continuous determinantModelEquiv
    determinantModelEquiv_smul).comp h₁

end DeterminantLine

/-! ### The first Chern class of the restriction -/

section FirstChernClass

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
  {n : ℕ} [NeZero n] (s : SpinCStructure F E (n + 1)) {σ : ∀ x, E x}
  (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1)
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {W : X → Type}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  {ι : ∀ x, W x →ₗᵢ[ℝ] E x} (hισ : ∀ x w, ⟪ι x w, σ x⟫ = 0) (hF' : finrank ℝ F' = n)
  (hι : Continuous fun v : TotalSpace F' W ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F E))

/-- **Restriction to the complement of a unit section preserves the first Chern class**:
`c₁(s.restrict) = c₁(s)`, by the continuous identification of determinant lines
(`TauCeti.SpinCStructure.determinantLineRestrictEquiv`). -/
@[simp]
theorem firstChernClass_restrict :
    (s.restrict hσ hσ₁ hισ hF' hι).firstChernClass = s.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact (complexEulerClass_eq_of_fiberwise (DeterminantModel.finrank_eq_one n)
    (DeterminantModel.finrank_eq_one (n + 1))
    (φ := s.determinantLineRestrictEquiv hσ hσ₁ hισ hF' hι)
    (s.continuous_determinantLineRestrictEquiv hσ hσ₁ hισ hF' hι)).symm

end FirstChernClass

end TauCeti.SpinCStructure

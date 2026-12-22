/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.SectionComplement
public import TauCeti.Topology.VectorBundle.SpinStructure.ExtendDeterminant
public import TauCeti.Topology.VectorBundle.SpinStructure.UnitSection
import TauCeti.Topology.VectorBundle.Associated.LinearMap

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
`TauCeti.SpinCStructure.SectionFiber s σ`, on which `Spinᶜ(n)` acts through the inclusion
`Spinᶜ(n) → Spinᶜ(n + 1)` (`CliffordAlgebra.realCliffordSpinCInclusion`). They form a principal
`Spinᶜ(n)`-bundle (`TauCeti.SpinCStructure.sectionFiberBundle`,
`TauCeti.SpinCStructure.principalBundle_sectionFiber`): the adapted points are a locally trivial
reduction of `P` to the last-vector stabilizer
(`TauCeti.SpinCStructure.isLocallyTrivialReduction_sectionPoints`), which the inclusion identifies
with `Spinᶜ(n)` (`CliffordAlgebra.realCliffordSpinCContinuousMulEquivLastStabilizer`).

The **restriction** `TauCeti.SpinCStructure.restrict` is the `Spinᶜ` structure on `W` with this
principal bundle, whose frame at an adapted point `p` is the frame `ψ : ℝⁿ ≃ W x` with
`ι (ψ v) = φ (v, 0)` for the frame `φ` of `p` (`TauCeti.OrthonormalFrameBundle.complementFrame`,
`TauCeti.SpinCStructure.restrict_frameAt_toLp`).

The restriction has the same first Chern class as `s`
(`TauCeti.SpinCStructure.firstChernClass_restrict`). The adapted points are also a lift of the frame
bundle of `E` along `Spinᶜ(n) → Spinᶜ(n + 1) → SO(n + 1)`
(`TauCeti.SpinCStructure.sectionLift`), whose induced `Spinᶜ` structure is `s` again
(`TauCeti.SpinCStructure.sectionLiftEquiv`); so the determinant line of `s` is the line associated
to the adapted points by `det ∘ (Spinᶜ(n) → Spinᶜ(n + 1))`
(`TauCeti.OrthonormalFrameLift.firstChernClass_extendSpinC`), which is the determinant character
of `Spinᶜ(n)` (`CliffordAlgebra.det_realCliffordSpinCInclusion`), that of the restriction.

## Main definitions

* `TauCeti.SpinCStructure.SectionFiber s σ`: the points of `s` adapted to `σ`, with the right
  action of `Spinᶜ(n)`.
* `TauCeti.SpinCStructure.sectionFiberBundle`: the adapted points as a fibre bundle with fibre
  `Spinᶜ(n)`.
* `TauCeti.SpinCStructure.sectionLift`: the adapted points as a lift of the frame bundle of `E`
  along `Spinᶜ(n) → SO(n + 1)`.
* `TauCeti.SpinCStructure.sectionLiftEquiv`: the `Spinᶜ` structure induced by this lift is `s`.
* `TauCeti.SpinCStructure.restrict`: the restriction of `s` to a `Spinᶜ` structure on `W`.

## Main results

* `TauCeti.SpinCStructure.principalBundle_sectionFiber`: the adapted points form a principal
  `Spinᶜ(n)`-bundle.
* `TauCeti.SpinCStructure.restrict_frameAt_toLp`: the frame of the restriction at `p` sends `v` to
  the frame of `p` applied to `(v, 0)`, read in `E` through `ι`.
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
`Spinᶜ(n)`-bundle (`TauCeti.SpinCStructure.principalBundle_sectionFiber`). -/
abbrev SectionFiber (x : X) : Type w :=
  {p : s.P x // (⟨x, p⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ}

variable {s σ} [NeZero n]

/-- `Spinᶜ(n)` acts on the adapted points through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`, whose
image fixes the last coordinate vector. -/
instance SectionFiber.instMulAction (x : X) :
    MulAction (realCliffordSpinCGroupZero n)ᵐᵒᵖ (s.SectionFiber σ x) where
  smul g p := ⟨op (realCliffordSpinCInclusion n g.unop) • p.val,
    smul_mem_sectionPoints _ p.property _ (realCliffordSpinCInclusion_mem_lastStabilizer n _)⟩
  one_smul p := Subtype.ext <| by
    change op (realCliffordSpinCInclusion n (unop 1)) • p.val = p.val
    rw [unop_one, map_one, op_one, one_smul]
  mul_smul g h p := Subtype.ext <| by
    change op (realCliffordSpinCInclusion n (unop (g * h))) • p.val =
      op (realCliffordSpinCInclusion n g.unop) • op (realCliffordSpinCInclusion n h.unop) • p.val
    rw [unop_mul, map_mul, op_mul, mul_smul]

/-- `g ∈ Spinᶜ(n)` acts on an adapted point as its image in `Spinᶜ(n + 1)`. -/
@[simp]
theorem SectionFiber.val_smul {x : X} (g : (realCliffordSpinCGroupZero n)ᵐᵒᵖ)
    (p : s.SectionFiber σ x) :
    (g • p).val = op (realCliffordSpinCInclusion n g.unop) • p.val :=
  (rfl)

/-- The topology on the total space of the adapted points induced from the total space of `s`. -/
instance : TopologicalSpace (TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :=
  .induced (fun p ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P))
    inferInstance

/-- The inclusion of the adapted points into the total space of `s` is continuous. -/
theorem continuous_sectionFiber_val :
    Continuous fun p : TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ) ↦
      (⟨p.proj, p.snd.val⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) :=
  continuous_induced_dom

variable (s σ) in
/-- The total space of the adapted points is the set `s.sectionPoints σ`. -/
def sectionFiberTotalSpaceHomeomorph :
    TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ) ≃ₜ s.sectionPoints σ :=
  Equiv.toHomeomorphOfIsInducing
    { toFun p := ⟨⟨p.proj, p.snd.val⟩, p.snd.property⟩
      invFun p := ⟨p.val.proj, ⟨p.val.snd, p.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    (IsInducing.subtypeVal.of_comp_iff.1 (IsInducing.induced _))

@[simp]
theorem coe_sectionFiberTotalSpaceHomeomorph_apply
    (p : TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :
    (sectionFiberTotalSpaceHomeomorph s σ p :
        TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) =
      ⟨p.proj, p.snd.val⟩ :=
  (rfl)

/-- Each fibre of the adapted points is embedded in their total space, since each fibre of `s` is
embedded in its total space. -/
theorem SectionFiber.isInducing_totalSpaceMk (x : X) :
    IsInducing (TotalSpace.mk x :
      s.SectionFiber σ x → TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :=
  (IsInducing.induced _).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing (realCliffordSpinCGroupZero (n + 1)) s.P x).comp
      (IsEmbedding.subtypeVal (p := fun q : s.P x ↦
        (⟨x, q⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) ∈
          s.sectionPoints σ)).isInducing :
        IsInducing fun p : s.SectionFiber σ x ↦
        (⟨x, p.val⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P))

/-- `Spinᶜ(n)` acts on `s.sectionPoints σ` through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`. -/
@[instance_reducible]
private def sectionPointsMulAction :
    MulAction (realCliffordSpinCGroupZero n)ᵐᵒᵖ (s.sectionPoints σ) where
  smul g p := ⟨op (realCliffordSpinCInclusion n g.unop) • (p : TotalSpace _ s.P),
    smul_mem_sectionPoints _ p.property _ (realCliffordSpinCInclusion_mem_lastStabilizer n _)⟩
  one_smul p := Subtype.ext <| by
    change op (realCliffordSpinCInclusion n (unop 1)) • p.val = p.val
    rw [unop_one, map_one, op_one, one_smul]
  mul_smul g h p := Subtype.ext <| by
    change op (realCliffordSpinCInclusion n (unop (g * h))) • p.val =
      op (realCliffordSpinCInclusion n g.unop) • op (realCliffordSpinCInclusion n h.unop) • p.val
    rw [unop_mul, map_mul, op_mul, mul_smul]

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
  (sectionAtlas s hσ hσ₁).fiberBundleOfHomeomorph (sectionFiberTotalSpaceHomeomorph s σ)
    (fun _ ↦ rfl) SectionFiber.isInducing_totalSpaceMk

variable (s) in
/-- **The adapted points form a principal `Spinᶜ(n)`-bundle**, for a continuous section of unit
vectors: the trivializations of the reduction to the last-vector stabilizer turn its action into
right multiplication, and the identification of the stabilizer with `Spinᶜ(n)` is a group
isomorphism. -/
theorem principalBundle_sectionFiber :
    letI := s.sectionFiberBundle hσ hσ₁
    PrincipalBundle (realCliffordSpinCGroupZero n) (s.SectionFiber σ) := by
  let := sectionPointsMulAction (s := s) (σ := σ)
  refine (sectionAtlas s hσ hσ₁).principalBundle_of_homeomorph _ _ _ (fun _ _ _ ↦ rfl)
    fun t ht p hp g ↦ ?_
  rw [sectionAtlas_charts] at ht
  obtain ⟨x, rfl⟩ := ht
  let ψ := realCliffordSpinCContinuousMulEquivLastStabilizer n
  have hgp : op ((ψ g : realCliffordSpinCLastStabilizer n) : realCliffordSpinCGroupZero (n + 1)) •
      (p : TotalSpace _ s.P) ∈ s.sectionPoints σ :=
    smul_mem_sectionPoints _ p.property _ (ψ g).property
  have hsmul : op g • p = ⟨_, hgp⟩ :=
    Subtype.ext <| by
      change op (realCliffordSpinCInclusion n g) • p.val =
        op ((ψ g : realCliffordSpinCLastStabilizer n) : realCliffordSpinCGroupZero (n + 1)) • p.val
      rw [coe_realCliffordSpinCContinuousMulEquivLastStabilizer_apply]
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
          (realCliffordSpinCInclusion n)) where
  P := s.SectionFiber σ
  fiberBundle := s.sectionFiberBundle hσ hσ₁
  principal := s.principalBundle_sectionFiber hσ hσ₁
  toFrame p := ⟨p.proj, s.frameAt p.snd.val⟩
  continuous_toFrame :=
    (s.continuous_toFrame.comp continuous_sectionFiber_val).congr fun _ ↦ s.toFrame_mk _
  proj_toFrame _ := rfl
  toFrame_smul x p g v :=
    congrArg (TotalSpace.mk' F x) (s.frameAt_smul p.val (realCliffordSpinCInclusion n g) v)

@[simp]
theorem sectionLift_P : (s.sectionLift hσ hσ₁).P = s.SectionFiber σ :=
  (rfl)

/-- The frame of an adapted point in the lift is its frame in `s`. -/
@[simp]
theorem sectionLift_toFrame (p : TotalSpace (realCliffordSpinCGroupZero n) (s.SectionFiber σ)) :
    (s.sectionLift hσ hσ₁).toFrame p = ⟨p.proj, s.frameAt p.snd.val⟩ :=
  (rfl)

end Fiber

/-! ### The `Spinᶜ` structure of the adapted points -/

section Equiv

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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
    (fun _ _ _ ↦ rfl) continuous_sectionFiber_val fun _ p ↦ s.toFrame_mk p.val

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
      (((s.continuous_toFrame.comp continuous_sectionFiber_val).congr
        fun _ ↦ s.toFrame_mk _).subtype_mk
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

/-- **The frame of the restriction** at an adapted point `p`, read in `E` through `ι`, sends `v` to
the frame of `p` in `s` applied to `(v, 0)`. -/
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

/-- The identity of `ℂ`, from the determinant model of `Spinᶜ(n)` to the model of `Spinᶜ(n)` acting
through the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`. -/
private def determinantModelEquiv :
    DeterminantModel n ≃L[ℂ]
      LiftDeterminantModel (realCliffordSpinCInclusionContinuousMonoidHom n) :=
  DeterminantModel.toComplex.toContinuousLinearEquiv.trans
    LiftDeterminantModel.toComplex.symm.toContinuousLinearEquiv

/-- The inclusion `Spinᶜ(n) → Spinᶜ(n + 1)` preserves the determinant character, so the identity of
`ℂ` is `Spinᶜ(n)`-equivariant from the determinant model of `Spinᶜ(n)` to the model of the
inclusion. -/
private theorem determinantModelEquiv_smul (g : realCliffordSpinCGroupZero n)
    (w : DeterminantModel n) :
    determinantModelEquiv (g • w) = g • determinantModelEquiv w :=
  LiftDeterminantModel.toComplex.injective (by
    simp [determinantModelEquiv, DeterminantModel.toComplex_smul])

/-- **Restriction to the complement of a unit section preserves the first Chern class**:
`c₁(s.restrict) = c₁(s)`. The determinant line of `s` is the line associated to its adapted points
by the determinant character of `Spinᶜ(n + 1)` restricted to `Spinᶜ(n)`, which is the determinant
character of `Spinᶜ(n)`, defining the determinant line of the restriction. -/
theorem firstChernClass_restrict :
    (s.restrict hσ hσ₁ hισ hF' hι).firstChernClass = s.firstChernClass := by
  let incl := realCliffordSpinCInclusionContinuousMonoidHom n
  rw [← (s.sectionLiftEquiv hσ hσ₁).firstChernClass_eq,
    OrthonormalFrameLift.firstChernClass_extendSpinC (s.sectionLift hσ hσ₁) incl rfl,
    firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  refine complexEulerClass_eq_of_fiberwise (LiftDeterminantModel.finrank_eq_one incl)
    (DeterminantModel.finrank_eq_one n)
    (φ := AssociatedBundle.continuousLinearEquiv (P := (s.restrict hσ hσ₁ hισ hF' hι).P)
      determinantModelEquiv determinantModelEquiv_smul) ?_
  refine (Continuous.associatedBundleContinuousLinearMap (G := realCliffordSpinCGroupZero n)
    (P := (s.restrict hσ hσ₁ hισ hF' hι).P)
    (F₂ := LiftDeterminantModel (realCliffordSpinCInclusionContinuousMonoidHom n))
    (L := (determinantModelEquiv (n := n) : DeterminantModel n →L[ℂ] _))
    (hL := determinantModelEquiv_smul) (f := TotalSpace.proj) (v := TotalSpace.snd)
    continuous_id).congr fun v ↦ ?_
  simp only [← AssociatedBundle.coe_continuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  rfl

end FirstChernClass

end TauCeti.SpinCStructure

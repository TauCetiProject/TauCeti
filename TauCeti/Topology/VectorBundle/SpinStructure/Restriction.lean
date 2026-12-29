/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Restriction
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.UnitSection

/-!
# Restricting a `Spinᶜ` structure to the orthogonal complement of a unit section

Let `E'` be a real vector bundle with fibre inner products, of rank `n + 1 ≥ 2`, with a continuous
section `σ` of unit vectors, and let `E` be a vector bundle identified with the orthogonal
complements of `σ` by fibrewise linear isometries `ι x : E x ≃ (ℝ ∙ σ x)ᗮ`, through which the total
space of `E` is a subspace of the total space of `E'`. For a Riemannian manifold `M` with boundary,
`E'` is the restriction of `TM` to `∂M`, `σ` is a unit normal and `E = T∂M`. This file restricts a
`Spinᶜ` structure `s` on `E'` to a `Spinᶜ` structure on `E`
(`TauCeti.SpinCStructure.restrict`).

**The reduction.** The points of `s` whose frames send the last coordinate vector `eₙ` of `ℝⁿ⁺¹`
to `σ` (`TauCeti.SpinCStructure.sectionPoints`) form a principal bundle for the last-vector
stabilizer `H ⊆ Spinᶜ(n + 1)` (`TauCeti.SpinCStructure.isLocallyTrivialReduction_sectionPoints`).
The frame `φ` of such a point restricts to the frame `v ↦ ι⁻¹ (φ (v, 0))` of `E`
(`TauCeti.OrthonormalFrameBundle.restrict`), and an element `h ∈ H` acts on the restricted frames
through the rotation of the element of `Spinᶜ(n)` it comes from. So the adapted points are a lift of
the orthonormal frame bundle of `E` along `H ≅ Spinᶜ(n) → SO(n)`
(`TauCeti.SpinCStructure.sectionPointsLift`).

**The restriction.** Extending its structure group along the inverse `H ≅ Spinᶜ(n)` of the inclusion
`Spinᶜ(n) → Spinᶜ(n + 1)` (`CliffordAlgebra.realCliffordSpinCContinuousMulEquivLastStabilizer`)
gives the restricted `Spinᶜ` structure. The frame of the point `[p, 1]` over an adapted point `p` is
the restriction of the frame of `p` (`TauCeti.SpinCStructure.coe_apply_frameAt_restrict_inl`).
An equivalence `s ≃ t` keeps adapted points adapted, so it restricts to an equivalence of the
restrictions (`TauCeti.OrthonormalFrameLift.Equiv.restrict`).

**The determinant line.** The inclusion `Spinᶜ(n) → Spinᶜ(n + 1)` preserves the determinant
character `[s, z] ↦ z²` (`CliffordAlgebra.det_realCliffordSpinCInclusion`), and the adapted points
include into the principal bundle of `s` equivariantly. So the two structures have the same first
Chern class (`TauCeti.SpinCStructure.firstChernClass_restrict`); no map between their determinant
lines is constructed.

The normal is the *last* frame vector here, as in `TauCeti.SpinCStructure.sectionPoints`, whereas
the stabilization `TauCeti.SpinCStructure.stabilize` puts the unit section first; comparing the two
requires reordering the frame and is not done here.

## Main definitions

* `TauCeti.SpinCStructure.sectionPointsLift`: the points of `s` adapted to `σ`, with their
  restricted frames, as a lift of the orthonormal frame bundle of `E` along the stabilizer.
* `TauCeti.SpinCStructure.restrict`: the restriction of `s` to a `Spinᶜ` structure on `E`.
* `TauCeti.OrthonormalFrameLift.Equiv.restrict`: an equivalence of `Spinᶜ` structures restricts to
  an equivalence of their restrictions, so restriction is defined on isomorphism classes.

## Main results

* `TauCeti.SpinCStructure.toFrame_restrict_inl`: the frame of `[p, 1]` in the restriction is the
  restriction of the frame of `p`.
* `TauCeti.SpinCStructure.coe_apply_frameAt_restrict_inl`: the frame of `[p, 1]` in the restriction
  sends `v` to the vector `ι⁻¹ (φ (v, 0))`, for the frame `φ` of `p`.
* `TauCeti.SpinCStructure.firstChernClass_restrict`: restriction preserves the first Chern class.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces) and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CliffordAlgebra MulOpposite

/-- The inverse `H ≅ Spinᶜ(n)` of the inclusion of `Spinᶜ(n)` onto the last-vector stabilizer
`H ⊆ Spinᶜ(n + 1)`. -/
local notation "σH" n =>
  MonoidHom.ofClass (MulEquivClass.toMulEquiv
    (ContinuousMulEquiv.symm (CliffordAlgebra.realCliffordSpinCContinuousMulEquivLastStabilizer n)))

/-- The rotation homomorphism `Spinᶜ(n) → SO(n) → GL(ℝⁿ)`. -/
local notation "rotation" n =>
  MonoidHom.comp
    (Subgroup.subtype (TauCeti.QuadraticMap.specialOrthogonalGroup (TauCeti.realCliffordForm n 0)))
    (CliffordAlgebra.spinCGroup.toSpecialOrthogonal (TauCeti.realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (TauCeti.nondegenerate_realCliffordForm n 0)))

namespace TauCeti.SpinCStructure

section Restrict

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] {n : ℕ} [NeZero n] {σ : ∀ x, E' x}
  (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F' E')) (hσ₁ : ∀ x, ‖σ x‖ = 1)
  {ι : ∀ x, E x ≃ₗᵢ[ℝ] (ℝ ∙ σ x)ᗮ}
  (hι : Topology.IsInducing fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **The adapted points as a lift of the frame bundle of `E`.** The points of a `Spinᶜ` structure
`s` on `E'` whose frames send the last coordinate vector to the unit section `σ`, as a principal
bundle for the last-vector stabilizer `H ⊆ Spinᶜ(n + 1)`, together with the restricted frames
`v ↦ ι⁻¹ (φ (v, 0))` of `E`: a lift of the orthonormal frame bundle of `E` along
`H ≅ Spinᶜ(n) → SO(n)`. -/
@[expose] def sectionPointsLift (s : SpinCStructure F' E' (n + 1)) :
    OrthonormalFrameLift F E n (realCliffordSpinCLastStabilizer n) ((rotation n).comp (σH n)) where
  P := PrincipalBundle.ReductionFiber (s.sectionPoints σ)
  act := PrincipalBundle.reductionFiberMulAction smul_mem_sectionPoints
  fiberBundle :=
    PrincipalBundle.reductionFiberBundle (isLocallyTrivialReduction_sectionPoints hσ hσ₁)
  principal := PrincipalBundle.principalBundle_reductionFiber _ smul_mem_sectionPoints
  toFrame p := OrthonormalFrameBundle.restrict ι
    ⟨⟨p.proj, s.frameAt p.snd.val⟩, mk_frameAt_mem_sectionFrames p.snd.property⟩
  continuous_toFrame := by
    refine ((OrthonormalFrameBundle.continuous_restrict ι hι).comp
      ((s.continuous_toFrame.comp
        (PrincipalBundle.continuous_totalSpaceMk_reductionFiber_val _)).subtype_mk
          fun p ↦ toFrame_mem_sectionFrames p.snd.property)).congr fun p ↦ ?_
    -- The frame of `p` is `s.frameAt p` over the base point of `p` (`toFrame_mk`).
    exact congrArg (OrthonormalFrameBundle.restrict ι) (Subtype.ext (s.toFrame_mk _))
  proj_toFrame _ := rfl
  toFrame_smul x p g v := by
    refine TotalSpace.mk_inj.2 ((ι x).injective (Subtype.ext ?_))
    -- Read through `ι`, both sides are frames of `s` applied to vectors with last coordinate `0`,
    -- and `g` is the image of an element of `Spinᶜ(n)`, whose rotation fixes the last coordinate.
    dsimp only
    simp only [OrthonormalFrameBundle.coe_apply_frame_restrict_mk,
      PrincipalBundle.coe_reductionFiberMulAction_smul, unop_op, s.frameAt_smul]
    rw [← realCliffordSpinCInclusion_realCliffordSpinCContinuousMulEquivLastStabilizer_symm_apply
      n g]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass,
      MulEquiv.coe_toMulEquiv, toSpecialOrthogonal_realCliffordSpinCInclusion_snoc]

/-- The principal bundle of `sectionPointsLift` is that of the points of `s` adapted to `σ`. -/
@[simp]
theorem sectionPointsLift_P (s : SpinCStructure F' E' (n + 1)) :
    (s.sectionPointsLift hσ hσ₁ hι).P = PrincipalBundle.ReductionFiber (s.sectionPoints σ) :=
  (rfl)

/-- The frame of an adapted point `p` in `sectionPointsLift` is the restriction of the frame of `p`
in `s`. -/
@[simp]
theorem toFrame_sectionPointsLift (s : SpinCStructure F' E' (n + 1))
    (p : TotalSpace (realCliffordSpinCLastStabilizer n) (s.sectionPointsLift hσ hσ₁ hι).P) :
    (s.sectionPointsLift hσ hσ₁ hι).toFrame p = OrthonormalFrameBundle.restrict ι
      ⟨⟨p.proj, s.frameAt p.snd.val⟩, mk_frameAt_mem_sectionFrames p.snd.property⟩ :=
  (rfl)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The restriction of a `Spinᶜ` structure** on `E'` to a `Spinᶜ` structure on the bundle `E`
identified by `ι` with the orthogonal complements of the unit section `σ`: the extension of the
lift `sectionPointsLift` of the points adapted to `σ` along `H ≅ Spinᶜ(n)`. The frame of `[p, 1]`
over an adapted point `p` with frame `φ` is `v ↦ ι⁻¹ (φ (v, 0))`
(`TauCeti.SpinCStructure.coe_apply_frameAt_restrict_inl`). -/
@[expose] def restrict (s : SpinCStructure F' E' (n + 1)) : SpinCStructure F E n :=
  (s.sectionPointsLift hσ hσ₁ hι).extendSpinC (σH n)
    (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous rfl

/-- The principal bundle of the restriction of a `Spinᶜ` structure is the extension of the points
adapted to `σ` along `H ≅ Spinᶜ(n)`. -/
@[simp]
theorem restrict_P (s : SpinCStructure F' E' (n + 1)) :
    (s.restrict hσ hσ₁ hι).P =
      PrincipalBundle.Extend (s.sectionPointsLift hσ hσ₁ hι).P (σH n)
        (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous :=
  (rfl)

/-- **The frame of `[p, 1]`** in the restriction of a `Spinᶜ` structure, for a point `p` adapted
to `σ`, is the restriction of the frame of `p`. -/
@[simp]
theorem toFrame_restrict_inl (s : SpinCStructure F' E' (n + 1)) {x : X} (p : s.P x)
    (hp : (⟨x, p⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ) :
    (s.restrict hσ hσ₁ hι).toFrame ⟨x, PrincipalBundle.Extend.inl
        (P := (s.sectionPointsLift hσ hσ₁ hι).P) (σH n)
        (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous
        (⟨p, hp⟩ : PrincipalBundle.ReductionFiber (s.sectionPoints σ) x)⟩ =
      OrthonormalFrameBundle.restrict ι ⟨⟨x, s.frameAt p⟩, mk_frameAt_mem_sectionFrames hp⟩ :=
  (s.sectionPointsLift hσ hσ₁ hι).toFrame_extendSpinC_inl (σH n)
    (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous rfl x ⟨p, hp⟩

/-- **The frame of `[p, 1]` in the restriction.** For a point `p` of `s` over `x` adapted to `σ`,
the frame of the point `[p, 1]` of the restricted structure sends `v ∈ ℝⁿ` to the vector of `E x`
that `ι x` identifies with `φ (v, 0)`, where `φ` is the frame of `p`. -/
@[simp]
theorem coe_apply_frameAt_restrict_inl (s : SpinCStructure F' E' (n + 1)) {x : X} (p : s.P x)
    (hp : (⟨x, p⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((ι x ((s.restrict hσ hσ₁ hι).frameAt (PrincipalBundle.Extend.inl
        (P := (s.sectionPointsLift hσ hσ₁ hι).P) (σH n)
        (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous
        (⟨p, hp⟩ : PrincipalBundle.ReductionFiber (s.sectionPoints σ) x)) v) :
          (ℝ ∙ σ x)ᗮ) : E' x) =
      s.frameAt p (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)) := by
  -- The frame of `[p, 1]` is the restricted frame of `p` (`toFrame_restrict_inl`).
  have h := ((s.restrict hσ hσ₁ hι).toFrame_mk _).symm.trans (s.toFrame_restrict_inl hσ hσ₁ hι p hp)
  rw [OrthonormalFrameBundle.mk_eq_mk_iff.1 h]
  exact OrthonormalFrameBundle.coe_apply_frame_restrict_mk (F := F) ι _
    (mk_frameAt_mem_sectionFrames hp) v

end Restrict

/-! ### The first Chern class -/

section FirstChernClass

/- The first Chern class of a line bundle is defined for a base in the universe of the model fibre
`ℂ`, so here the base is a type in the lowest universe. -/
variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {F' : Type*}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E'] {n : ℕ} [NeZero n] {σ : ∀ x, E' x}
  (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F' E')) (hσ₁ : ∀ x, ‖σ x‖ = 1)
  {ι : ∀ x, E x ≃ₗᵢ[ℝ] (ℝ ∙ σ x)ᗮ}
  (hι : Topology.IsInducing fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **Restriction preserves the first Chern class**: the inclusion `Spinᶜ(n) → Spinᶜ(n + 1)`
preserves the determinant character, and the adapted points include equivariantly into the
principal bundle of `s`, so `c₁` of the restriction of `s` to the orthogonal complements of a unit
section is `c₁(s)`. -/
@[simp]
theorem firstChernClass_restrict (s : SpinCStructure F' E' (n + 1)) :
    (s.restrict hσ hσ₁ hι).firstChernClass = s.firstChernClass := by
  let L := s.sectionPointsLift hσ hσ₁ hι
  -- The inverse `H ≅ Spinᶜ(n)` and the inclusion `H ⊆ Spinᶜ(n + 1)`, as continuous homomorphisms.
  let ρ : realCliffordSpinCLastStabilizer n →ₜ* spinCGroup (realCliffordForm n 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)) :=
    { toMonoidHom := (σH n)
      continuous_toFun := (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous }
  let ι' : realCliffordSpinCLastStabilizer n →ₜ* spinCGroup (realCliffordForm (n + 1) 0)
      (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm (n + 1) 0)) :=
    { toMonoidHom := (realCliffordSpinCLastStabilizer n).subtype
      continuous_toFun := continuous_subtypeVal }
  -- Both carry the determinant characters to the same character of `H`.
  have hdet : (spinCGroup.detContinuousMonoidHom (realCliffordForm n 0) _).comp ρ =
      (spinCGroup.detContinuousMonoidHom (realCliffordForm (n + 1) 0) _).comp ι' := by
    -- `ρ` and `ι'` are the structure literals above, whose underlying maps are these.
    have hρ (h : realCliffordSpinCLastStabilizer n) :
        ρ h = (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm h := rfl
    have hι' (h : realCliffordSpinCLastStabilizer n) : ι' h = h := rfl
    refine ContinuousMonoidHom.ext fun h ↦ ?_
    simp only [ContinuousMonoidHom.comp_toFun, spinCGroup.detContinuousMonoidHom_apply]
    rw [hρ, hι', ← det_realCliffordSpinCInclusion,
      realCliffordSpinCInclusion_realCliffordSpinCContinuousMulEquivLastStabilizer_symm_apply]
  rw [firstChernClass_eq_characterFirstChernClass, firstChernClass_eq_characterFirstChernClass]
  -- `[p, 1] ↤ p ↦ p` compare the principal bundle `P ×_ρ Spinᶜ(n)` of the restriction, the adapted
  -- points `P` and the principal bundle of `s`, equivariantly along `ρ` and `ι'`.
  exact (PrincipalBundle.characterFirstChernClass_comp_of_equivariant L.P
      (PrincipalBundle.Extend L.P (σH n) ρ.continuous) ρ _
      (fun _ ↦ PrincipalBundle.Extend.inl (σH n) ρ.continuous)
      (fun _ _ _ ↦ PrincipalBundle.Extend.inl_smul _ _ _ _)
      (PrincipalBundle.Extend.continuous_inl _ _ _)).symm.trans
    (hdet ▸ PrincipalBundle.characterFirstChernClass_comp_of_equivariant L.P s.P ι' _
      (fun _ p ↦ p.val) (fun _ _ g ↦
        PrincipalBundle.coe_reductionFiberMulAction_smul smul_mem_sectionPoints (op g) _)
      (PrincipalBundle.continuous_totalSpaceMk_reductionFiber_val _))

end FirstChernClass

end TauCeti.SpinCStructure

namespace TauCeti.OrthonormalFrameLift

open SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [ContinuousFiberNorm F' E'] {n : ℕ} [NeZero n] {σ : ∀ x, E' x}
  (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F' E')) (hσ₁ : ∀ x, ‖σ x‖ = 1)
  {ι : ∀ x, E x ≃ₗᵢ[ℝ] (ℝ ∙ σ x)ᗮ}
  (hι : Topology.IsInducing fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- An equivalence of `Spinᶜ` structures restricts to an equivalence of their lifts of adapted
points, `p ↦ φ p`. -/
def Equiv.sectionPointsLift {s t : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t) :
    (s.sectionPointsLift hσ hσ₁ hι).Equiv (t.sectionPointsLift hσ hσ₁ hι) where
  toEquiv x := (φ.toEquiv x).subtypeEquiv fun p ↦ (φ.mk_toEquiv_mem_sectionPoints_iff p).symm
  continuous_toFun :=
    (PrincipalBundle.isInducing_totalSpaceMk_reductionFiber_val _ _).continuous_iff.2 <|
      φ.continuous_toFun.comp (PrincipalBundle.continuous_totalSpaceMk_reductionFiber_val _)
  continuous_invFun :=
    (PrincipalBundle.isInducing_totalSpaceMk_reductionFiber_val _ _).continuous_iff.2 <|
      φ.continuous_invFun.comp (PrincipalBundle.continuous_totalSpaceMk_reductionFiber_val _)
  map_smul x p g :=
    -- The action of `g ∈ H` on adapted points is by definition the action of `g` on `s.P x` and on
    -- `t.P x` (`PrincipalBundle.coe_reductionFiberMulAction_smul`), which `φ` intertwines.
    Subtype.ext (φ.map_smul x p.val g)
  toFrame_map x p :=
    -- Both are the restrictions of the same frame `s.frameAt p = t.frameAt (φ p)`.
    congrArg (OrthonormalFrameBundle.restrict ι)
      (Subtype.ext (congrArg (OrthonormalFrameBundle.mk x) (φ.frameAt_toEquiv p.val)))

/-- The equivalence of adapted points induced by `φ` sends `p` to `φ p`. -/
@[simp]
theorem Equiv.coe_sectionPointsLift_toEquiv_apply {s t : SpinCStructure F' E' (n + 1)}
    (φ : s.Equiv t) (x : X) (p : (s.sectionPointsLift hσ hσ₁ hι).P x) :
    Subtype.val (p := fun q : t.P x ↦
        (⟨x, q⟩ : TotalSpace (realCliffordSpinCGroupZero (n + 1)) t.P) ∈ t.sectionPoints σ)
      ((φ.sectionPointsLift hσ hσ₁ hι).toEquiv x p) = φ.toEquiv x p.val :=
  (rfl)

@[simp]
theorem Equiv.sectionPointsLift_refl (s : SpinCStructure F' E' (n + 1)) :
    (Equiv.refl s).sectionPointsLift hσ hσ₁ hι = Equiv.refl (s.sectionPointsLift hσ hσ₁ hι) :=
  Equiv.ext fun x p ↦ Subtype.ext <| by
    rw [coe_sectionPointsLift_toEquiv_apply, refl_toEquiv, refl_toEquiv,
      _root_.Equiv.refl_apply, _root_.Equiv.refl_apply]

@[simp]
theorem Equiv.sectionPointsLift_symm {s t : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t) :
    φ.symm.sectionPointsLift hσ hσ₁ hι = (φ.sectionPointsLift hσ hσ₁ hι).symm :=
  Equiv.ext fun x p ↦ Subtype.ext <| by
    rw [coe_sectionPointsLift_toEquiv_apply, symm_toEquiv, symm_toEquiv]
    refine (φ.toEquiv x).injective ?_
    rw [_root_.Equiv.apply_symm_apply, ← coe_sectionPointsLift_toEquiv_apply hσ hσ₁ hι φ,
      _root_.Equiv.apply_symm_apply]

@[simp]
theorem Equiv.sectionPointsLift_trans {s t u : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t)
    (ψ : t.Equiv u) :
    (φ.trans ψ).sectionPointsLift hσ hσ₁ hι =
      (φ.sectionPointsLift hσ hσ₁ hι).trans (ψ.sectionPointsLift hσ hσ₁ hι) :=
  Equiv.ext fun x p ↦ Subtype.ext <| by
    rw [coe_sectionPointsLift_toEquiv_apply, trans_toEquiv, trans_toEquiv,
      _root_.Equiv.trans_apply, _root_.Equiv.trans_apply, coe_sectionPointsLift_toEquiv_apply,
      coe_sectionPointsLift_toEquiv_apply]

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The restriction of an equivalence of `Spinᶜ` structures**: an equivalence `s ≃ t` induces an
equivalence of their restrictions to the orthogonal complements of `σ`, sending `[p, h]` to
`[φ p, h]`. So restriction is defined on isomorphism classes of `Spinᶜ` structures. -/
def Equiv.restrict {s t : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t) :
    (s.restrict hσ hσ₁ hι).Equiv (t.restrict hσ hσ₁ hι) :=
  (φ.sectionPointsLift hσ hσ₁ hι).extend (σH n)
    (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous (ρ' := rotation n) rfl
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply

/-- The restriction of an equivalence `φ` of `Spinᶜ` structures sends `[p, 1]` to `[φ p, 1]`. -/
@[simp]
theorem Equiv.restrict_toEquiv_inl {s t : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t) (x : X)
    (p : (s.sectionPointsLift hσ hσ₁ hι).P x) :
    (φ.restrict hσ hσ₁ hι).toEquiv x (PrincipalBundle.Extend.inl (σH n)
        (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous p) =
      PrincipalBundle.Extend.inl (σH n)
        (realCliffordSpinCContinuousMulEquivLastStabilizer n).symm.continuous
        ((φ.sectionPointsLift hσ hσ₁ hι).toEquiv x p) :=
  (φ.sectionPointsLift hσ hσ₁ hι).extend_toEquiv_inl _ _ _ _ _ x p

@[simp]
theorem Equiv.restrict_refl (s : SpinCStructure F' E' (n + 1)) :
    (Equiv.refl s).restrict hσ hσ₁ hι = Equiv.refl (s.restrict hσ hσ₁ hι) :=
  (congrArg (Equiv.extend _ _ _ _ _) (Equiv.sectionPointsLift_refl hσ hσ₁ hι s)).trans
    (Equiv.extend_refl _ _ _ _ _ _)

@[simp]
theorem Equiv.restrict_symm {s t : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t) :
    φ.symm.restrict hσ hσ₁ hι = (φ.restrict hσ hσ₁ hι).symm :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.sectionPointsLift_symm hσ hσ₁ hι)).trans
    (Equiv.extend_symm _ _ _ _ _ _)

@[simp]
theorem Equiv.restrict_trans {s t u : SpinCStructure F' E' (n + 1)} (φ : s.Equiv t)
    (ψ : t.Equiv u) :
    (φ.trans ψ).restrict hσ hσ₁ hι = (φ.restrict hσ hσ₁ hι).trans (ψ.restrict hσ hσ₁ hι) :=
  (congrArg (Equiv.extend _ _ _ _ _) (φ.sectionPointsLift_trans hσ hσ₁ hι ψ)).trans
    (Equiv.extend_trans _ _ _ _ _ _ _)

end TauCeti.OrthonormalFrameLift

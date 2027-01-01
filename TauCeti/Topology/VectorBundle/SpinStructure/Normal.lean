/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Orbit.Bundle
public import TauCeti.Topology.FiberBundle.Principal.Reduction
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Restriction
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.UnitSection
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restricting a real Spin structure along a unit normal

Given a continuous unit section of an inner product bundle with a Spin structure of rank
`n + 1`, for positive `n`, reduce the principal bundle to the frames adapted to that section.
Identifying the stabilizer with `Spin(n)` gives a Spin structure on any bundle isometrically
identified with the orthogonal complement. We compute its frame on the canonical points.

We first recover continuity of the fibre norm from the local orthonormal frames of the
given lift. In vector bundle coordinates, applying the inverse of the coordinate map of
a local orthonormal frame gives coordinates whose Euclidean norm is the fibre norm.

This is the real Spin analogue of the unit-section and restriction constructions for
Spinᶜ structures. The local rotations use the real Spin orbit bundle directly.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (restriction of Spin structures to hypersurfaces).
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter MulOpposite Set Topology
open scoped RealInnerProductSpace

namespace TauCeti.OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Every lift of the orthonormal frame bundle supplies a continuous fibre norm. -/
theorem continuousFiberNorm (s : OrthonormalFrameLift F E n G ρ) : ContinuousFiberNorm F E := by
  refine ⟨continuous_iff_continuousAt.mpr fun z ↦ ?_⟩
  let t := trivializationAt G s.P z.proj
  let e := trivializationAt F E z.proj
  have ht : z.proj ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  have he : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  let r : ∀ y, s.P y := fun y ↦ t.symm y 1
  have hr : ContinuousOn (fun y ↦ TotalSpace.mk' G y (r y)) t.baseSet :=
    t.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩
  let f : X → OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) :=
    fun y ↦ ⟨y, s.frameAt (r y)⟩
  have hf : ContinuousAt f z.proj :=
    (s.continuousOn_mk_frameAt hr).continuousAt (t.open_baseSet.mem_nhds ht)
  have hc : ContinuousAt (OrthonormalFrameBundle.coord e) (f z.proj) :=
    (OrthonormalFrameBundle.continuousOn_coord e).continuousAt
      (OrthonormalFrameBundle.continuous_proj.continuousAt (e.open_baseSet.mem_nhds he))
  have hi := OrthonormalFrameBundle.isInvertible_coord e (f z.proj) he
  have hp := (FiberBundle.continuous_proj F E).continuousAt (x := z)
  have ht' := (e.continuousAt (e.mem_source.mpr he)).snd
  let c := fun p : TotalSpace F E ↦ OrthonormalFrameBundle.coord e (f p.proj)
  have hmap : ContinuousAt c z := (hc.comp hf).comp hp
  have hinv := (hi.contDiffAt_map_inverse (n := 0)).continuousAt.comp (f := c) hmap
  refine (hinv.clm_apply ht').norm.congr ?_
  filter_upwards [hp (e.open_baseSet.mem_nhds he)] with p h
  change ‖(OrthonormalFrameBundle.coord e (f p.proj)).inverse (e p).2‖ = ‖p.snd‖
  rw [OrthonormalFrameBundle.inverse_coord_apply e (f p.proj) h p.snd,
    LinearIsometryEquiv.norm_map]

end TauCeti.OrthonormalFrameLift

section

open TauCeti

namespace CliffordAlgebra

variable (n : ℕ) [NeZero n]

/-- Stabilizer elements are the inclusions of their lower rank preimages. -/
theorem realCliffordSpinInclusion_stabilizer_symm_apply (y : realCliffordSpinLastStabilizer n) :
    realCliffordSpinInclusion n ((realCliffordSpinContinuousMulEquivLastStabilizer n).symm y) =
      y := by
  rw [← coe_realCliffordSpinStabilizerInclusion_apply,
    ← realCliffordSpinContinuousMulEquivLastStabilizer_apply,
    ContinuousMulEquiv.apply_symm_apply]

omit [NeZero n] in
/-- The included rotation agrees with the lower rank rotation on the first `n` coordinates. -/
theorem spinToSpecialOrthogonal_realCliffordSpinInclusion_snoc (x : realCliffordSpinGroupZero n)
    (v : Fin n → ℝ) :
    (spinToSpecialOrthogonal _ (realCliffordSpinInclusion n x) :
        (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Fin.snoc v 0) =
      Fin.snoc ((spinToSpecialOrthogonal _ x : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) 0 := by
  rw [coe_spinToSpecialOrthogonal_apply, coe_spinToSpecialOrthogonal_apply,
    ← realCliffordSpinInclusionIsometry_apply, ← realCliffordSpinInclusionIsometry_apply]
  rw [realCliffordSpinInclusion_eq_spinGroupMap,
    QuadraticMap.Isometry.spinGroupMap_spinVectorAction]

/-- **Continuous local rotations onto the unit sphere.** Near every unit vector `u₀` of `ℝⁿ⁺¹`
there is a map `g` to `Spin(n + 1)`, continuous near `u₀`, whose rotation carries the last
coordinate vector to `u` for every unit vector `u` near `u₀`. -/
theorem exists_continuousOn_realCliffordSpinGroupZero_toSpecialOrthogonal_last
    (u₀ : {x : Fin (n + 1) → ℝ // realCliffordForm (n + 1) 0 x = 1}) :
    ∃ U : Set {x : Fin (n + 1) → ℝ // realCliffordForm (n + 1) 0 x = 1},
      IsOpen U ∧ u₀ ∈ U ∧
      ∃ g : {x : Fin (n + 1) → ℝ // realCliffordForm (n + 1) 0 x = 1} →
          realCliffordSpinGroupZero (n + 1),
        ContinuousOn g U ∧ ∀ u ∈ U,
          (spinToSpecialOrthogonal _ (g u) :
              (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Pi.single (Fin.last n) 1) = u.val := by
  let h := (realCliffordUnitLevelHomeomorphSubtype (n + 1)).symm
  obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap n (h u₀)
  refine ⟨h ⁻¹' e.baseSet, e.open_baseSet.preimage h.continuous, he,
    fun u ↦ e.toOpenPartialHomeomorph.symm (h u, 1), ?_, fun u hu ↦ ?_⟩
  · exact e.continuousOn_symm_prodMk_left.comp h.continuous.continuousOn fun _ hu ↦ hu
  · have hproj := congrArg Subtype.val (e.proj_symm_apply' (x := 1) hu)
    simp only [realCliffordSpinOrbitMap_apply, SubMulAction.val_smul, spinGroup_smul_apply,
      coe_realCliffordSpinLastUnit, h, coe_realCliffordUnitLevelHomeomorphSubtype_symm_apply]
      at hproj
    rw [coe_spinToSpecialOrthogonal_apply, hproj]

end CliffordAlgebra

end

namespace TauCeti.SpinStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ} (s : SpinStructure F E (n + 1)) (σ : ∀ x, E x)

/-- The points of a `Spin` structure of rank `n + 1` whose frames send the last coordinate vector
of `ℝⁿ⁺¹` to the section `σ`. -/
def sectionPoints : Set (TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) :=
  s.toFrame ⁻¹'
    OrthonormalFrameBundle.sectionFrames F σ
      (WithLp.toLp 2 (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ))

variable {s σ}

/-- A point is adapted to `σ` when its frame sends the last coordinate vector to `σ`. -/
@[simp]
theorem mem_sectionPoints_iff {p : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P} :
    p ∈ s.sectionPoints σ ↔
      (s.toFrame p).frame (WithLp.toLp 2 (Pi.single (Fin.last n) 1)) = σ (s.toFrame p).proj :=
  OrthonormalFrameBundle.mem_sectionFrames_iff

/-- A point `p` over `x` is adapted exactly when its frame `s.frameAt p` sends the last coordinate
vector to `σ x`. -/
theorem mk_mem_sectionPoints_iff {x : X} {p : s.P x} :
    (⟨x, p⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ ↔
      s.frameAt p (WithLp.toLp 2 (Pi.single (Fin.last n) 1)) = σ x := by
  rw [sectionPoints, mem_preimage, s.toFrame_mk, OrthonormalFrameBundle.mk_mem_sectionFrames_iff]

/-- The frame of a point of `s` adapted to `σ` is a frame adapted to `σ`, the last coordinate vector
written as `EuclideanSpace.single`. -/
theorem toFrame_mem_sectionFrames
    {p : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P} (hp : p ∈ s.sectionPoints σ) :
    s.toFrame p ∈
      OrthonormalFrameBundle.sectionFrames F σ (EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
  simpa using mem_sectionPoints_iff.1 hp

/-- The frame of a point of `s` over `x` adapted to `σ` is a frame adapted to `σ`, the last
coordinate vector written as `EuclideanSpace.single`. -/
theorem mk_frameAt_mem_sectionFrames {x : X} {p : s.P x}
    (hp : (⟨x, p⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ) :
    (⟨x, s.frameAt p⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin (n + 1)))) ∈
      OrthonormalFrameBundle.sectionFrames F σ (EuclideanSpace.single (Fin.last n) (1 : ℝ)) :=
  s.toFrame_mk p ▸ toFrame_mem_sectionFrames hp

/-- The point `p • g` over `x` is adapted exactly when the frame of `p` sends the rotation by `g` of
the last coordinate vector to `σ x` (`TauCeti.OrthonormalFrameLift.frameAt_smul`). -/
theorem smul_mk_mem_sectionPoints_iff {x : X} {p : s.P x}
    (g : realCliffordSpinGroupZero (n + 1)) :
    (⟨x, op g • p⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ ↔
      s.frameAt p (WithLp.toLp 2
        ((spinToSpecialOrthogonal _ g : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
          (Pi.single (Fin.last n) 1))) = σ x := by
  rw [mk_mem_sectionPoints_iff, s.frameAt_smul, MonoidHom.comp_apply, Subgroup.coe_subtype]

/-- **The stabilizer of the adapted points.** An element `g` of `Spin(n + 1)` keeps a point
adapted to `σ` adapted exactly when its rotation fixes the last coordinate vector, that is, when
it lies in the last-vector stabilizer, the image of `Spin(n)`. -/
theorem smul_mem_sectionPoints_iff {p : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P}
    (hp : p ∈ s.sectionPoints σ) (g : realCliffordSpinGroupZero (n + 1)) :
    op g • p ∈ s.sectionPoints σ ↔ g ∈ realCliffordSpinLastStabilizer n := by
  obtain ⟨x, p⟩ := p
  rw [mk_mem_sectionPoints_iff] at hp
  rw [TotalSpace.smul_mk, smul_mk_mem_sectionPoints_iff, ← hp, (s.frameAt p).injective.eq_iff,
    (WithLp.toLp_injective 2).eq_iff, mem_realCliffordSpinLastStabilizer_iff,
    coe_spinToSpecialOrthogonal_apply]

/-- The last-vector stabilizer keeps the points adapted to `σ` adapted. -/
theorem smul_mem_sectionPoints :
    ∀ p ∈ s.sectionPoints σ, ∀ g ∈ realCliffordSpinLastStabilizer n,
      op g • p ∈ s.sectionPoints σ :=
  fun _ hp g ↦ (smul_mem_sectionPoints_iff hp g).mpr

/-! ### Local triviality -/

section Trivialization

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

variable (s σ) in
/-- The section `σ` read in the frame of a point `p`: the coordinate vector in `ℝⁿ⁺¹` of the value
of `σ` at the base point. -/
private def coords (p : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) : Fin (n + 1) → ℝ :=
  WithLp.ofLp ((s.toFrame p).frame.symm (σ (s.toFrame p).proj))

/-- The coordinates of a continuous section in the frames of a `Spin` structure are continuous,
by `TauCeti.OrthonormalFrameBundle.continuous_frame_symm_apply`. -/
private theorem continuous_coords (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) :
    Continuous (coords s σ) :=
  let : ContinuousFiberNorm F E := s.continuousFiberNorm
  (PiLp.continuous_ofLp 2 _).comp
    ((OrthonormalFrameBundle.continuous_frame_symm_apply hσ).comp s.continuous_toFrame)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- For a section of unit vectors, the coordinates in a frame form a unit vector. -/
private theorem realCliffordForm_coords (hσ₁ : ∀ y, ‖σ y‖ = 1)
    (p : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) :
    realCliffordForm (n + 1) 0 (coords s σ p) = 1 := by
  have h := realCliffordForm_zero_euclideanSpaceEquiv_eq_norm_sq
    ((s.toFrame p).frame.symm (σ (s.toFrame p).proj))
  rw [PiLp.coe_continuousLinearEquiv, LinearIsometryEquiv.norm_map, hσ₁, one_pow] at h
  rw [coords, h]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The frame of a point `p` over `x` sends its coordinate vector of `σ` to `σ x`. -/
private theorem frameAt_coords {x : X} (p : s.P x) :
    s.frameAt p (WithLp.toLp 2 (coords s σ ⟨x, p⟩)) = σ x := by
  rw [coords, WithLp.toLp_ofLp, s.toFrame_mk]
  exact LinearIsometryEquiv.apply_symm_apply _ _

variable [NeZero n]

/-- **The adapted points are a locally trivial reduction** of the principal `Spin(n + 1)`-bundle
to the last-vector stabilizer `Spin(n) ⊆ Spin(n + 1)`, for a `Spin` structure of rank
`n + 1 ≥ 2` and a continuous section `σ` of unit vectors: they are locally trivial with fibre the
stabilizer, by trivializations equivariant for its right action. -/
theorem isLocallyTrivialReduction_sectionPoints
    (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) (hσ₁ : ∀ y, ‖σ y‖ = 1) :
    IsLocallyTrivialReduction
      (TotalSpace.proj : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P → X)
      (realCliffordSpinLastStabilizer n) (s.sectionPoints σ) :=
  PrincipalBundle.isLocallyTrivialReduction_of_forall_exists_section
    (fun _ hp g ↦ smul_mem_sectionPoints_iff hp g) fun x ↦ by
  let t₀ := trivializationAt (realCliffordSpinGroupZero (n + 1)) s.P x
  have hx : x ∈ t₀.baseSet := mem_baseSet_trivializationAt _ _ x
  -- The local section of `P` given by `t₀`.
  let τ₀ : ∀ y, s.P y := fun y ↦ t₀.symm y 1
  have hτ₀ : ContinuousOn (fun y ↦ TotalSpace.mk' (realCliffordSpinGroupZero (n + 1)) y (τ₀ y))
      t₀.baseSet :=
    t₀.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩
  -- The section `σ` read in its frames, as a unit vector of `ℝⁿ⁺¹`.
  let u : X → {v : Fin (n + 1) → ℝ // realCliffordForm (n + 1) 0 v = 1} := fun y ↦
    ⟨coords s σ ⟨y, τ₀ y⟩, realCliffordForm_coords hσ₁ _⟩
  have hu : ContinuousOn u t₀.baseSet := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_coords hσ).comp_continuousOn hτ₀).domRestrict.subtype_mk _
  -- Rotations carrying the last coordinate vector to `u`, lifted to `Spin(n + 1)`.
  obtain ⟨U, hU, hxU, g, hg, hgu⟩ :=
    exists_continuousOn_realCliffordSpinGroupZero_toSpecialOrthogonal_last n (u x)
  let V := t₀.baseSet ∩ u ⁻¹' U
  have hV : IsOpen V := hu.isOpen_inter_preimage t₀.open_baseSet hU
  -- The corrected local section `τ₀ • g ∘ u` is adapted.
  have hτ : ContinuousOn (fun y ↦ TotalSpace.mk' (realCliffordSpinGroupZero (n + 1)) y
      (op (g (u y)) • τ₀ y)) V :=
    ContinuousOn.totalSpaceMk_smul (f := id) (p := τ₀) (hτ₀.mono inter_subset_left)
      (hg.comp (hu.mono inter_subset_left) fun _ hy ↦ hy.2)
  have hτS (y : X) (hy : y ∈ V) :
      (⟨y, op (g (u y)) • τ₀ y⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈
        s.sectionPoints σ := by
    rw [smul_mk_mem_sectionPoints_iff, hgu (u y) hy.2, frameAt_coords]
  exact ⟨V, hV, ⟨hx, hxU⟩, _, hτS, hτ⟩

end Trivialization

end TauCeti.SpinStructure

/-- The inverse `H ≅ Spin(n)` of the inclusion of `Spin(n)` onto the last-vector stabilizer
`H ⊆ Spin(n + 1)`. -/
local notation "σH" n =>
  MonoidHom.ofClass (MulEquivClass.toMulEquiv
    (ContinuousMulEquiv.symm (CliffordAlgebra.realCliffordSpinContinuousMulEquivLastStabilizer n)))

/-- The rotation homomorphism `Spin(n) → SO(n) → GL(ℝⁿ)`. -/
local notation "rotation" n =>
  MonoidHom.comp
    (Subgroup.subtype (TauCeti.QuadraticMap.specialOrthogonalGroup (TauCeti.realCliffordForm n 0)))
    (CliffordAlgebra.spinToSpecialOrthogonal (TauCeti.realCliffordForm n 0))

namespace TauCeti.SpinStructure

section Restrict

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : X → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {n : ℕ} [NeZero n] {σ : ∀ x, E' x}
  (hσ : Continuous fun x ↦ (⟨x, σ x⟩ : TotalSpace F' E')) (hσ₁ : ∀ x, ‖σ x‖ = 1)
  {ι : ∀ x, E x ≃ₗᵢ[ℝ] (ℝ ∙ σ x)ᗮ}
  (hι : Topology.IsInducing fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **The adapted points as a lift of the frame bundle of `E`.** The points of a `Spin` structure
`s` on `E'` whose frames send the last coordinate vector to the unit section `σ`, as a principal
bundle for the last-vector stabilizer `H ⊆ Spin(n + 1)`, together with the restricted frames
`v ↦ ι⁻¹ (φ (v, 0))` of `E`: a lift of the orthonormal frame bundle of `E` along
`H ≅ Spin(n) → SO(n)`. -/
@[expose] def sectionPointsLift (s : SpinStructure F' E' (n + 1)) :
    OrthonormalFrameLift F E n (realCliffordSpinLastStabilizer n) ((rotation n).comp (σH n)) where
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
    -- and `g` is the image of an element of `Spin(n)`, whose rotation fixes the last coordinate.
    dsimp only
    simp only [OrthonormalFrameBundle.coe_apply_frame_restrict_mk,
      PrincipalBundle.coe_reductionFiberMulAction_smul, unop_op, s.frameAt_smul]
    rw [← realCliffordSpinInclusion_stabilizer_symm_apply n g]
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_ofClass,
      MulEquiv.coe_toMulEquiv, spinToSpecialOrthogonal_realCliffordSpinInclusion_snoc]

/-- The principal bundle of `sectionPointsLift` is that of the points of `s` adapted to `σ`. -/
@[simp]
theorem sectionPointsLift_P (s : SpinStructure F' E' (n + 1)) :
    (s.sectionPointsLift hσ hσ₁ hι).P = PrincipalBundle.ReductionFiber (s.sectionPoints σ) :=
  (rfl)

/-- The frame of an adapted point `p` in `sectionPointsLift` is the restriction of the frame of `p`
in `s`. -/
@[simp]
theorem toFrame_sectionPointsLift (s : SpinStructure F' E' (n + 1))
    (p : TotalSpace (realCliffordSpinLastStabilizer n) (s.sectionPointsLift hσ hσ₁ hι).P) :
    (s.sectionPointsLift hσ hσ₁ hι).toFrame p = OrthonormalFrameBundle.restrict ι
      ⟨⟨p.proj, s.frameAt p.snd.val⟩, mk_frameAt_mem_sectionFrames p.snd.property⟩ :=
  (rfl)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The restriction of a `Spin` structure** on `E'` to a `Spin` structure on the bundle `E`
identified by `ι` with the orthogonal complements of the unit section `σ`: the extension of the
lift `sectionPointsLift` of the points adapted to `σ` along `H ≅ Spin(n)`. The frame of `[p, 1]`
over an adapted point `p` with frame `φ` is `v ↦ ι⁻¹ (φ (v, 0))`
(`TauCeti.SpinStructure.coe_apply_frameAt_restrict_inl`). -/
@[expose] def restrict (s : SpinStructure F' E' (n + 1)) : SpinStructure F E n :=
  (s.sectionPointsLift hσ hσ₁ hι).extend (ρ' := rotation n) (σH n)
    (realCliffordSpinContinuousMulEquivLastStabilizer n).symm.continuous rfl
    (fun g ↦ TauCeti.CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply n
      (spinToSpecialOrthogonal _ g))
    (fun v ↦ (continuous_spinVectorAction_apply (realCliffordForm n 0) v).congr fun g ↦
      (coe_spinToSpecialOrthogonal_apply _ g v).symm)

/-- The principal bundle of the restriction of a `Spin` structure is the extension of the points
adapted to `σ` along `H ≅ Spin(n)`. -/
@[simp]
theorem restrict_P (s : SpinStructure F' E' (n + 1)) :
    (s.restrict hσ hσ₁ hι).P =
      PrincipalBundle.Extend (s.sectionPointsLift hσ hσ₁ hι).P (σH n)
        (realCliffordSpinContinuousMulEquivLastStabilizer n).symm.continuous :=
  (rfl)

/-- **The frame of `[p, 1]`** in the restriction of a `Spin` structure, for a point `p` adapted
to `σ`, is the restriction of the frame of `p`. -/
@[simp]
theorem toFrame_restrict_inl (s : SpinStructure F' E' (n + 1)) {x : X} (p : s.P x)
    (hp : (⟨x, p⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ) :
    (s.restrict hσ hσ₁ hι).toFrame ⟨x, PrincipalBundle.Extend.inl
        (P := (s.sectionPointsLift hσ hσ₁ hι).P) (σH n)
        (realCliffordSpinContinuousMulEquivLastStabilizer n).symm.continuous
        (⟨p, hp⟩ : PrincipalBundle.ReductionFiber (s.sectionPoints σ) x)⟩ =
      OrthonormalFrameBundle.restrict ι ⟨⟨x, s.frameAt p⟩, mk_frameAt_mem_sectionFrames hp⟩ :=
  (s.sectionPointsLift hσ hσ₁ hι).toFrame_extend_inl (ρ' := rotation n) (σH n)
    (realCliffordSpinContinuousMulEquivLastStabilizer n).symm.continuous rfl _ _ x ⟨p, hp⟩

/-- **The frame of `[p, 1]` in the restriction.** For a point `p` of `s` over `x` adapted to `σ`,
the frame of the point `[p, 1]` of the restricted structure sends `v ∈ ℝⁿ` to the vector of `E x`
that `ι x` identifies with `φ (v, 0)`, where `φ` is the frame of `p`. -/
@[simp]
theorem coe_apply_frameAt_restrict_inl (s : SpinStructure F' E' (n + 1)) {x : X} (p : s.P x)
    (hp : (⟨x, p⟩ : TotalSpace (realCliffordSpinGroupZero (n + 1)) s.P) ∈ s.sectionPoints σ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ((ι x ((s.restrict hσ hσ₁ hι).frameAt (PrincipalBundle.Extend.inl
        (P := (s.sectionPointsLift hσ hσ₁ hι).P) (σH n)
        (realCliffordSpinContinuousMulEquivLastStabilizer n).symm.continuous
        (⟨p, hp⟩ : PrincipalBundle.ReductionFiber (s.sectionPoints σ) x)) v) :
          (ℝ ∙ σ x)ᗮ) : E' x) =
      s.frameAt p (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp v) 0)) := by
  -- The frame of `[p, 1]` is the restricted frame of `p` (`toFrame_restrict_inl`).
  have h := ((s.restrict hσ hσ₁ hι).toFrame_mk _).symm.trans (s.toFrame_restrict_inl hσ hσ₁ hι p hp)
  rw [OrthonormalFrameBundle.mk_eq_mk_iff.1 h]
  exact OrthonormalFrameBundle.coe_apply_frame_restrict_mk (F := F) ι _
    (mk_frameAt_mem_sectionFrames hp) v

end Restrict

end TauCeti.SpinStructure

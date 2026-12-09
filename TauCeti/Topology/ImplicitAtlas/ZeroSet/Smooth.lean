/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Smooth
public import TauCeti.Topology.ImplicitAtlas.ZeroSet
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The smooth enhancement of the zero-set atlas

Let `s : V → F` be a smooth map on an open subset `U` of a finite-dimensional real vector space,
and let `D` be a family of thickening data whose maps `λ_α` are smooth. The zero-set atlas
`TauCeti.ImplicitAtlas.ThickeningData.zeroSetAtlas` of `s` (Pardon, Definition 5.3.1) has as
regular locus `X_I^reg` the points of the thickening `X_I = s_I⁻¹(0)` at which the derivative of the
thickened section `s_I(b, e) = s b + ∑_(α ∈ I) λ_α(b)(e_α)` is surjective. This file shows that the
regular-level structures of these loci form a smooth enhancement of the atlas (Pardon, Definition
3.1.3), so that the zero-set atlas is a smooth implicit atlas.

* **The smooth structure.** `X_I^reg` is a regular level of `s_I` on the open set of
  `V × E_I` where `s_I` is defined and has surjective derivative. It carries the regular-level
  atlas of `TauCeti.regularLevelOnChartedSpace`, remodelled on `ℝ^(N I)` for
  `N I = dim V + dim E_I - dim F`
  (`TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace`,
  `TauCeti.ImplicitAtlas.ThickeningData.regLocusDim`). For this structure `X_I^reg` is a smooth
  manifold and its inclusion into `V × E_I` is smooth and tests smoothness of maps into it
  (`TauCeti.ImplicitAtlas.ThickeningData.contMDiff_coe_regLocus`,
  `TauCeti.ImplicitAtlas.ThickeningData.contMDiffAt_regLocus_iff`).
* **The footprint maps in local normal form.** Near a point `x` of `Z_IJ` over `X_I^reg`, the
  inverse function theorem for `q ↦ ((s_J q, e_(J \ I)), π q)`, with `π` a projection onto the
  kernel `K` of its derivative at `x`, straightens `X_J` to the slice `{0} × E_(J \ I) × K`, with
  `Z_IJ` going to `{0} × {0} × K`. In these coordinates let `τ : X_J^reg → X_I^reg` send a point
  to the footprint of the point of `Z_IJ` with the same kernel coordinate. Then `τ` agrees with
  `ψ_IJ` on `Z_IJ`, and `y ↦ (τ y, s_(J \ I) y)` is a local diffeomorphism at `x`, whose inverse
  sends `(z, e')` to the point with coordinates `((0, e'), k)` for the kernel coordinate `k` of
  the extension of `z` by zero.

The isotropy groups of the zero-set atlas are trivial and its Kuranishi maps are coordinate
projections, so the remaining axioms are immediate, and the structures form a smooth enhancement
(`TauCeti.ImplicitAtlas.ThickeningData.isSmoothEnhancement_zeroSetAtlas`).

## Main definitions

* `TauCeti.ImplicitAtlas.ThickeningData.regLocusDim`: the dimension `dim V + dim E_I - dim F`.
* `TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace`: the smooth structure of `X_I^reg`.

## Main results

* `TauCeti.ImplicitAtlas.ThickeningData.isManifold_regLocus`: `X_I^reg` is a smooth manifold.
* `TauCeti.ImplicitAtlas.ThickeningData.contMDiff_coe_regLocus`,
  `TauCeti.ImplicitAtlas.ThickeningData.contMDiffAt_regLocus_iff`: smooth maps out of and into
  `X_I^reg` are tested in `V × E_I`.
* `TauCeti.ImplicitAtlas.ThickeningData.isSmoothEnhancement_zeroSetAtlas`: the zero-set atlas of a
  smooth map is a smooth implicit atlas.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 3.1.3 and 5.3.1.
-/

public section

open Set Function Module Topology
open scoped Manifold ContDiff

namespace TauCeti.ImplicitAtlas.ThickeningData

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Type*} {E : A → Type*} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] {D : ThickeningData V F E} {U : Set V} {s : V → F}

/-! ### The smooth structure of the regular loci -/

section Structure

variable (D U s) in
/-- The open set of `V × E_I` where the thickened section `s_I` is defined and has surjective
derivative. The regular locus `X_I^reg` is the zero set of `s_I` in it. -/
private def regularDomain (I : Finset A) : Set (V × ((α : I) → E α)) :=
  {p | p ∈ D.thickeningDomain U I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p)}

/-- The domain of regularity of the thickened section is open. -/
private theorem isOpen_regularDomain [FiniteDimensional ℝ F] (hU : IsOpen U)
    (hs : ContDiffOn ℝ 1 s U) (I : Finset A) : IsOpen (D.regularDomain U s I) := by
  have hcd : ContDiffOn ℝ 1 (D.thickenedSection s I) (D.thickeningDomain U I) :=
    fun p hp ↦ (contDiffAt_thickenedSection hU hs D.contDiffOn_map hp).contDiffWithinAt
  exact (hcd.continuousOn_fderiv_of_isOpen (isOpen_thickeningDomain hU I)
    le_rfl).isOpen_inter_preimage (isOpen_thickeningDomain hU I) isOpen_setOf_surjective

variable (D U s) in
/-- The regular locus `X_I^reg` as a subtype of `V × E_I`: the zero set of the thickened section
in its domain of regularity. -/
private abbrev RegLevel (I : Finset A) : Type _ :=
  {p : V × ((α : I) → E α) // p ∈ D.thickening U s I ∧
    Surjective (fderiv ℝ (D.thickenedSection s I) p)}

variable (V F E) in
/-- The dimension `N I = dim V + dim E_I - dim F` of the regular loci `X_I^reg` of zero-set atlases
of maps `V → F` with obstruction spaces `E_α`. -/
noncomputable def regLocusDim (I : Finset A) : ℕ :=
  finrank ℝ (V × ((α : I) → E α)) - finrank ℝ F

/-- The points of `X_I^reg` are the zeros of `s_I` in its domain of regularity. -/
private theorem mem_regLevel_iff (I : Finset A) (p : V × ((α : I) → E α)) :
    (p ∈ D.thickening U s I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p)) ↔
      p ∈ D.regularDomain U s I ∧ D.thickenedSection s I p = 0 := by
  rw [mem_thickening]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨⟨h₁, h₃⟩, h₂⟩, fun ⟨⟨h₁, h₃⟩, h₂⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- The thickened section is `C^n` at the points of `X_I^reg` when `s` and the maps `λ_α` are. -/
private theorem contMDiffAt_thickenedSection_of_regLevel {n : WithTop ℕ∞} (hU : IsOpen U)
    (hs : ContDiffOn ℝ n s U) (hmap : ∀ α, ContDiffOn ℝ n (D.map α) (D.domain α))
    (I : Finset A) (p : V × ((α : I) → E α))
    (hp : p ∈ D.thickening U s I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p)) :
    ContMDiffAt 𝓘(ℝ, V × ((α : I) → E α)) 𝓘(ℝ, F) n (D.thickenedSection s I) p :=
  (contDiffAt_thickenedSection hU hs hmap (mem_thickening.1 hp.1).1).contMDiffAt

/-- The thickened section has a regular point at each point of `X_I^reg`. -/
private theorem isRegularPoint_thickenedSection (I : Finset A) (p : V × ((α : I) → E α))
    (hp : p ∈ D.thickening U s I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p)) :
    IsRegularPoint 𝓘(ℝ, V × ((α : I) → E α)) 𝓘(ℝ, F) (D.thickenedSection s I) p :=
  isRegularPoint_iff_surjective_fderiv.2 hp.2

variable [DecidableEq A] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [∀ α, FiniteDimensional ℝ (E α)]

/-- The cover condition of the zero-set atlas: at every zero of `s`, the derivative of `s` and the
maps `λ_α` of some finite set of data defined there together span `F`. -/
private abbrev CoverCondition (D : ThickeningData V F E) (U : Set V) (s : V → F) : Prop :=
  ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
    Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))

/-- The regular locus `X_I^reg` of the zero-set atlas, a subtype of the thickening `X_I`, is
homeomorphic to the same set of points of `V × E_I`. -/
private def regLocusHomeomorph (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : CoverCondition D U s) (I : Finset A) :
    (D.zeroSetAtlas hU hs hcover).regLocus I ≃ₜ D.RegLevel U s I where
  toFun x := ⟨x.val.val, x.val.property, mem_regLocus.1 (by simpa using x.property)⟩
  invFun p := ⟨⟨p.val, p.property.1⟩, by simpa using mem_regLocus.2 p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identification of `X_I^reg` with a subtype of `V × E_I` does not move points. -/
private theorem coe_regLocusHomeomorph_apply (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : CoverCondition D U s) (I : Finset A) (x : (D.zeroSetAtlas hU hs hcover).regLocus I) :
    (regLocusHomeomorph hU hs hcover I x : V × ((α : I) → E α)) = x.val.val :=
  (rfl)

/-- The regular-level atlas of `X_I^reg`, as a subtype of `V × E_I`, modelled on `ℝ^(N I)` written
as `Fin (N I) → ℝ`. -/
@[instance_reducible]
private noncomputable def regLevelChartedSpace (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (I : Finset A) :
    ChartedSpace (Fin (regLocusDim V F E I) → ℝ) (D.RegLevel U s I) :=
  regularLevelOnChartedSpace (U := ⟨D.regularDomain U s I, isOpen_regularDomain hU hs I⟩)
    (c := 0) (contMDiffAt_thickenedSection_of_regLevel hU hs D.contDiffOn_map I)
    (mem_regLevel_iff I) (isRegularPoint_thickenedSection I) rfl

/-- The model space `ℝ^n` written as `Fin n → ℝ` is diffeomorphic to the Euclidean model. -/
private noncomputable abbrev euclideanModelDiffeomorph (n : ℕ) :
    (Fin n → ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toDiffeomorph

/-- **The smooth structure of the regular locus** `X_I^reg` of the zero-set atlas: the
regular-level atlas of the zero set of the thickened section `s_I` in its domain of regularity
(`TauCeti.regularLevelOnChartedSpace`), read on `X_I^reg` and modelled on the Euclidean space
`ℝ^(N I)`, `N I = dim V + dim E_I - dim F`. -/
@[instance_reducible]
noncomputable def regLocusChartedSpace (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) (I : Finset A) :
    ChartedSpace (EuclideanSpace ℝ (Fin (regLocusDim V F E I)))
      ((D.zeroSetAtlas hU hs hcover).regLocus I) :=
  letI := regLevelChartedSpace (D := D) hU hs I
  letI := (regLocusHomeomorph hU hs hcover I).pullbackChartedSpace
    (H := Fin (regLocusDim V F E I) → ℝ)
  (euclideanModelDiffeomorph (regLocusDim V F E I)).toHomeomorph.chartedSpaceComp _

end Structure

/-! ### Smooth maps into and out of the regular loci -/

section Smooth

variable [DecidableEq A] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [∀ α, FiniteDimensional ℝ (E α)]
  (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (hmap : ∀ α, ContDiffOn ℝ ∞ (D.map α) (D.domain α))
  (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
    Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0)))

omit [DecidableEq A] in
include hmap in
/-- `X_I^reg`, as a subtype of `V × E_I`, is a smooth manifold for its regular-level atlas. -/
private theorem isManifold_regLevel (I : Finset A) :
    let := regLevelChartedSpace (D := D) hU (hs.of_le (by simp)) I
    IsManifold 𝓘(ℝ, Fin (regLocusDim V F E I) → ℝ) ∞ (D.RegLevel U s I) :=
  isManifold_regularLevelOn (U := ⟨_, isOpen_regularDomain hU (hs.of_le (by simp)) I⟩)
    (c := 0) (by exact_mod_cast le_top) (contMDiffAt_thickenedSection_of_regLevel hU hs hmap I)
    (mem_regLevel_iff I) (isRegularPoint_thickenedSection I) rfl

omit [DecidableEq A] in
include hmap in
/-- The inclusion of `X_I^reg`, as a subtype of `V × E_I`, is a smooth embedding. -/
private theorem isSmoothEmbedding_regLevel (I : Finset A) :
    let := regLevelChartedSpace (D := D) hU (hs.of_le (by simp)) I
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (regLocusDim V F E I) → ℝ) 𝓘(ℝ, V × ((α : I) → E α)) ∞
      (Subtype.val : D.RegLevel U s I → V × ((α : I) → E α)) :=
  isSmoothEmbedding_coe_regularLevelOn
    (U := ⟨_, isOpen_regularDomain hU (hs.of_le (by simp)) I⟩) (c := 0)
    (by exact_mod_cast le_top) (contMDiffAt_thickenedSection_of_regLevel hU hs hmap I)
    (mem_regLevel_iff I) (isRegularPoint_thickenedSection I) rfl

include hmap hcover in
/-- **The regular locus is a smooth manifold** of dimension `N I = dim V + dim E_I - dim F` for
`TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace`. -/
theorem isManifold_regLocus (I : Finset A) :
    let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    IsManifold (𝓡 (regLocusDim V F E I)) ∞
      ((D.zeroSetAtlas hU (hs.of_le (by simp)) hcover).regLocus I) := by
  let := regLevelChartedSpace (D := D) hU (hs.of_le (by simp)) I
  have := isManifold_regLevel hU hs hmap I
  let := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackChartedSpace
    (H := Fin (regLocusDim V F E I) → ℝ)
  have := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullback_isManifold
    𝓘(ℝ, Fin (regLocusDim V F E I) → ℝ) ∞
  exact (euclideanModelDiffeomorph _).isManifold_chartedSpaceComp _

include hmap hcover in
/-- **The inclusion of the regular locus is smooth**: the map `X_I^reg → V × E_I` forgetting that a
point is regular and lies in the thickening is smooth for
`TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace`. -/
theorem contMDiff_coe_regLocus (I : Finset A) :
    let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    ContMDiff (𝓡 (regLocusDim V F E I)) 𝓘(ℝ, V × ((α : I) → E α)) ∞
      (fun x : (D.zeroSetAtlas hU (hs.of_le (by simp)) hcover).regLocus I ↦
        (x.val.val : V × ((α : I) → E α))) := by
  let := regLevelChartedSpace (D := D) hU (hs.of_le (by simp)) I
  let := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackChartedSpace
    (H := Fin (regLocusDim V F E I) → ℝ)
  refine ((euclideanModelDiffeomorph _).contMDiff_chartedSpaceComp_left_iff).2 ?_
  simpa only [Function.comp_def, Homeomorph.coe_pullbackDiffeomorph,
    coe_regLocusHomeomorph_apply] using (isSmoothEmbedding_regLevel hU hs hmap I).contMDiff.comp
      ((regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackDiffeomorph _ ∞).contMDiff

include hmap hcover in
/-- **Smooth maps into the regular locus**: a map into `X_I^reg` is smooth at a point exactly when
its composite with the inclusion `X_I^reg → V × E_I` is. -/
theorem contMDiffAt_regLocus_iff {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] {I : Finset A}
    {g : M' → (D.zeroSetAtlas hU (hs.of_le (by simp)) hcover).regLocus I} {y : M'} :
    let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    ContMDiffAt I' (𝓡 (regLocusDim V F E I)) ∞ g y ↔
      ContMDiffAt I' 𝓘(ℝ, V × ((α : I) → E α)) ∞
        (fun z ↦ ((g z).val.val : V × ((α : I) → E α))) y := by
  let := regLevelChartedSpace (D := D) hU (hs.of_le (by simp)) I
  have := isManifold_regLevel hU hs hmap I
  let := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackChartedSpace
    (H := Fin (regLocusDim V F E I) → ℝ)
  have := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullback_isManifold
    𝓘(ℝ, Fin (regLocusDim V F E I) → ℝ) ∞
  refine ((euclideanModelDiffeomorph _).contMDiffAt_chartedSpaceComp_iff).trans ?_
  refine (((regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackDiffeomorph _
    ∞).contMDiffAt_diffeomorph_comp_iff le_rfl).symm.trans ?_
  simpa only [Function.comp_def, Homeomorph.coe_pullbackDiffeomorph,
    coe_regLocusHomeomorph_apply] using
    (isSmoothEmbedding_regLevel hU hs hmap I).contMDiffAt_iff_comp (I := I') (x := y)
      (f := (regLocusHomeomorph hU (hs.of_le (by simp)) hcover I).pullbackDiffeomorph
        𝓘(ℝ, Fin (regLocusDim V F E I) → ℝ) ∞ ∘ g)

end Smooth

/-! ### Coordinates on `V × E_J` -/

section Coordinates

variable [DecidableEq A] {I J : Finset A}

/-- Forgetting the coordinates `e_(J \ I)` of a point of `V × E_J`. -/
private noncomputable def forgetL (h : I ⊆ J) :
    (V × ((α : J) → E α)) →L[ℝ] V × ((α : I) → E α) :=
  (ContinuousLinearMap.id ℝ V).prodMap
    (Pi.compRightL ℝ (fun β : J ↦ E β) fun α : I ↦ ⟨α.val, h α.property⟩)

omit [DecidableEq A] in
private theorem forgetL_apply (h : I ⊆ J) (p : V × ((α : J) → E α)) :
    forgetL h p = (p.1, Finset.restrict₂ (π := E) h p.2) :=
  (rfl)

/-- Extending the obstruction coordinates of a point of `V × E_I` by zero. -/
private noncomputable def extendL (J : Finset A) :
    (V × ((α : I) → E α)) →L[ℝ] V × ((α : J) → E α) :=
  (ContinuousLinearMap.id ℝ V).prodMap (Finset.extendByZero₂L ℝ J)

/-- The extra obstruction `(b, e) ↦ e_(J \ I)` on `V × E_J`. -/
private noncomputable abbrev sdiffL (I J : Finset A) :
    (V × ((α : J) → E α)) →L[ℝ] (α : ↥(J \ I)) → E α :=
  (sdiffProj I J).comp (ContinuousLinearMap.snd ℝ V ((α : J) → E α))

private theorem sdiffL_eq_zero_iff {p : V × ((α : J) → E α)} :
    sdiffL I J p = 0 ↔ ∀ α : J, α.val ∉ I → p.2 α = 0 := by
  refine ⟨fun hp α hα ↦ ?_, fun hp ↦ funext fun α ↦ ?_⟩
  · simpa using congrFun hp ⟨α.val, Finset.mem_sdiff.2 ⟨α.property, hα⟩⟩
  · simpa using hp _ (Finset.mem_sdiff.1 α.property).2

private theorem extendL_apply (p : V × ((α : I) → E α)) :
    extendL J p = (p.1, Finset.extendByZero₂ J p.2) :=
  Prod.ext rfl (Finset.extendByZero₂L_apply ℝ J _)

private theorem extendL_forgetL (h : I ⊆ J) {w : V × ((α : J) → E α)} (hw : sdiffL I J w = 0) :
    extendL J (forgetL h w) = w :=
  Prod.ext rfl ((Finset.extendByZero₂L_apply ℝ J _).trans
    (Finset.extendByZero₂_restrict₂ h (sdiffL_eq_zero_iff.1 hw)))

private theorem forgetL_extendL (h : I ⊆ J) (p : V × ((α : I) → E α)) :
    forgetL h (extendL J p) = p :=
  Prod.ext rfl ((congrArg _ (Finset.extendByZero₂L_apply ℝ J _)).trans
    (Finset.restrict₂_extendByZero₂ h p.2))

private theorem sdiffL_extendL (p : V × ((α : I) → E α)) : sdiffL I J (extendL J p) = 0 :=
  sdiffL_eq_zero_iff.2 fun α hα ↦ (congrFun (Finset.extendByZero₂L_apply ℝ J p.2) α).trans
    (Finset.extendByZero₂_of_notMem _ α hα)

omit [DecidableEq A] in
private theorem mem_thickeningDomain_forgetL (h : I ⊆ J) {w : V × ((α : J) → E α)}
    (hw : w ∈ D.thickeningDomain U J) : forgetL h w ∈ D.thickeningDomain U I :=
  mem_thickeningDomain.2 ⟨(mem_thickeningDomain.1 hw).1,
    fun α ↦ (mem_thickeningDomain.1 hw).2 ⟨α.val, h α.property⟩⟩

end Coordinates

/-! ### The footprint maps in local normal form -/

section LocalNormalForm

variable [DecidableEq A] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [∀ α, FiniteDimensional ℝ (E α)] {I J : Finset A}

/-- **Straightening the thickening `X_J`.** Near a point `q₀` where `s_J` and `s_I ∘ forget` are
regular and `(ds_J, e_(J \ I))` is onto, the map `q ↦ ((s_J q, e_(J \ I)), π q)`, with `π` a
projection onto the kernel of that derivative, restricts to an open partial homeomorphism which is
smooth with smooth inverse, by the inverse function theorem. -/
private theorem exists_straightening (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hmap : ∀ α, ContDiffOn ℝ ∞ (D.map α) (D.domain α)) (h : I ⊆ J) {q₀ : V × ((α : J) → E α)}
    (hq₀ : q₀ ∈ D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I)
    (hsurj : Surjective ((fderiv ℝ (D.thickenedSection s J) q₀).prod (sdiffL (E := E) I J))) :
    ∃ (G : Submodule ℝ (V × ((α : J) → E α))) (π : (V × ((α : J) → E α)) →L[ℝ] G)
      (Θ : OpenPartialHomeomorph (V × ((α : J) → E α)) ((F × ((α : ↥(J \ I)) → E α)) × G)),
      (∀ q, Θ q = ((D.thickenedSection s J q, sdiffL I J q), π q)) ∧ q₀ ∈ Θ.source ∧
      Θ.source ⊆ D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I ∧
      ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  set G' := (fderiv ℝ (D.thickenedSection s J) q₀).prod (sdiffL (E := E) I J)
  obtain ⟨π, hπ⟩ := G'.ker_closedComplemented_of_finiteDimensional_range
  have hR : IsOpen (D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I) :=
    (isOpen_regularDomain hU (hs.of_le (by simp)) J).inter
      ((isOpen_regularDomain hU (hs.of_le (by simp)) I).preimage (forgetL h).continuous)
  have hd : ∀ q ∈ D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I,
      ContDiffAt ℝ ∞ (D.thickenedSection s J) q :=
    fun q hq ↦ contDiffAt_thickenedSection hU hs hmap hq.1.1
  have hg : ContDiffOn ℝ ∞ (fun q ↦ ((D.thickenedSection s J q, sdiffL I J q), π q))
      (D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I) := fun q hq ↦
    (((hd q hq).prodMk (sdiffL I J).contDiff.contDiffAt).prodMk
      π.contDiff.contDiffAt).contDiffWithinAt
  let e := ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl G' π (LinearMap.range_eq_top.2 hsurj)
    (LinearMap.range_eq_of_proj (f := (π : _ →ₗ[ℝ] G'.ker)) hπ)
    (LinearMap.isCompl_of_proj (f := (π : _ →ₗ[ℝ] G'.ker)) hπ)
  have he : (e : _ →L[ℝ] _) =
      fderiv ℝ (fun q ↦ ((D.thickenedSection s J q, sdiffL I J q), π q)) q₀ := by
    rw [((((hd q₀ hq₀).differentiableAt (by simp)).hasFDerivAt.prodMk
      (sdiffL I J).hasFDerivAt).prodMk π.hasFDerivAt).fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [e, G', ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl_apply, ContinuousLinearMap.prod_apply]
  obtain ⟨Θ, hΘ, hq, hsrc, hsymm⟩ :=
    ContDiffOn.exists_openPartialHomeomorph hg hR hq₀ (by simp) he
  exact ⟨G'.ker, π, Θ, fun q ↦ by rw [hΘ], hq, hsrc, hsymm⟩

section Straightened

/-- The zero-set atlas of a smooth map. -/
private noncomputable abbrev smoothAtlas (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hcover : CoverCondition D U s) :=
  D.zeroSetAtlas hU (hs.of_le (by simp)) hcover

variable (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
  (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
    Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) (h : I ⊆ J) {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {π : (V × ((α : J) → E α)) →L[ℝ] G}
  {Θ : OpenPartialHomeomorph (V × ((α : J) → E α)) ((F × ((α : ↥(J \ I)) → E α)) × G)}
  (hΘ : ∀ q, Θ q = ((D.thickenedSection s J q, sdiffProj I J q.2), π q))
  (hmap : ∀ α, ContDiffOn ℝ ∞ (D.map α) (D.domain α)) (hsymm : ContDiffOn ℝ ∞ Θ.symm Θ.target)
  (hsrc : Θ.source ⊆ {q | (q ∈ D.thickeningDomain U J ∧
      Surjective (fderiv ℝ (D.thickenedSection s J) q)) ∧
    ((q.1, Finset.restrict₂ (π := E) h q.2) ∈ D.thickeningDomain U I ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (q.1, Finset.restrict₂ (π := E) h q.2)))})

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)] in
include hΘ hsrc in
/-- A point of the target of the straightening with vanishing `F`-coordinate comes from a point
of `X_J^reg`. -/
private theorem symm_mem_thickening {t : (F × ((α : ↥(J \ I)) → E α)) × G} (ht : t ∈ Θ.target)
    (ht0 : t.1.1 = 0) :
    Θ.symm t ∈ D.thickening U s J ∧
      Surjective (fderiv ℝ (D.thickenedSection s J) (Θ.symm t)) := by
  have hw := hsrc (Θ.map_target ht)
  have hΘw := hΘ (Θ.symm t)
  rw [Θ.right_inv ht] at hΘw
  exact ⟨mem_thickening.2 ⟨hw.1.1, (congrArg (fun z ↦ z.1.1) hΘw).symm.trans ht0⟩, hw.1.2⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)] in
include hΘ hsrc in
/-- A point of the target of the straightening with vanishing `F × E_(J \ I)`-coordinate comes
from a point of `Z_IJ` whose footprint lies in `X_I^reg`. -/
private theorem forgetL_symm_mem_thickening {t : (F × ((α : ↥(J \ I)) → E α)) × G}
    (ht : t ∈ Θ.target) (ht0 : t.1 = 0) :
    forgetL h (Θ.symm t) ∈ D.thickening U s I ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (forgetL h (Θ.symm t))) := by
  have hw := hsrc (Θ.map_target ht)
  have hΘw := hΘ (Θ.symm t)
  rw [Θ.right_inv ht] at hΘw
  have h₁ : D.thickenedSection s J (Θ.symm t) = 0 :=
    (congrArg (fun z ↦ z.1.1) hΘw).symm.trans (by rw [ht0]; rfl)
  have h₂ : sdiffL I J (Θ.symm t) = 0 :=
    (congrArg (fun z ↦ z.1.2) hΘw).symm.trans (by rw [ht0]; rfl)
  refine ⟨mem_thickening.2 ⟨mem_thickeningDomain_forgetL h hw.1.1, ?_⟩, hw.2.2⟩
  rw [forgetL_apply, ← thickenedSection_extendByZero₂ D s h,
    Finset.extendByZero₂_restrict₂ h (sdiffL_eq_zero_iff.1 h₂)]
  exact h₁

open scoped Classical in
include hΘ hsrc in
/-- The map `τ : X_J^reg → X_I^reg` of the local normal form: a point `y` with straightened
coordinates `((0, e'), k)` goes to the footprint of the point of `Z_IJ` with coordinates
`((0, 0), k)`, and points off the straightened region go to `x₀`. -/
private noncomputable def straightTau
    (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    (y : (smoothAtlas hU hs hcover).regLocus J) :
    (smoothAtlas hU hs hcover).regLocus I :=
  if hy : ((0, 0), π y.val.val) ∈ Θ.target then
    ⟨⟨_, (forgetL_symm_mem_thickening h hΘ hsrc hy rfl).1⟩, by
      rw [regLocus_zeroSetAtlas]
      exact mem_regLocus.2 (forgetL_symm_mem_thickening h hΘ hsrc hy rfl).2⟩
  else x₀

open scoped Classical in
include hΘ hsrc in
/-- The inverse of the local normal form: `(z, e')` goes to the point of `X_J` with straightened
coordinates `((0, e'), k)`, where `k` is that of the extension of `z` by zero. -/
private noncomputable def straightInv
    (y₀ : (smoothAtlas hU hs hcover).regLocus J)
    (z : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)) :
    (smoothAtlas hU hs hcover).regLocus J :=
  if hz : ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target then
    ⟨⟨_, (symm_mem_thickening h hΘ hsrc hz rfl).1⟩, by
      rw [regLocus_zeroSetAtlas]
      exact mem_regLocus.2 (symm_mem_thickening h hΘ hsrc hz rfl).2⟩
  else y₀

include hΘ hsrc in
private theorem coe_straightTau {x₀ : (smoothAtlas hU hs hcover).regLocus I}
    {y : (smoothAtlas hU hs hcover).regLocus J}
    (hy : ((0, 0), π y.val.val) ∈ Θ.target) :
    (straightTau hU hs hcover h hΘ hsrc x₀ y).val.val =
      forgetL h (Θ.symm ((0, 0), π y.val.val)) := by
  simp only [straightTau, hy, ↓reduceDIte]

include hΘ hsrc in
private theorem coe_straightInv {y₀ : (smoothAtlas hU hs hcover).regLocus J}
    {z : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)}
    (hz : ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target) :
    (straightInv hU hs hcover h hΘ hsrc y₀ z).val.val =
      Θ.symm ((0, z.2), π (extendL J z.1.val.val)) := by
  simp only [straightInv, hz, ↓reduceDIte]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)] in
include hΘ in
/-- The straightened coordinates of a point of `X_J`. -/
private theorem straighten_of_mem_thickening {q : V × ((α : J) → E α)}
    (hq : q ∈ D.thickening U s J) :
    Θ q = ((0, sdiffProj I J q.2), π q) := by
  rw [hΘ, (mem_thickening.1 hq).2]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)] in
include hΘ in
/-- The straightened coordinates of the point `Θ⁻¹ t`. -/
private theorem straighten_symm {t : (F × ((α : ↥(J \ I)) → E α)) × G} (ht : t ∈ Θ.target) :
    (D.thickenedSection s J (Θ.symm t), sdiffProj I J (Θ.symm t).2) = t.1 ∧
      π (Θ.symm t) = t.2 := by
  have hΘt := hΘ (Θ.symm t)
  rw [Θ.right_inv ht] at hΘt
  exact ⟨(congrArg Prod.fst hΘt).symm, (congrArg Prod.snd hΘt).symm⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)] in
include h hΘ in
/-- The extension by zero of a point of `X_I` has straightened coordinates `((0, 0), k)`. -/
private theorem straighten_extendL (z : D.thickening U s I) :
    Θ (extendL J z.val) = ((0, 0), π (extendL J z.val)) := by
  have h₁ : D.thickenedSection s J (extendL J z.val) = 0 := by
    rw [extendL_apply, thickenedSection_extendByZero₂ D s h]
    exact (mem_thickening.1 z.property).2
  rw [hΘ, h₁, show sdiffProj I J (extendL J z.val).2 = 0 from sdiffL_extendL z.val]

/-- The extra obstruction of the zero-set atlas is the coordinate projection `e ↦ e_(J \ I)`. -/
private theorem kuranishiSdiff_zeroSetAtlas (y : D.thickening U s J) :
    kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y = sdiffProj I J y.val.2 := by
  funext α
  simp

include hmap hΘ hsrc hsymm in
private theorem contMDiffAt_straightTau (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    {y : (smoothAtlas hU hs hcover).regLocus J}
    (hy : ((0, 0), π y.val.val) ∈ Θ.target) :
    letI := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    letI := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
    ContMDiffAt (𝓡 (regLocusDim V F E J)) (𝓡 (regLocusDim V F E I)) ∞
      (straightTau hU hs hcover h hΘ hsrc x₀) y := by
  let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
  let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
  refine (contMDiffAt_regLocus_iff hU hs hmap hcover).2 ?_
  have hopen : IsOpen
      {z : (smoothAtlas hU hs hcover).regLocus J | ((0, 0), π z.val.val) ∈ Θ.target} :=
    Θ.open_target.preimage (by fun_prop)
  have h₁ : ContDiffAt ℝ ∞ (fun q ↦ (((0 : F), (0 : (α : ↥(J \ I)) → E α)), π q)) y.val.val :=
    (contDiff_const.prodMk π.contDiff).contDiffAt
  have hF : ContDiffAt ℝ ∞
      (forgetL h ∘ Θ.symm ∘ fun q ↦ (((0 : F), (0 : (α : ↥(J \ I)) → E α)), π q)) y.val.val :=
    (forgetL h).contDiff.contDiffAt.comp y.val.val
      ((hsymm.contDiffAt (Θ.open_target.mem_nhds hy)).comp y.val.val h₁)
  refine (hF.contMDiffAt.comp y
    (contMDiff_coe_regLocus hU hs hmap hcover J y)).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact coe_straightTau hU hs hcover h hΘ hsrc hz

include hmap in
private theorem contMDiff_kuranishiSdiff :
    letI := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
    ContMDiff (𝓡 (regLocusDim V F E J)) 𝓘(ℝ, (α : ↥(J \ I)) → E α) ∞
      (fun y : (smoothAtlas hU hs hcover).regLocus J ↦
        kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y) := by
  let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
  exact ((sdiffL I J).contDiff.contMDiff.comp (contMDiff_coe_regLocus hU hs hmap hcover J)).congr
    fun y ↦ kuranishiSdiff_zeroSetAtlas hU hs hcover y.val

include hmap hΘ hsrc hsymm in
private theorem contMDiffAt_straightInv (y₀ : (smoothAtlas hU hs hcover).regLocus J)
    {z : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)}
    (hz : ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target) :
    letI := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    letI := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
    ContMDiffAt ((𝓡 (regLocusDim V F E I)).prod 𝓘(ℝ, (α : ↥(J \ I)) → E α))
      (𝓡 (regLocusDim V F E J)) ∞ (straightInv hU hs hcover h hΘ hsrc y₀) z := by
  let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
  let := D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover J
  refine (contMDiffAt_regLocus_iff hU hs hmap hcover).2 ?_
  have hopen : IsOpen {z' : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α) |
      ((0, z'.2), π (extendL J z'.1.val.val)) ∈ Θ.target} :=
    Θ.open_target.preimage (by fun_prop)
  have hinner : ContMDiff ((𝓡 (regLocusDim V F E I)).prod 𝓘(ℝ, (α : ↥(J \ I)) → E α))
      𝓘(ℝ, (F × ((α : ↥(J \ I)) → E α)) × G) ∞
      (fun z' : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α) ↦
        (((0 : F), z'.2), π (extendL J z'.1.val.val))) :=
    (contMDiff_const.prodMk_space contMDiff_snd).prodMk_space
      ((π.comp (extendL J)).contDiff.contMDiff.comp
        ((contMDiff_coe_regLocus hU hs hmap hcover I).comp contMDiff_fst))
  refine ((hsymm.contDiffAt (Θ.open_target.mem_nhds hz)).contMDiffAt.comp z
    (hinner z)).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hz] with z' hz'
  exact coe_straightInv hU hs hcover h hΘ hsrc hz'

include hΘ hsrc in
/-- At a point `y` of the source of the local normal form, `τ y` extended by zero is the point
`Θ⁻¹((0, 0), k)` of `Z_IJ` with the kernel coordinate `k` of `y`. -/
private theorem extendL_straightTau (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    {y : (smoothAtlas hU hs hcover).regLocus J}
    (hy : ((0, 0), π y.val.val) ∈ Θ.target) :
    extendL J (straightTau hU hs hcover h hΘ hsrc x₀ y).val.val = Θ.symm ((0, 0), π y.val.val) ∧
      π (Θ.symm ((0, 0), π y.val.val)) = π y.val.val := by
  have hst := straighten_symm hΘ hy
  rw [coe_straightTau hU hs hcover h hΘ hsrc hy]
  exact ⟨extendL_forgetL h (congrArg Prod.snd hst.1), hst.2⟩

include hΘ in
/-- The straightened coordinates of a point `y` of `X_J^reg` are `((0, s_(J \ I) y), π y)`. -/
private theorem straighten_regLocus (y : (smoothAtlas hU hs hcover).regLocus J) :
    Θ y.val.val =
      ((0, kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y.val), π y.val.val) := by
  rw [kuranishiSdiff_zeroSetAtlas hU hs hcover]
  exact straighten_of_mem_thickening hΘ y.val.property

include hΘ hsrc in
/-- The local normal form maps its source into its target. -/
private theorem mem_target_straightTau (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    {y : (smoothAtlas hU hs hcover).regLocus J}
    (hy : y.val.val ∈ Θ.source ∧ ((0, 0), π y.val.val) ∈ Θ.target) :
    extendL J (straightTau hU hs hcover h hΘ hsrc x₀ y).val.val ∈ Θ.source ∧
      ((0, kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y.val),
        π (extendL J (straightTau hU hs hcover h hΘ hsrc x₀ y).val.val)) ∈ Θ.target := by
  obtain ⟨h₁, h₂⟩ := extendL_straightTau hU hs hcover h hΘ hsrc x₀ hy.2
  refine ⟨h₁ ▸ Θ.map_target hy.2, ?_⟩
  rw [h₁, h₂, ← straighten_regLocus hU hs hcover hΘ]
  exact Θ.map_source hy.1

include hΘ hsrc in
/-- The inverse of the local normal form maps its target into its source. -/
private theorem mem_source_straightInv (y₀ : (smoothAtlas hU hs hcover).regLocus J)
    {z : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)}
    (hz : extendL J z.1.val.val ∈ Θ.source ∧ ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target) :
    (straightInv hU hs hcover h hΘ hsrc y₀ z).val.val ∈ Θ.source ∧
      ((0, 0), π (straightInv hU hs hcover h hΘ hsrc y₀ z).val.val) ∈ Θ.target := by
  have hst := straighten_symm hΘ hz.2
  rw [coe_straightInv hU hs hcover h hΘ hsrc hz.2]
  refine ⟨Θ.map_target hz.2, ?_⟩
  rw [hst.2, ← straighten_extendL h hΘ z.1.val]
  exact Θ.map_source hz.1

include hΘ hsrc in
private theorem straightInv_straightTau (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    (y₀ : (smoothAtlas hU hs hcover).regLocus J) {y : (smoothAtlas hU hs hcover).regLocus J}
    (hy : y.val.val ∈ Θ.source ∧ ((0, 0), π y.val.val) ∈ Θ.target) :
    straightInv hU hs hcover h hΘ hsrc y₀
      (straightTau hU hs hcover h hΘ hsrc x₀ y,
        kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y.val) = y := by
  obtain ⟨h₁, h₂⟩ := extendL_straightTau hU hs hcover h hΘ hsrc x₀ hy.2
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_straightInv hU hs hcover h hΘ hsrc
      (mem_target_straightTau hU hs hcover h hΘ hsrc x₀ hy).2,
    h₁, h₂, ← straighten_regLocus hU hs hcover hΘ, Θ.left_inv hy.1]

include hΘ hsrc in
private theorem straightTau_straightInv (x₀ : (smoothAtlas hU hs hcover).regLocus I)
    (y₀ : (smoothAtlas hU hs hcover).regLocus J)
    {z : (smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)}
    (hz : extendL J z.1.val.val ∈ Θ.source ∧ ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target) :
    (straightTau hU hs hcover h hΘ hsrc x₀ (straightInv hU hs hcover h hΘ hsrc y₀ z),
      kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J
        (straightInv hU hs hcover h hΘ hsrc y₀ z).val) = z := by
  have hst := straighten_symm hΘ hz.2
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
  · rw [coe_straightTau hU hs hcover h hΘ hsrc
      (mem_source_straightInv hU hs hcover h hΘ hsrc y₀ hz).2,
      coe_straightInv hU hs hcover h hΘ hsrc hz.2, hst.2, ← straighten_extendL h hΘ z.1.val,
      Θ.left_inv hz.1, forgetL_extendL]
  · exact (kuranishiSdiff_zeroSetAtlas hU hs hcover _).trans
      ((congrArg (fun w ↦ sdiffProj I J w.2) (coe_straightInv hU hs hcover h hΘ hsrc hz.2)).trans
        (congrArg Prod.snd hst.1))

include hmap hΘ hsrc hsymm in
/-- **The local normal form of the footprint maps**, given a straightening `Θ` of `X_J` around
a point `x` of `Z_IJ` over `X_I^reg`. -/
private theorem exists_isLocalDiffeomorphAt_of_straightening
    (x : kuranishiZeroSet (smoothAtlas hU hs hcover).kuranishi I J)
    (hx : (smoothAtlas hU hs hcover).footprintMap h x ∈ (smoothAtlas hU hs hcover).regLocus I)
    (hq : x.val.val ∈ Θ.source) :
    letI : ∀ K, ChartedSpace (EuclideanSpace ℝ (Fin (regLocusDim V F E K)))
        ((smoothAtlas hU hs hcover).regLocus K) :=
      fun K ↦ D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover K
    ∃ τ : (smoothAtlas hU hs hcover).regLocus J → (smoothAtlas hU hs hcover).regLocus I,
      (∀ᶠ y in 𝓝 (⟨x.val, (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx⟩ :
          (smoothAtlas hU hs hcover).regLocus J),
        ∀ hy : y.val ∈ kuranishiZeroSet (smoothAtlas hU hs hcover).kuranishi I J,
          (τ y : D.thickening U s I) = (smoothAtlas hU hs hcover).footprintMap h ⟨y.val, hy⟩) ∧
      IsLocalDiffeomorphAt (𝓡 (regLocusDim V F E J))
        ((𝓡 (regLocusDim V F E I)).prod 𝓘(ℝ, ((α : ↥(J \ I)) → E α))) ∞
        (fun y ↦ (τ y, kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y))
        ⟨x.val, (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx⟩ := by
  let : ∀ K, ChartedSpace (EuclideanSpace ℝ (Fin (regLocusDim V F E K)))
      ((smoothAtlas hU hs hcover).regLocus K) :=
    fun K ↦ D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover K
  set τ := straightTau hU hs hcover h hΘ hsrc ⟨(smoothAtlas hU hs hcover).footprintMap h x, hx⟩
  set σ := straightInv hU hs hcover h hΘ hsrc
    ⟨x.val, (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx⟩
  -- The source `S` and target `T` of the local normal form.
  set S : Set ((smoothAtlas hU hs hcover).regLocus J) :=
    {y | y.val.val ∈ Θ.source ∧ ((0, 0), π y.val.val) ∈ Θ.target}
  set T : Set ((smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)) :=
    {z | extendL J z.1.val.val ∈ Θ.source ∧ ((0, z.2), π (extendL J z.1.val.val)) ∈ Θ.target}
  have hsm : ContMDiffOn (𝓡 (regLocusDim V F E J))
      ((𝓡 (regLocusDim V F E I)).prod 𝓘(ℝ, ((α : ↥(J \ I)) → E α))) ∞
      (fun y ↦ (τ y, kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y.val)) S := fun y hy ↦
    ((contMDiffAt_straightTau hU hs hcover h hΘ hmap hsymm hsrc _ hy.2).prodMk
      (contMDiff_kuranishiSdiff hU hs hcover hmap y)).contMDiffWithinAt
  have hsmi : ContMDiffOn ((𝓡 (regLocusDim V F E I)).prod 𝓘(ℝ, ((α : ↥(J \ I)) → E α)))
      (𝓡 (regLocusDim V F E J)) ∞ σ T := fun z hz ↦
    (contMDiffAt_straightInv hU hs hcover h hΘ hmap hsymm hsrc _ hz.2).contMDiffWithinAt
  let Ψ : OpenPartialHomeomorph ((smoothAtlas hU hs hcover).regLocus J)
      ((smoothAtlas hU hs hcover).regLocus I × ((α : ↥(J \ I)) → E α)) :=
    { toFun := fun y ↦ (τ y, kuranishiSdiff (smoothAtlas hU hs hcover).kuranishi I J y.val)
      invFun := σ
      source := S
      target := T
      map_source' := fun _ hy ↦ mem_target_straightTau hU hs hcover h hΘ hsrc _ hy
      map_target' := fun _ hz ↦ mem_source_straightInv hU hs hcover h hΘ hsrc _ hz
      left_inv' := fun _ hy ↦ straightInv_straightTau hU hs hcover h hΘ hsrc _ _ hy
      right_inv' := fun _ hz ↦ straightTau_straightInv hU hs hcover h hΘ hsrc _ _ hz
      open_source :=
        (Θ.open_source.preimage (by fun_prop)).inter (Θ.open_target.preimage (by fun_prop))
      open_target :=
        (Θ.open_source.preimage (by fun_prop)).inter (Θ.open_target.preimage (by fun_prop))
      continuousOn_toFun := hsm.continuousOn
      continuousOn_invFun := hsmi.continuousOn }
  have hxS : (⟨x.val, (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx⟩ :
      (smoothAtlas hU hs hcover).regLocus J) ∈ S := by
    refine ⟨hq, ?_⟩
    have := straighten_regLocus hU hs hcover hΘ
      ⟨x.val, (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx⟩
    rw [kuranishiSdiff_eq_zero_iff.2 x.property] at this
    exact this ▸ Θ.map_source hq
  refine ⟨τ, ?_, OpenPartialHomeomorph.isLocalDiffeomorphAt_of_contMDiffOn Ψ hsm hsmi hxS⟩
  filter_upwards [Ψ.open_source.mem_nhds hxS] with y hy hy0
  refine Subtype.ext ?_
  have := straighten_regLocus hU hs hcover hΘ y
  rw [kuranishiSdiff_eq_zero_iff.2 hy0] at this
  rw [coe_straightTau hU hs hcover h hΘ hsrc hy.2, coe_footprintMap_zeroSetAtlas, ← this,
    Θ.left_inv hy.1, forgetL_apply]

end Straightened

end LocalNormalForm

/-! ### The smooth enhancement -/

section Enhancement

variable [DecidableEq A] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
  [∀ α, FiniteDimensional ℝ (E α)]

/-- **The zero-set atlas of a smooth map is a smooth implicit atlas.** If `s` and the maps `λ_α`
of the thickening data are smooth, the structures
`TauCeti.ImplicitAtlas.ThickeningData.regLocusChartedSpace` on the regular loci `X_I^reg`, of
dimension `dim V + dim E_I - dim F`, form a smooth enhancement of the zero-set atlas (Pardon,
Definition 3.1.3). -/
theorem isSmoothEnhancement_zeroSetAtlas (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hmap : ∀ α, ContDiffOn ℝ ∞ (D.map α) (D.domain α))
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) :
    letI : ∀ I, ChartedSpace (EuclideanSpace ℝ (Fin (regLocusDim V F E I))) ((D.zeroSetAtlas hU
        (hs.of_le (by simp)) hcover).regLocus I) :=
      fun I ↦ D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
    (D.zeroSetAtlas hU (hs.of_le (by simp)) hcover).IsSmoothEnhancement (regLocusDim V F E) := by
  let : ∀ I, ChartedSpace (EuclideanSpace ℝ (Fin (regLocusDim V F E I)))
      ((smoothAtlas hU hs hcover).regLocus I) :=
    fun I ↦ D.regLocusChartedSpace hU (hs.of_le (by simp)) hcover I
  refine ⟨fun I ⟨y, hy⟩ ↦ ?_, fun I ↦ isManifold_regLocus hU hs hmap hcover I, fun I g ↦ ?_,
    fun I α ↦ ?_, fun I J h x hx ↦ ?_⟩
  · -- A regular point forces `dim F ≤ dim V + dim E_I`, so the dimension is exact.
    rw [regLocus_zeroSetAtlas] at hy
    have hle := LinearMap.finrank_range_le (fderiv ℝ (D.thickenedSection s I) y.val).toLinearMap
    rw [LinearMap.range_eq_top.2 (mem_regLocus.1 hy), finrank_top] at hle
    rw [regLocusDim, Nat.cast_sub hle]
    simp only [finrank_prod, finrank_pi_fintype, Nat.cast_add, Nat.cast_sum]
    rw [Finset.sum_coe_sort I (fun α ↦ (finrank ℝ (E α) : ℤ))]
    ring
  · -- The isotropy groups are trivial and act by the identity.
    exact contMDiff_id.congr fun x ↦ Subtype.ext (by simp [Homeomorph.one_apply])
  · -- The Kuranishi maps are coordinate projections.
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun β : I ↦ E β) α).comp
      (ContinuousLinearMap.snd ℝ V _)).contDiff.contMDiff.comp
        (contMDiff_coe_regLocus hU hs hmap hcover I)).congr
      fun x ↦ kuranishi_zeroSetAtlas hU (hs.of_le (by simp)) hcover I α x.val
  · -- The local normal form, from a straightening of `X_J` around `x`.
    have hreg := (smoothAtlas hU hs hcover).mem_regLocus_of_footprintMap_mem h x hx
    rw [regLocus_zeroSetAtlas] at hreg
    have hxI := hx
    rw [regLocus_zeroSetAtlas, mem_regLocus, coe_footprintMap_zeroSetAtlas] at hxI
    have hdom := (mem_thickening.1 x.val.property).1
    have hq₀ : x.val.val ∈ D.regularDomain U s J ∩ forgetL h ⁻¹' D.regularDomain U s I :=
      ⟨⟨hdom, mem_regLocus.1 hreg⟩, mem_thickeningDomain_forgetL h hdom, hxI⟩
    let xD : kuranishiZeroSet (D.kuranishi U s) I J :=
      ⟨x.val, mem_kuranishiZeroSet.2 fun α hα ↦ by
        simpa using mem_kuranishiZeroSet.1 x.property α hα⟩
    have hxD : D.footprintMap U s h xD ∈ D.regLocus U s I := by
      rw [mem_regLocus, coe_footprintMap]
      exact hxI
    obtain ⟨G, π, Θ, hΘ, hq, hsrc, hsymm⟩ := exists_straightening hU hs hmap h hq₀
      (surjective_fderiv_prod_sdiffProj hU (hs.of_le (by simp)) h xD hxD)
    exact exists_isLocalDiffeomorphAt_of_straightening hU hs hcover h hΘ hmap hsymm hsrc x hx hq

end Enhancement

end TauCeti.ImplicitAtlas.ThickeningData

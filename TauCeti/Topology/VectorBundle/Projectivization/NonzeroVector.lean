/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Tautological

/-!
# The point of a projectivization spanned by a nonzero vector

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with fibre inner products, and let
`P(E) = TauCeti.ProjectiveBundle 𝕜 F E V` be its projectivization. A nonzero vector `v` of `E` over
`b` spans a line of `E b`, a point `TauCeti.ProjectiveBundle.lineOf V v hv` of `P(E)` over `b` whose
tautological line is `𝕜 ∙ v` (`TauCeti.ProjectiveBundle.tautologicalLine_lineOf`). Every point of
`P(E)` is of this form, for any nonzero vector of its tautological line
(`TauCeti.ProjectiveBundle.lineOf_eq_of_mem_tautologicalLine`).

The map `v ↦ [v]` from the nonzero vectors of `E` to `P(E)` is continuous
(`TauCeti.ProjectiveBundle.continuous_lineOf`). In the chart of `P(E)` at `b` the point `[v]` reads
as the line of `V` spanned by the coordinates of `v` in the Gram–Schmidt frame of that chart, and
both the coordinates and the passage to their line are continuous. So a map into `P(E)` that is
given, on an open set, by the lines spanned by a continuous nowhere-vanishing family of vectors of
`E` is continuous there (`TauCeti.ProjectiveBundle.continuousOn_of_eq_lineOf`). Conversely, near
each point of `P(E)` the local frame of the tautological line spans the point
(`TauCeti.ProjectiveBundle.lineOf_tautologicalFrame`), a continuous local section of `v ↦ [v]`. So a
map out of `P(E)` is continuous as soon as `v ↦ g [v]` is
(`TauCeti.ProjectiveBundle.continuous_of_continuous_comp_lineOf`). This is how maps between
projectivizations that are not induced by bundle isomorphisms, such as the inclusion of the
projectivization of a summand of a direct sum, are shown to be continuous.

## Main definitions

* `TauCeti.ProjectiveBundle.lineOf V v hv`: the point of `P(E)` spanned by a nonzero vector `v`.

## Main results

* `TauCeti.ProjectiveBundle.tautologicalLine_lineOf`: its tautological line is `𝕜 ∙ v`.
* `TauCeti.ProjectiveBundle.lineOf_eq_of_mem_tautologicalLine`: a point of `P(E)` is spanned by
  every nonzero vector of its tautological line.
* `TauCeti.ProjectiveBundle.continuous_lineOf`: the map `v ↦ [v]` is continuous on the nonzero
  vectors of `E`.
* `TauCeti.ProjectiveBundle.continuousOn_of_eq_lineOf`: a map into `P(E)` given by the lines of a
  continuous nowhere-vanishing family of vectors is continuous.
* `TauCeti.ProjectiveBundle.continuous_of_continuous_comp_lineOf`: a map out of `P(E)` is
  continuous when its composite with `v ↦ [v]` is.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the projectivization of a vector bundle as the space of lines in its
  fibres).
-/

public section

noncomputable section

open Bundle Set Topology Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti.ProjectiveBundle

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [hV : Fact (finrank 𝕜 V = finrank 𝕜 F)]

variable (V) in
/-- The point `[v]` of the projectivization `P(E)` spanned by a nonzero vector `v` of `E`: the
point over the base point of `v` representing the line `𝕜 ∙ v`. Its body is exposed so that its
base point is definitionally that of `v`, which identifies the fibre of `E` over it with the fibre
containing `v`. -/
@[expose, reducible] def lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) :=
  ⟨v.proj, (fiberHomeomorph v.proj).symm (Projectivization.mk 𝕜 v.snd hv)⟩

@[simp]
theorem proj_lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    (lineOf (𝕜 := 𝕜) V v hv).proj = v.proj :=
  (rfl)

/-- Read in the fibre of `P(E)` over its base point, `[v]` is the line spanned by `v`. -/
theorem fiberHomeomorph_lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    fiberHomeomorph (lineOf (𝕜 := 𝕜) V v hv).proj (lineOf (𝕜 := 𝕜) V v hv).snd =
      Projectivization.mk 𝕜 v.snd hv :=
  Homeomorph.apply_symm_apply _ _

/-- The tautological line of `[v]` is the line `𝕜 ∙ v` spanned by `v`. -/
theorem tautologicalLine_lineOf (v : TotalSpace F E) (hv : v.snd ≠ 0) :
    tautologicalLine (lineOf (𝕜 := 𝕜) V v hv) = 𝕜 ∙ v.snd :=
  (tautologicalLine_def _).trans
    ((congrArg Projectivization.submodule (fiberHomeomorph_lineOf v hv)).trans
      (Projectivization.submodule_mk _ _))

/-- The tautological line of `y` is spanned by the chosen representative of the line `y`
represents. -/
theorem tautologicalLine_eq_span_rep (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    tautologicalLine y = 𝕜 ∙ (fiberHomeomorph y.proj y.snd).rep :=
  (tautologicalLine_def y).trans (Projectivization.submodule_eq _)

/-- `[v]` depends only on `v`, not on the proof that it is nonzero; the vector may be rewritten. -/
theorem lineOf_congr {v w : TotalSpace F E} (h : v = w) (hv : v.snd ≠ 0) :
    lineOf (𝕜 := 𝕜) V v hv = lineOf V w (h ▸ hv) := by
  subst h
  rfl

/-- **Every point of `P(E)` is spanned by a vector.** A nonzero vector `w` of the tautological line
of `y` spans `y`. -/
theorem lineOf_eq_of_mem_tautologicalLine {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    {w : E y.proj} (hw : w ∈ tautologicalLine y) (hw₀ : w ≠ 0) :
    lineOf V ⟨y.proj, w⟩ hw₀ = y := by
  obtain ⟨b, y⟩ := y
  refine TotalSpace.ext rfl (heq_of_eq ((fiberHomeomorph b).symm_apply_eq.2 ?_))
  -- Both are lines of `E b`, and the second contains the nonzero vector `w` spanning the first.
  refine Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq ?_ ?_)
  · rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    rw [tautologicalLine_def] at hw
    exact hw
  · rw [Projectivization.finrank_submodule, Projectivization.finrank_submodule]

/-- Two nonzero vectors over the same point span the same point of `P(E)` exactly when they span
the same line. -/
theorem lineOf_eq_lineOf_iff {b : B} {v w : E b} (hv : v ≠ 0) (hw : w ≠ 0) :
    lineOf (𝕜 := 𝕜) V (⟨b, v⟩ : TotalSpace F E) hv =
        lineOf (𝕜 := 𝕜) V (⟨b, w⟩ : TotalSpace F E) hw ↔ ∃ a : 𝕜, a • w = v := by
  rw [← Projectivization.mk_eq_mk_iff' 𝕜 v w hv hw, lineOf, lineOf, TotalSpace.mk_inj,
    (fiberHomeomorph b).symm.injective.eq_iff]

/-- A nonzero multiple of a vector spans the same point of `P(E)`. -/
@[simp]
theorem lineOf_smul {b : B} {v : E b} (hv : v ≠ 0) {c : 𝕜} (hc : c ≠ 0) :
    lineOf (𝕜 := 𝕜) V (⟨b, c • v⟩ : TotalSpace F E) (smul_ne_zero hc hv) =
      lineOf (𝕜 := 𝕜) V (⟨b, v⟩ : TotalSpace F E) hv :=
  (lineOf_eq_lineOf_iff _ _).2 ⟨c, rfl⟩

/-- A point of `P(E)` is spanned by the chosen representative of the line it represents. -/
@[simp]
theorem lineOf_rep (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    lineOf V ⟨y.proj, (fiberHomeomorph y.proj y.snd).rep⟩ (Projectivization.rep_ne_zero _) = y := by
  refine lineOf_eq_of_mem_tautologicalLine ?_ _
  rw [tautologicalLine_eq_span_rep]
  exact Submodule.mem_span_singleton_self _

/-- **Continuity of `v ↦ [v]`.** The point of `P(E)` spanned by a nonzero vector depends
continuously on the vector: in the chart of `P(E)` at `b` it is the line of `V` spanned by the
coordinates of the vector in the Gram–Schmidt frame of that chart. -/
theorem continuous_lineOf :
    Continuous fun v : {v : TotalSpace F E // v.snd ≠ 0} ↦ lineOf (𝕜 := 𝕜) V v.val v.property := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  set b := v₀.val.proj
  set e := trivializationAt F E b
  set eP := trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b
  set c := Module.finBasisOfFinrankEq 𝕜 F hV.out.symm
  set S : Set {v : TotalSpace F E // v.snd ≠ 0} := {v | v.val.proj ∈ e.baseSet}
  have hS : IsOpen S :=
    e.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal)
  have hv₀ : v₀ ∈ S := mem_baseSet_trivializationAt F E b
  refine (ContinuousOn.continuousAt ?_ (hS.mem_nhds hv₀))
  -- The coordinates of `v` in the chart frame at `b`, and the line they span in `V`.
  have hcoord : ContinuousOn (fun v : {v : TotalSpace F E // v.snd ≠ 0} ↦
      (OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b v.val.proj).symm
        v.val.snd) S :=
    (e.continuousOn_orthonormalFrameAt_symm c (stdOrthonormalBasis 𝕜 V)).comp
      continuous_subtypeVal.continuousOn fun _ hv ↦ hv
  have hne (v : {v : TotalSpace F E // v.snd ≠ 0}) :
      (OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b v.val.proj).symm
        v.val.snd ≠ 0 :=
    (map_ne_zero_iff _ (LinearIsometryEquiv.injective _)).2 v.property
  have hline : ContinuousOn (fun v : {v : TotalSpace F E // v.snd ≠ 0} ↦
      ((v.val.proj, Projectivization.mk 𝕜 _ (hne v)) : B × ℙ 𝕜 V)) S := by
    refine ((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).continuousOn.prodMk ?_
    rw [continuousOn_iff_continuous_domRestrict] at hcoord ⊢
    exact Projectivization.continuous_mk hcoord fun v ↦ hne v
  refine (eP.toOpenPartialHomeomorph.continuousOn_symm.comp hline fun v hv ↦ ?_).congr
    fun v hv ↦ ?_
  · rw [Trivialization.target_eq, baseSet_trivializationAt]
    exact ⟨hv, mem_univ _⟩
  -- The chart of `P(E)` at `b` reads `[v]` as the line of the coordinates of `v`.
  have hsrc : lineOf (𝕜 := 𝕜) V v.val v.property ∈ eP.source := by
    rw [eP.mem_source, baseSet_trivializationAt]
    exact hv
  have h := fiberHomeomorph_eq_mapProjectivization_trivializationAt_snd
    (lineOf (𝕜 := 𝕜) V v.val v.property) hv
  have h' := (Equiv.eq_symm_apply _).2 h.symm
  rw [LinearEquiv.mapProjectivization_symm] at h'
  refine (eP.toOpenPartialHomeomorph.left_inv hsrc).symm.trans (congrArg _ (Prod.ext ?_ ?_))
  · exact eP.coe_fst hsrc
  · exact h'.trans ((congrArg _ (fiberHomeomorph_lineOf v.val v.property)).trans
      (LinearEquiv.mapProjectivization_mk _ _ _))

/-- **The continuity criterion.** A map `g` into `P(E)` is continuous on a set `S` on which it is
given by the lines spanned by a family of nonzero vectors of `E` continuous on `S`. -/
theorem continuousOn_of_eq_lineOf {X : Type*} [TopologicalSpace X]
    {g : X → TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)} {s : X → TotalSpace F E} {S : Set X}
    (hs : ContinuousOn s S) (hs₀ : ∀ x ∈ S, (s x).snd ≠ 0)
    (hg : ∀ x (hx : x ∈ S), g x = lineOf V (s x) (hs₀ x hx)) : ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict] at hs ⊢
  exact (continuous_lineOf.comp (hs.subtype_mk fun x ↦ hs₀ x x.property)).congr
    fun x ↦ (hg x x.property).symm

/-- On its domain, the local frame of the tautological line at `b` spans the point of `P(E)`. -/
theorem lineOf_tautologicalFrame {b : B} {v₀ : V}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y ∈ tautologicalFrameDomain 𝕜 F E V b v₀) :
    lineOf V ⟨y.proj, tautologicalFrame F E b v₀ y⟩ (tautologicalFrame_ne_zero hy) = y :=
  lineOf_eq_of_mem_tautologicalLine
    (tautologicalFrame_mem_tautologicalLine (mem_tautologicalFrameDomain_iff.1 hy).1) _

/-- **Continuity of maps out of `P(E)`.** A map `g` out of `P(E)` is continuous when `v ↦ g [v]` is
continuous on the nonzero vectors of `E`: near each point, the local frame of the tautological line
is a continuous section of `v ↦ [v]`. -/
theorem continuous_of_continuous_comp_lineOf {X : Type*} [TopologicalSpace X]
    {g : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) → X}
    (hg : Continuous fun v : {v : TotalSpace F E // v.snd ≠ 0} ↦ g (lineOf V v.val v.property)) :
    Continuous g := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) y₀.proj y₀).2.rep
  set D := tautologicalFrameDomain 𝕜 F E V y₀.proj v₀
  refine ContinuousOn.continuousAt ?_
    ((isOpen_tautologicalFrameDomain y₀.proj v₀).mem_nhds (mem_tautologicalFrameDomain_self y₀))
  have hs := continuousOn_tautologicalFrame (𝕜 := 𝕜) (F := F) (E := E) (V := V) y₀.proj v₀
  rw [continuousOn_iff_continuous_domRestrict] at hs ⊢
  exact (hg.comp (hs.subtype_mk fun y ↦ tautologicalFrame_ne_zero y.property)).congr
    fun y ↦ congrArg g (lineOf_tautologicalFrame y.property)

end TauCeti.ProjectiveBundle

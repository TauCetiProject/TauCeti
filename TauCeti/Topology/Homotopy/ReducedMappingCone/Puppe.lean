/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.ReducedMappingCone.Extension

/-!
# The cofiber of the target inclusion is the suspension

For a based map `f : X → Y` with reduced mapping cone `C_f` and target inclusion `i : Y → C_f`,
the reduced mapping cone `C_i` is `C_f` with a second cone attached along `Y`. Collapsing that
second cone gives the based map `C_i → ΣX` extending the collapse `C_f → ΣX`; it is a pointed
homotopy equivalence. A homotopy inverse `ΣX → C_i` runs the meridian through `x` down the cone
line of `Y` through `f x` and then up the cone line of `X` through `x`.

Under this equivalence the collapse `C_i → ΣY` becomes `Σf` precomposed with the reversal of the
suspension coordinate. This is the step that continues the sequence `X → Y → C_f` to the Puppe
sequence `X → Y → C_f → ΣX → ΣY → ⋯`, with the sign carried by the reversal.

## Main declarations

* `TauCeti.BasedTopologicalSpace.reducedMappingCone.inclConeCollapse`: the map `C_i → ΣX`
  collapsing the cone on `Y`; it restricts to the collapse of `C_f` along `i`
  (`inclConeCollapse_comp_incl`).
* `TauCeti.BasedTopologicalSpace.reducedMappingCone.suspensionToInclCone`: its homotopy inverse.
* `homotopicRel_inclConeCollapse_comp_suspensionToInclCone` and
  `homotopicRel_suspensionToInclCone_comp_inclConeCollapse`: the two composites are pointed
  homotopic to the identities.
* `homotopicRel_collapse_comp_suspensionToInclCone`: the collapse `C_i → ΣY` precomposed with
  the inverse is pointed homotopic to `Σf` after reversal.

## References

* A. Hatcher, *Algebraic Topology*, §4.3, the cofiber sequence `X → Y → C_f → ΣX → ΣY` and the
  reversal of the suspension coordinate in it.
-/

public section

noncomputable section

universe u

open Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}} (f : Hom X Y)

/-! ### The collapse of the cone on the target -/

/-- The map `C_i → ΣX`, for the target inclusion `i : Y → C_f`, that collapses the cone on `Y`
and is the collapse `C_f → ΣX` on `C_f`. -/
def inclConeCollapse : Hom (reducedMappingCone (incl f)) (reducedSuspension.obj X) :=
  desc (incl f) (collapse f)
    ((ContinuousMap.HomotopyRel.refl _ _).cast rfl
      (ContinuousMap.ext fun y ↦ by simp))

@[simp]
theorem inclConeCollapse_incl (z : (reducedMappingCone f).carrier) :
    inclConeCollapse f (incl (incl f) z) = collapse f z :=
  desc_incl _ _ _ z

@[simp]
theorem inclConeCollapse_line (p : I × Y.carrier) :
    inclConeCollapse f (line (incl f) p) = (reducedSuspension.obj X).basepoint := by
  rw [inclConeCollapse, desc_line]
  simp

/-- On `C_f`, collapsing the cone on `Y` is the collapse `C_f → ΣX`. -/
@[simp]
theorem inclConeCollapse_comp_incl : (inclConeCollapse f).comp (incl (incl f)) = collapse f :=
  DFunLike.ext _ _ fun z ↦ (Hom.comp_apply _ _ z).trans (inclConeCollapse_incl f z)

/-! ### The homotopy inverse -/

/- The cone lines of `Y` in `C_i` contract `Y → C_f → C_i` to the basepoint. -/
private def coneLineHomotopy :
    ((incl (incl f)).comp (incl f)).toContinuousMap.HomotopyRel
      (⟨.const _ (reducedMappingCone (incl f)).basepoint, rfl⟩ : Hom Y _).toContinuousMap
      {Y.basepoint} where
  toContinuousMap := line (incl f)
  map_zero_left y := by simp [line_zero]
  map_one_left y := by simp
  prop' t y hy := by
    obtain rfl := mem_singleton_iff.1 hy
    simp

@[simp]
private lemma coneLineHomotopy_apply (p : I × Y.carrier) :
    coneLineHomotopy f p = line (incl f) p := (rfl)

/- The path through `f x`: for `r ∈ [-1, 0]` it is the cone line of `Y` through `f x`, from the
apex at `-1` down to `f x` at `0`; for `r ∈ [0, 1]` it is the cone line of `X` through `x`, from
`f x` up to the apex. -/
private abbrev meridianLine : C(ℝ × X.carrier, (reducedMappingCone (incl f)).carrier) :=
  joinedLine f (incl (incl f)) (coneLineHomotopy f)

private lemma inclConeCollapse_meridianLine (r : ℝ) (x : X.carrier) :
    inclConeCollapse f (meridianLine f (r, x)) =
      ReducedSuspension.mk (x, projIcc 0 1 zero_le_one r) := by
  rcases le_total r 0 with hr | hr
  · rw [joinedLine_of_nonpos _ _ _ hr, coneLineHomotopy_apply, inclConeCollapse_line,
      projIcc_of_le_left _ hr]
    exact (ReducedSuspension.mk_zero x).symm
  · rw [joinedLine_of_nonneg _ _ _ hr, inclConeCollapse_incl, collapse_line]

private lemma collapse_meridianLine (r : ℝ) (x : X.carrier) :
    collapse (incl f) (meridianLine f (r, x)) =
      ReducedSuspension.mk (f x, projIcc 0 1 zero_le_one (-r)) := by
  rcases le_total r 0 with hr | hr
  · rw [joinedLine_of_nonpos _ _ _ hr, coneLineHomotopy_apply, collapse_line]
  · rw [joinedLine_of_nonneg _ _ _ hr, collapse_incl, projIcc_of_le_left _ (neg_nonpos.2 hr)]
    exact (ReducedSuspension.mk_zero _).symm

/-- The homotopy inverse `ΣX → C_i` of `inclConeCollapse`: the meridian through `x` runs down the
cone line of `Y` through `f x` during the first half and up the cone line of `X` through `x` during
the second half. -/
def suspensionToInclCone : Hom (reducedSuspension.obj X) (reducedMappingCone (incl f)) where
  toContinuousMap := ReducedSuspension.lift
    ((meridianLine f).comp ⟨fun p ↦ (2 * (p.2 : ℝ) - 1, p.1), by fun_prop⟩)
    (reducedMappingCone (incl f)).basepoint fun p hp ↦ by
      obtain h | h | h := mem_reducedSuspensionLocus.1 hp
      · obtain ⟨x, s⟩ := p
        obtain rfl : x = X.basepoint := h
        exact joinedLine_basepoint _ _ _ _
      · obtain ⟨x, s⟩ := p
        obtain rfl : s = 0 := h
        -- Unfold the composite with the reparametrization at the point `(x, 0)`.
        change meridianLine f (2 * ((0 : I) : ℝ) - 1, x) = _
        rw [Icc.coe_zero, mul_zero, zero_sub, ← Icc.coe_one, joinedLine_neg,
          coneLineHomotopy_apply, line_one]
      · obtain ⟨x, s⟩ := p
        obtain rfl : s = 1 := h
        -- Unfold the composite with the reparametrization at the point `(x, 1)`.
        change meridianLine f (2 * ((1 : I) : ℝ) - 1, x) = _
        rw [show 2 * ((1 : I) : ℝ) - 1 = ((1 : I) : ℝ) by norm_num, joinedLine_pos, line_one,
          Hom.map_basepoint_apply]
  map_basepoint := ReducedSuspension.lift_basepoint _ _ _

private lemma suspensionToInclCone_mk (p : X.carrier × I) :
    suspensionToInclCone f (ReducedSuspension.mk p) = meridianLine f (2 * (p.2 : ℝ) - 1, p.1) :=
  ReducedSuspension.lift_mk _ _ _ p

/-- During the first half, the meridian through `x` runs down the cone line of `Y` through `f x`. -/
theorem suspensionToInclCone_mk_of_le {s : I} (hs : (s : ℝ) ≤ 1 / 2) (x : X.carrier) :
    suspensionToInclCone f (ReducedSuspension.mk (x, s)) =
      line (incl f) (projIcc 0 1 zero_le_one (1 - 2 * s), f x) := by
  rw [suspensionToInclCone_mk, joinedLine_of_nonpos _ _ _ (by linarith), coneLineHomotopy_apply,
    neg_sub]

/-- During the second half, the meridian through `x` runs up the cone line of `X` through `x`. -/
theorem suspensionToInclCone_mk_of_ge {s : I} (hs : 1 / 2 ≤ (s : ℝ)) (x : X.carrier) :
    suspensionToInclCone f (ReducedSuspension.mk (x, s)) =
      incl (incl f) (line f (projIcc 0 1 zero_le_one (2 * s - 1), x)) := by
  rw [suspensionToInclCone_mk, joinedLine_of_nonneg _ _ _ (by linarith)]

/-! ### Reparametrizing meridians -/

/-- **The suspension is a homotopy retract of `C_i`.** Collapsing the cone on `Y` after the
inverse `ΣX → C_i` is pointed homotopic to the identity of `ΣX`. -/
theorem homotopicRel_inclConeCollapse_comp_suspensionToInclCone :
    ((inclConeCollapse f).comp (suspensionToInclCone f)).toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {(reducedSuspension.obj X).basepoint} := by
  refine ReducedSuspension.homotopicRel_of_reparam (ContinuousMap.id _) (ContinuousMap.id_apply _)
    ⟨fun q ↦ projIcc 0 1 zero_le_one (2 * q.2 - 1 + q.1 * (1 - q.2)), by fun_prop⟩
    (fun t ↦ Or.inl ?_) (fun t ↦ Or.inr ?_) (fun p ↦ ?_) (fun ⟨x, s⟩ ↦ ?_)
  · exact projIcc_of_le_left zero_le_one
      (by dsimp only; simp only [Icc.coe_zero]; linarith [unitInterval.le_one t])
  · exact projIcc_of_right_le zero_le_one (by dsimp only; simp only [Icc.coe_one]; linarith)
  · rw [Hom.coe_toContinuousMap, Hom.comp_apply, suspensionToInclCone_mk,
      inclConeCollapse_meridianLine]
    simp
  · simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul, ContinuousMap.id_apply]
    rw [show 2 * (s : ℝ) - 1 + (1 - s) = s by ring, projIcc_val]
    exact ContinuousMap.id_apply _

/-- **The sign of the Puppe sequence.** The collapse `C_i → ΣY` after the inverse `ΣX → C_i` is
pointed homotopic to the suspension `Σf` after the reversal of `ΣX`. -/
theorem homotopicRel_collapse_comp_suspensionToInclCone :
    ((collapse (incl f)).comp (suspensionToInclCone f)).toContinuousMap.HomotopicRel
      ((ReducedSuspension.map f.toContinuousMap f.map_basepoint).comp ReducedSuspension.reverse)
      {(reducedSuspension.obj X).basepoint} := by
  refine ReducedSuspension.homotopicRel_of_reparam f.toContinuousMap f.map_basepoint
    ⟨fun q ↦ projIcc 0 1 zero_le_one (1 - 2 * q.2 + q.1 * q.2), by fun_prop⟩
    (fun t ↦ Or.inr ?_) (fun t ↦ Or.inl ?_) (fun p ↦ ?_) (fun ⟨x, s⟩ ↦ ?_)
  · exact projIcc_of_right_le zero_le_one (by dsimp only; simp only [Icc.coe_zero]; linarith)
  · exact projIcc_of_le_left zero_le_one
      (by dsimp only; simp only [Icc.coe_one]; linarith [unitInterval.le_one t])
  · rw [Hom.coe_toContinuousMap, Hom.comp_apply, suspensionToInclCone_mk, collapse_meridianLine]
    simp
  · -- The second end map is `Σf` after the reversal, by definition.
    have h : 1 - 2 * (s : ℝ) + ((1 : I) : ℝ) * s = σ s := by
      rw [Icc.coe_one, one_mul, unitInterval.coe_symm_eq]
      ring
    simp only [ContinuousMap.comp_apply, ReducedSuspension.reverse_mk, ReducedSuspension.map_mk,
      Hom.coe_toContinuousMap, ContinuousMap.coe_mk]
    rw [h, projIcc_val]

/-! ### Contracting the cone on the target -/

/- Each point of `C_f` follows its extension track along the cone lines of `Y` in `C_i`: a point
of `Y` moves up its cone line, and at time `t` the cone line of `X` through `x` starts at height
`t` on the cone line of `Y` through `f x`. -/
private abbrev mappingConeTrack :
    Hom (reducedMappingCone f) (trackSpace (reducedMappingCone (incl f))) :=
  extensionTrack f (incl (incl f)) (coneLineHomotopy f)

private lemma mappingConeTrack_incl (y : Y.carrier) (t : I) :
    mappingConeTrack f (incl f y) t = line (incl f) (t, y) := by
  rw [extensionTrack_incl, coneLineHomotopy_apply]

/- The cone line of `Y` through `y` is pushed up towards its apex. -/
private def inclConeTrackLine :
    ((mappingConeTrack f).toContinuousMap.comp (incl f).toContinuousMap).HomotopyRel
      (.const _ (trackSpace (reducedMappingCone (incl f))).basepoint) {Y.basepoint} where
  toContinuousMap := ((line (incl f)).comp
    ⟨fun q : (I × Y.carrier) × I ↦
      (projIcc 0 1 zero_le_one (q.1.1 + q.2 * (1 - q.1.1)), q.1.2), by fun_prop⟩).curry
  map_zero_left y := ContinuousMap.ext fun t ↦ by
    rw [ContinuousMap.comp_apply, Hom.coe_toContinuousMap, Hom.coe_toContinuousMap,
      mappingConeTrack_incl]
    simp
  map_one_left y := ContinuousMap.ext fun t ↦ by simp
  prop' s y hy := ContinuousMap.ext fun t ↦ by
    obtain rfl := mem_singleton_iff.1 hy
    rw [ContinuousMap.comp_apply, Hom.coe_toContinuousMap, Hom.coe_toContinuousMap,
      mappingConeTrack_incl]
    simp

private lemma inclConeTrackLine_apply (p : I × Y.carrier) (t : I) :
    inclConeTrackLine f p t =
      line (incl f) (projIcc 0 1 zero_le_one (p.1 + t * (1 - p.1)), p.2) :=
  -- By definition: the homotopy is the curried cone line of `Y` after the reparametrization.
  (rfl)

private def inclConeTrack :
    Hom (reducedMappingCone (incl f)) (trackSpace (reducedMappingCone (incl f))) :=
  desc (incl f) (mappingConeTrack f) (inclConeTrackLine f)

private lemma inclConeTrack_incl (z : (reducedMappingCone f).carrier) (t : I) :
    inclConeTrack f (incl (incl f) z) t = mappingConeTrack f z t := by
  rw [inclConeTrack, desc_incl]

private lemma inclConeTrack_line (p : I × Y.carrier) (t : I) :
    inclConeTrack f (line (incl f) p) t =
      line (incl f) (projIcc 0 1 zero_le_one (p.1 + t * (1 - p.1)), p.2) := by
  rw [inclConeTrack, desc_line, inclConeTrackLine_apply]

/-- **The other composite is homotopic to the identity of `C_i`.** The inverse `ΣX → C_i` after
collapsing the cone on `Y` is pointed homotopic to the identity of `C_i`. -/
theorem homotopicRel_suspensionToInclCone_comp_inclConeCollapse :
    ((suspensionToInclCone f).comp (inclConeCollapse f)).toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {(reducedMappingCone (incl f)).basepoint} := by
  rw [← Hom.toContinuousMap_id]
  refine .symm ⟨trackSpace.homotopyRel (inclConeTrack f) (fun z ↦ ?_) (fun z ↦ ?_)⟩
  · -- At time zero every track starts at its point.
    induction z using ind (incl f) with
    | target w => rw [inclConeTrack_incl, extensionTrack_zero, Hom.id_apply]
    | cone p =>
      rw [inclConeTrack_line]
      simp
  · -- At time one the cone on `Y` is collapsed and the cone lines of `X` are meridians.
    rw [Hom.comp_apply]
    induction z using ind (incl f) with
    | target w =>
      rw [inclConeTrack_incl, inclConeCollapse_incl]
      induction w using ind f with
      | target y =>
        rw [extensionTrack_incl, coneLineHomotopy_apply, line_one, collapse_incl,
          Hom.map_basepoint_apply]
      | cone p =>
        rw [extensionTrack_line, collapse_line, suspensionToInclCone_mk, Icc.coe_one, one_mul]
        congr 2
        ring
    | cone p =>
      rw [inclConeTrack_line, inclConeCollapse_line, Hom.map_basepoint_apply]
      simp

end TauCeti.BasedTopologicalSpace.reducedMappingCone

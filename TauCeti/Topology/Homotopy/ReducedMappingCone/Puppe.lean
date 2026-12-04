/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic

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
theorem inclConeCollapse_comp_incl : (inclConeCollapse f).comp (incl (incl f)) = collapse f :=
  DFunLike.ext _ _ fun z ↦ (Hom.comp_apply _ _ z).trans (inclConeCollapse_incl f z)

/-! ### The homotopy inverse -/

/- The path through `f x`: for `r ∈ [-1, 0]` it is the cone line of `Y` through `f x`, from the
apex at `-1` down to `f x` at `0`; for `r ∈ [0, 1]` it is the cone line of `X` through `x`, from
`f x` up to the apex. -/
private def joinedLine : C(ℝ × X.carrier, (reducedMappingCone (incl f)).carrier) where
  toFun p := if p.1 ≤ 0 then line (incl f) (projIcc 0 1 zero_le_one (-p.1), f p.2)
    else incl (incl f) (line f (projIcc 0 1 zero_le_one p.1, p.2))
  continuous_toFun := Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
    fun p hp ↦ by simp [hp]

private lemma joinedLine_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : X.carrier) :
    joinedLine f (r, x) = line (incl f) (projIcc 0 1 zero_le_one (-r), f x) := by
  simp [joinedLine, hr]

private lemma joinedLine_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : X.carrier) :
    joinedLine f (r, x) = incl (incl f) (line f (projIcc 0 1 zero_le_one r, x)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [joinedLine]
  · simp [joinedLine, hr.not_ge]

private lemma joinedLine_neg (t : I) (x : X.carrier) :
    joinedLine f (-t, x) = line (incl f) (t, f x) := by
  rw [joinedLine_of_nonpos f (neg_nonpos.2 (unitInterval.nonneg t)), neg_neg, projIcc_val]

private lemma joinedLine_coe (s : I) (x : X.carrier) :
    joinedLine f (s, x) = incl (incl f) (line f (s, x)) := by
  rw [joinedLine_of_nonneg f (unitInterval.nonneg s), projIcc_val]

private lemma joinedLine_basepoint (r : ℝ) :
    joinedLine f (r, X.basepoint) = (reducedMappingCone (incl f)).basepoint := by
  rcases le_total r 0 with hr | hr
  · rw [joinedLine_of_nonpos f hr, Hom.map_basepoint_apply, line_basepoint]
  · rw [joinedLine_of_nonneg f hr, line_basepoint, Hom.map_basepoint_apply]

private lemma joinedLine_neg_one (x : X.carrier) :
    joinedLine f (-1, x) = (reducedMappingCone (incl f)).basepoint := by
  simpa using joinedLine_neg f 1 x

private lemma joinedLine_one (x : X.carrier) :
    joinedLine f (1, x) = (reducedMappingCone (incl f)).basepoint := by
  simpa using joinedLine_coe f 1 x

private lemma inclConeCollapse_joinedLine (r : ℝ) (x : X.carrier) :
    inclConeCollapse f (joinedLine f (r, x)) =
      ReducedSuspension.mk (x, projIcc 0 1 zero_le_one r) := by
  rcases le_total r 0 with hr | hr
  · rw [joinedLine_of_nonpos f hr, inclConeCollapse_line, projIcc_of_le_left _ hr]
    exact (ReducedSuspension.mk_zero x).symm
  · rw [joinedLine_of_nonneg f hr, inclConeCollapse_incl, collapse_line]

private lemma collapse_joinedLine (r : ℝ) (x : X.carrier) :
    collapse (incl f) (joinedLine f (r, x)) =
      ReducedSuspension.mk (f x, projIcc 0 1 zero_le_one (-r)) := by
  rcases le_total r 0 with hr | hr
  · rw [joinedLine_of_nonpos f hr, collapse_line]
  · rw [joinedLine_of_nonneg f hr, collapse_incl, projIcc_of_le_left _ (neg_nonpos.2 hr)]
    exact (ReducedSuspension.mk_zero _).symm

/-- The homotopy inverse `ΣX → C_i` of `inclConeCollapse`: the meridian through `x` runs down the
cone line of `Y` through `f x` during the first half and up the cone line of `X` through `x` during
the second half. -/
def suspensionToInclCone : Hom (reducedSuspension.obj X) (reducedMappingCone (incl f)) where
  toContinuousMap := ReducedSuspension.lift
    ((joinedLine f).comp ⟨fun p ↦ (2 * (p.2 : ℝ) - 1, p.1), by fun_prop⟩)
    (reducedMappingCone (incl f)).basepoint fun p hp ↦ by
      obtain h | h | h := mem_reducedSuspensionLocus.1 hp
      · obtain ⟨x, s⟩ := p
        obtain rfl : x = X.basepoint := h
        exact joinedLine_basepoint f _
      · simpa [h] using joinedLine_neg_one f p.1
      · simpa [h, one_add_one_eq_two.symm] using joinedLine_one f p.1
  map_basepoint := ReducedSuspension.lift_basepoint _ _ _

private lemma suspensionToInclCone_mk (p : X.carrier × I) :
    suspensionToInclCone f (ReducedSuspension.mk p) = joinedLine f (2 * (p.2 : ℝ) - 1, p.1) :=
  ReducedSuspension.lift_mk _ _ _ p

/-- During the first half, the meridian through `x` runs down the cone line of `Y` through `f x`. -/
theorem suspensionToInclCone_mk_of_le {s : I} (hs : (s : ℝ) ≤ 1 / 2) (x : X.carrier) :
    suspensionToInclCone f (ReducedSuspension.mk (x, s)) =
      line (incl f) (projIcc 0 1 zero_le_one (1 - 2 * s), f x) := by
  rw [suspensionToInclCone_mk, joinedLine_of_nonpos f (by linarith), neg_sub]

/-- During the second half, the meridian through `x` runs up the cone line of `X` through `x`. -/
theorem suspensionToInclCone_mk_of_ge {s : I} (hs : 1 / 2 ≤ (s : ℝ)) (x : X.carrier) :
    suspensionToInclCone f (ReducedSuspension.mk (x, s)) =
      incl (incl f) (line f (projIcc 0 1 zero_le_one (2 * s - 1), x)) := by
  rw [suspensionToInclCone_mk, joinedLine_of_nonneg f (by linarith)]

/-! ### Reparametrizing meridians -/

/- For a based map `g` and a family `r` of self-maps of the interval sending both ends into
`{0, 1}`, the maps `[x, s] ↦ [g x, r t s]` form a homotopy relative to the basepoint. -/
private lemma homotopicRel_of_reparam {Z : BasedTopologicalSpace.{u}} (g : Hom X Z)
    (r : C(I × I, I)) (h0 : ∀ t, r (t, 0) = 0 ∨ r (t, 0) = 1)
    (h1 : ∀ t, r (t, 1) = 0 ∨ r (t, 1) = 1)
    (k₀ k₁ : Hom (reducedSuspension.obj X) (reducedSuspension.obj Z))
    (hk₀ : ∀ p, k₀ (ReducedSuspension.mk p) = ReducedSuspension.mk (g p.1, r (0, p.2)))
    (hk₁ : ∀ p, k₁ (ReducedSuspension.mk p) = ReducedSuspension.mk (g p.1, r (1, p.2))) :
    k₀.toContinuousMap.HomotopicRel k₁.toContinuousMap {(reducedSuspension.obj X).basepoint} := by
  have hlocus (t : I) (p : X.carrier × I) (hp : p ∈ reducedSuspensionLocus X.carrier X.basepoint) :
      (g p.1, r (t, p.2)) ∈ reducedSuspensionLocus Z.carrier Z.basepoint := by
    obtain h | h | h := mem_reducedSuspensionLocus.1 hp
    · exact mem_reducedSuspensionLocus.2 (Or.inl (by rw [h, Hom.map_basepoint_apply]))
    · exact mem_reducedSuspensionLocus.2 (Or.inr (by rw [h]; exact h0 t))
    · exact mem_reducedSuspensionLocus.2 (Or.inr (by rw [h]; exact h1 t))
  let F : (k₀.toContinuousMap.comp ReducedSuspension.mk).Homotopy
      (k₁.toContinuousMap.comp ReducedSuspension.mk) :=
    { toFun q := ReducedSuspension.mk (g q.2.1, r (q.1, q.2.2))
      map_zero_left p := (hk₀ p).symm
      map_one_left p := (hk₁ p).symm }
  have hF (t : I) (p q : X.carrier × I) (hpq : ReducedSuspension.mk (x₀ := X.basepoint) p =
      ReducedSuspension.mk q) : F (t, p) = F (t, q) := by
    obtain rfl | ⟨hp, hq⟩ := ReducedSuspension.mk_eq_mk_iff.1 hpq
    · rfl
    · exact (ReducedSuspension.mk_eq_basepoint (hlocus t p hp)).trans
        (ReducedSuspension.mk_eq_basepoint (hlocus t q hq)).symm
  have hH (t : I) := ReducedSuspension.isQuotientMap_mk.liftHomotopy_apply F hF
    (fun _ ↦ rfl) (fun _ ↦ rfl) t (X.basepoint, 0)
  rw [ReducedSuspension.mk_basepoint] at hH
  refine ⟨⟨ReducedSuspension.isQuotientMap_mk.liftHomotopy F hF (fun _ ↦ rfl) (fun _ ↦ rfl),
    fun t z hz ↦ ?_⟩⟩
  obtain rfl := mem_singleton_iff.1 hz
  exact ((hH t).trans (ReducedSuspension.mk_eq_basepoint
    (hlocus t (X.basepoint, 0) (mem_reducedSuspensionLocus.2 (Or.inl rfl))))).trans
    (Hom.map_basepoint_apply k₀).symm

/-- **The suspension is a homotopy retract of `C_i`.** Collapsing the cone on `Y` after the
inverse `ΣX → C_i` is pointed homotopic to the identity of `ΣX`. -/
theorem homotopicRel_inclConeCollapse_comp_suspensionToInclCone :
    ((inclConeCollapse f).comp (suspensionToInclCone f)).toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {(reducedSuspension.obj X).basepoint} := by
  rw [← Hom.toContinuousMap_id]
  refine homotopicRel_of_reparam (Hom.id X)
    ⟨fun q ↦ projIcc 0 1 zero_le_one (2 * q.2 - 1 + q.1 * (1 - q.2)), by fun_prop⟩
    (fun t ↦ Or.inl ?_) (fun t ↦ Or.inr ?_) _ _ (fun p ↦ ?_) (fun ⟨x, s⟩ ↦ ?_)
  · exact projIcc_of_le_left zero_le_one
      (by dsimp only; simp only [Icc.coe_zero]; linarith [unitInterval.le_one t])
  · exact projIcc_of_right_le zero_le_one (by dsimp only; simp only [Icc.coe_one]; linarith)
  · simp [suspensionToInclCone_mk, inclConeCollapse_joinedLine]
  · rw [Hom.id_apply, Hom.id_apply]
    refine congrArg (fun s ↦ ReducedSuspension.mk (x, s)) ?_
    simp only [ContinuousMap.coe_mk, Icc.coe_one, one_mul]
    rw [show 2 * (s : ℝ) - 1 + (1 - s) = s by ring, projIcc_val]

/-- **The sign of the Puppe sequence.** The collapse `C_i → ΣY` after the inverse `ΣX → C_i` is
pointed homotopic to the suspension `Σf` after the reversal of `ΣX`. -/
theorem homotopicRel_collapse_comp_suspensionToInclCone :
    ((collapse (incl f)).comp (suspensionToInclCone f)).toContinuousMap.HomotopicRel
      ((ReducedSuspension.map f.toContinuousMap f.map_basepoint).comp ReducedSuspension.reverse)
      {(reducedSuspension.obj X).basepoint} := by
  refine homotopicRel_of_reparam (Z := Y) f
    ⟨fun q ↦ projIcc 0 1 zero_le_one (1 - 2 * q.2 + q.1 * q.2), by fun_prop⟩
    (fun t ↦ Or.inr ?_) (fun t ↦ Or.inl ?_) _
    ⟨_, (congrArg (ReducedSuspension.map f.toContinuousMap f.map_basepoint)
      ReducedSuspension.reverse_basepoint).trans (ReducedSuspension.map_basepoint _ _)⟩
    (fun p ↦ ?_) (fun ⟨x, s⟩ ↦ ?_)
  · exact projIcc_of_right_le zero_le_one (by dsimp only; simp only [Icc.coe_zero]; linarith)
  · exact projIcc_of_le_left zero_le_one
      (by dsimp only; simp only [Icc.coe_one]; linarith [unitInterval.le_one t])
  · simp [suspensionToInclCone_mk, collapse_joinedLine]
  · -- The second end map is `Σf` after the reversal, by definition.
    have h : 1 - 2 * (s : ℝ) + ((1 : I) : ℝ) * s = σ s := by
      rw [Icc.coe_one, one_mul, unitInterval.coe_symm_eq]
      ring
    exact (congrArg (ReducedSuspension.map f.toContinuousMap f.map_basepoint)
      (ReducedSuspension.reverse_mk (x, s))).trans ((ReducedSuspension.map_mk _ _ _).trans
        (congrArg (fun r ↦ ReducedSuspension.mk (f x, r))
          ((congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_val zero_le_one (σ s))).symm))

/-! ### Contracting the cone on the target -/

/- The space of tracks `I → Z`, based at the constant track. A based map into it is a homotopy
of based maps relative to the basepoint. -/
private abbrev trackSpace (Z : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} :=
  ⟨C(I, Z.carrier), .const _ Z.basepoint⟩

/- Each point of `Y` moves up its cone line in `C_i` to the apex. -/
private def targetTrack : Hom Y (trackSpace (reducedMappingCone (incl f))) where
  toContinuousMap := ((line (incl f)).comp ⟨Prod.swap, continuous_swap⟩).curry
  map_basepoint := ContinuousMap.ext fun t ↦ line_basepoint (incl f) t

private lemma targetTrack_apply (y : Y.carrier) (t : I) :
    ((targetTrack f).toContinuousMap y : C(I, (reducedMappingCone (incl f)).carrier)) t =
      line (incl f) (t, y) := (rfl)

/- At time `t` the cone line of `X` through `x` starts at height `t` on the cone line of `Y`
through `f x` and follows the joined line to the apex of the cone on `X`. -/
private def mappingConeTrackLine :
    ((targetTrack f).toContinuousMap.comp f.toContinuousMap).HomotopyRel
      (.const _ (trackSpace (reducedMappingCone (incl f))).basepoint) {X.basepoint} :=
    { toContinuousMap := ((joinedLine f).comp
        ⟨fun q : (I × X.carrier) × I ↦ ((q.1.1 : ℝ) * (1 + q.2) - q.2, q.1.2), by fun_prop⟩).curry
      -- The fields are checked pointwise; both sides unfold to points of joined and cone lines.
      map_zero_left x := ContinuousMap.ext fun t ↦
        (congrArg (fun r ↦ joinedLine f (r, x))
          (by simp : ((0 : I) : ℝ) * (1 + t) - t = -t)).trans (joinedLine_neg f t x)
      map_one_left x := ContinuousMap.ext fun t ↦ by
        simpa using joinedLine_one f x
      prop' s x hx := ContinuousMap.ext fun t ↦ by
        obtain rfl := mem_singleton_iff.1 hx
        exact (joinedLine_basepoint f _).trans ((line_basepoint (incl f) t).symm.trans
          (congrArg (fun y ↦ line (incl f) (t, y)) (Hom.map_basepoint_apply f).symm)) }

private def mappingConeTrack :
    Hom (reducedMappingCone f) (trackSpace (reducedMappingCone (incl f))) :=
  desc f (targetTrack f) (mappingConeTrackLine f)

/- The values of the tracks are read off from `desc_incl` and `desc_line`, whose right sides
unfold to the displayed formulas. -/
private lemma mappingConeTrack_incl (y : Y.carrier) (t : I) :
    ((mappingConeTrack f).toContinuousMap (incl f y) : C(I, (reducedMappingCone (incl f)).carrier))
      t = line (incl f) (t, y) :=
  ContinuousMap.congr_fun (desc_incl f (targetTrack f) (mappingConeTrackLine f) y) t

private lemma mappingConeTrack_line (p : I × X.carrier) (t : I) :
    ((mappingConeTrack f).toContinuousMap (line f p) : C(I, (reducedMappingCone (incl f)).carrier))
      t = joinedLine f ((p.1 : ℝ) * (1 + t) - t, p.2) :=
  ContinuousMap.congr_fun (desc_line f (targetTrack f) (mappingConeTrackLine f) p) t

/- The cone line of `Y` through `y` is pushed up towards its apex. -/
private def inclConeTrackLine :
    ((mappingConeTrack f).toContinuousMap.comp (incl f).toContinuousMap).HomotopyRel
      (.const _ (trackSpace (reducedMappingCone (incl f))).basepoint) {Y.basepoint} :=
    { toContinuousMap := ((line (incl f)).comp
        ⟨fun q : (I × Y.carrier) × I ↦
          (projIcc 0 1 zero_le_one (q.1.1 + q.2 * (1 - q.1.1)), q.1.2), by fun_prop⟩).curry
      map_zero_left y := ContinuousMap.ext fun t ↦
        (congrArg (fun s ↦ line (incl f) (s, y))
          (by simp : projIcc 0 1 zero_le_one (((0 : I) : ℝ) + t * (1 - ((0 : I) : ℝ))) = t)).trans
          (mappingConeTrack_incl f y t).symm
      map_one_left y := ContinuousMap.ext fun t ↦ by simp
      prop' s y hy := ContinuousMap.ext fun t ↦ by
        obtain rfl := mem_singleton_iff.1 hy
        exact (line_basepoint (incl f) _).trans
          ((mappingConeTrack_incl f _ t).trans (line_basepoint (incl f) t)).symm }

private def inclConeTrack :
    Hom (reducedMappingCone (incl f)) (trackSpace (reducedMappingCone (incl f))) :=
  desc (incl f) (mappingConeTrack f) (inclConeTrackLine f)

private lemma inclConeTrack_incl (z : (reducedMappingCone f).carrier) (t : I) :
    ((inclConeTrack f).toContinuousMap (incl (incl f) z) :
      C(I, (reducedMappingCone (incl f)).carrier)) t =
      ((mappingConeTrack f).toContinuousMap z : C(I, (reducedMappingCone (incl f)).carrier)) t :=
  ContinuousMap.congr_fun (desc_incl (incl f) (mappingConeTrack f) (inclConeTrackLine f) z) t

private lemma inclConeTrack_line (p : I × Y.carrier) (t : I) :
    ((inclConeTrack f).toContinuousMap (line (incl f) p) :
      C(I, (reducedMappingCone (incl f)).carrier)) t =
      line (incl f) (projIcc 0 1 zero_le_one (p.1 + t * (1 - p.1)), p.2) :=
  ContinuousMap.congr_fun (desc_line (incl f) (mappingConeTrack f) (inclConeTrackLine f) p) t

/-- **The cone on the target is contractible in `C_i`.** The inverse `ΣX → C_i` after collapsing
the cone on `Y` is pointed homotopic to the identity of `C_i`. -/
theorem homotopicRel_suspensionToInclCone_comp_inclConeCollapse :
    ((suspensionToInclCone f).comp (inclConeCollapse f)).toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {(reducedMappingCone (incl f)).basepoint} := by
  let H : C(I × (reducedMappingCone (incl f)).carrier, (reducedMappingCone (incl f)).carrier) :=
    (inclConeTrack f).toContinuousMap.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  have hH (t : I) (z) :
      H (t, z) =
        ((inclConeTrack f).toContinuousMap z : C(I, (reducedMappingCone (incl f)).carrier)) t :=
    (rfl)
  refine .symm ⟨{ toContinuousMap := H
                  map_zero_left := fun z ↦ (hH 0 z).trans ?_
                  map_one_left := fun z ↦ (hH 1 z).trans ?_
                  prop' := fun t z hz ↦ (hH t z).trans ?_ }⟩
  · -- At time zero every track starts at its point.
    induction z using ind (incl f) with
    | target w =>
      induction w using ind f with
      | target y =>
        exact (inclConeTrack_incl f _ 0).trans ((mappingConeTrack_incl f y 0).trans
          (line_zero (incl f) y))
      | cone p =>
        refine (inclConeTrack_incl f _ 0).trans ((mappingConeTrack_line f p 0).trans ?_)
        simpa using joinedLine_coe f p.1 p.2
    | cone p =>
      refine (inclConeTrack_line f p 0).trans ?_
      simp
  · -- At time one the cone on `Y` is collapsed and the cone lines of `X` are joined lines.
    induction z using ind (incl f) with
    | target w =>
      induction w using ind f with
      | target y =>
        refine (inclConeTrack_incl f _ 1).trans ((mappingConeTrack_incl f y 1).trans
          ((line_one (incl f) y).trans ?_))
        simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, Hom.coe_toContinuousMap,
          inclConeCollapse_incl, collapse_incl]
        exact (Hom.map_basepoint_apply _).symm
      | cone p =>
        refine (inclConeTrack_incl f _ 1).trans ((mappingConeTrack_line f p 1).trans ?_)
        simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, Hom.coe_toContinuousMap,
          inclConeCollapse_incl, collapse_line, suspensionToInclCone_mk, Icc.coe_one]
        congr 2
        ring
    | cone p =>
      refine (inclConeTrack_line f p 1).trans ?_
      simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, Hom.coe_toContinuousMap,
        inclConeCollapse_line, Icc.coe_one, one_mul, add_sub_cancel, projIcc_right]
      exact (line_one (incl f) p.2).trans (Hom.map_basepoint_apply _).symm
  · obtain rfl := mem_singleton_iff.1 hz
    exact DFunLike.congr_fun (inclConeTrack f).map_basepoint t

end TauCeti.BasedTopologicalSpace.reducedMappingCone

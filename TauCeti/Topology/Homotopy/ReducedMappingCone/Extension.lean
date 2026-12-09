/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic
public import TauCeti.Topology.Homotopy.Homotopic.Rel
public import TauCeti.Topology.Category.BasedTopologicalSpace.TrackSpace

/-!
# Pointed homotopy extension for the reduced mapping cone

A based homotopy on `Y` of the restriction of a map `C_f → Z` extends to a based
homotopy on `C_f`. Thus a map `C_f → Z` factors through the collapse to `ΣX` up to
pointed homotopy if and only if its restriction to `Y` is pointed-nullhomotopic.
This is exactness at `[C_f,Z]` in the sequence of pointed homotopy classes.

The extension is an explicit based map `extensionTrack` from `C_f` to the track space of `Z`.
A point of `Y` follows the given homotopy, and the cone line through `x` follows `joinedLine`,
the line of `h` through `x` joined to the track of `f x`.

## References

* A. Hatcher, *Algebraic Topology*, §4.3, the mapping cone and the cofiber sequence.
-/

public section

noncomputable section

universe u

open Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable {X Y Z : BasedTopologicalSpace.{u}} (f : Hom X Y) (h : Hom (reducedMappingCone f) Z)
  {g : Hom Y Z} (K : (h.comp (incl f)).toContinuousMap.HomotopyRel g.toContinuousMap
    {Y.basepoint})

/-- The cone line of `h` through `x`, joined at `r = 0` to the track of `f x` under `K` run
backwards: for `r ≤ 0` it is `K (-r, f x)`, and for `r ≥ 0` it is `h` on the cone line through `x`
at height `r`. -/
def joinedLine : C(ℝ × X.carrier, Z.carrier) where
  toFun p := if p.1 ≤ 0 then K (projIcc 0 1 zero_le_one (-p.1), f p.2)
    else h (line f (projIcc 0 1 zero_le_one p.1, p.2))
  continuous_toFun := Continuous.if_le (by fun_prop) (by fun_prop) continuous_fst continuous_const
    fun p hp ↦ by simp [hp]

theorem joinedLine_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : X.carrier) :
    joinedLine f h K (r, x) = K (projIcc 0 1 zero_le_one (-r), f x) := by
  simp [joinedLine, hr]

theorem joinedLine_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : X.carrier) :
    joinedLine f h K (r, x) = h (line f (projIcc 0 1 zero_le_one r, x)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [joinedLine]
  · simp [joinedLine, hr.not_ge]

theorem joinedLine_neg (t : I) (x : X.carrier) : joinedLine f h K (-t, x) = K (t, f x) := by
  rw [joinedLine_of_nonpos f h K (neg_nonpos.2 t.property.1), neg_neg, projIcc_val]

theorem joinedLine_pos (s : I) (x : X.carrier) :
    joinedLine f h K (s, x) = h (line f (s, x)) := by
  rw [joinedLine_of_nonneg f h K s.property.1, projIcc_val]

@[simp]
theorem joinedLine_basepoint (r : ℝ) : joinedLine f h K (r, X.basepoint) = Z.basepoint := by
  simp only [joinedLine, ContinuousMap.coe_mk, Hom.map_basepoint_apply, line_basepoint]
  split_ifs
  · exact (K.eq_snd _ (mem_singleton _)).trans g.map_basepoint
  · rfl

private def targetTrack : Hom Y (trackSpace Z) where
  toContinuousMap := (K.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  map_basepoint := ContinuousMap.ext fun t ↦ (K.eq_snd t (mem_singleton _)).trans g.map_basepoint

private lemma targetTrack_apply (y : Y.carrier) (t : I) :
    (targetTrack f h K).toContinuousMap y t = K (t, y) := by
  simp [targetTrack]

/-- At time `t`, stretch the cone coordinate `s` over the signed interval `[-t,1]`.
This leaves the apex fixed and runs the prescribed homotopy on the attaching face. -/
private def coneTrack : C(I × X.carrier, C(I, Z.carrier)) :=
  ((joinedLine f h K).comp
    (⟨fun p : (I × X.carrier) × I ↦
      ((p.1.1 : ℝ) - p.2 * (1 - p.1.1), p.1.2), by fun_prop⟩ : C(_, _))).curry

private lemma coneTrack_apply (s : I) (x : X.carrier) (t : I) :
    coneTrack f h K (s, x) t = joinedLine f h K ((s : ℝ) - t * (1 - s), x) := (rfl)

/-- The **extension track** of the homotopy `K`: each point of `C_f` follows a track starting at
its image under `h`. A point `y` of the target follows `K` (`extensionTrack_incl`); the cone line
through `x` is stretched at time `t` over the signed interval `[-t, 1]` of `joinedLine`
(`extensionTrack_line`). -/
def extensionTrack : Hom (reducedMappingCone f) (trackSpace Z) :=
  desc f (targetTrack f h K)
    { toContinuousMap := coneTrack f h K
      map_zero_left := fun x ↦ ContinuousMap.ext fun t ↦ by
        simpa [ContinuousMap.toFun_eq_coe, coneTrack_apply] using
          (joinedLine_neg f h K t x).trans (targetTrack_apply f h K (f x) t).symm
      map_one_left := fun x ↦ ContinuousMap.ext fun t ↦ by
        simpa only [ContinuousMap.toFun_eq_coe, coneTrack_apply, Icc.coe_one, sub_self, mul_zero,
          sub_zero, line_one, Hom.map_basepoint_apply, ContinuousMap.const_apply] using
          (joinedLine_pos f h K 1 x)
      prop' := fun s x hx ↦ by
        obtain rfl := mem_singleton_iff.1 hx
        exact ContinuousMap.ext fun t ↦ (joinedLine_basepoint f h K _).trans
          ((K.eq_snd t (by simp)).trans (by simp)).symm }

@[simp]
theorem extensionTrack_incl (y : Y.carrier) (t : I) :
    extensionTrack f h K (incl f y) t = K (t, y) := by
  rw [extensionTrack, desc_incl, ← Hom.coe_toContinuousMap (targetTrack f h K), targetTrack_apply]

@[simp]
theorem extensionTrack_line (p : I × X.carrier) (t : I) :
    extensionTrack f h K (line f p) t = joinedLine f h K ((p.1 : ℝ) - t * (1 - p.1), p.2) := by
  -- `desc_line` leaves the cone homotopy applied to `p`; the underlying continuous map of that
  -- homotopy is the projection `coneTrack f h K` of its structure literal.
  rw [extensionTrack, desc_line, ← ContinuousMap.HomotopyWith.coe_toContinuousMap,
    coneTrack_apply]

/-- At time `0` the extension track of every point starts at its image under `h`. -/
@[simp]
theorem extensionTrack_zero (z : (reducedMappingCone f).carrier) :
    extensionTrack f h K z 0 = h z := by
  induction z using ind f with
  | target y =>
    rw [extensionTrack_incl, K.apply_zero, Hom.coe_toContinuousMap, Hom.comp_apply]
  | cone p =>
    rw [extensionTrack_line, Icc.coe_zero, zero_mul, sub_zero, joinedLine_pos]

/-- **Pointed homotopy extension along the target inclusion.** A pointed homotopy starting at
the restriction of `h` extends over the whole cone, agreeing at every time on the target. -/
theorem exists_homotopy_extension :
    ∃ (h' : Hom (reducedMappingCone f) Z)
      (L : h.toContinuousMap.HomotopyRel h'.toContinuousMap {(reducedMappingCone f).basepoint}),
      ∀ t y, L (t, incl f y) = K (t, y) := by
  refine ⟨(trackSpace.eval 1).comp (extensionTrack f h K),
    trackSpace.homotopyRel _ (extensionTrack_zero f h K) fun z ↦ by
      rw [Hom.comp_apply, trackSpace.eval_apply], fun t y ↦ ?_⟩
  rw [trackSpace.homotopyRel_apply, extensionTrack_incl]

/-- **Exactness at the mapping cone.** Up to pointed homotopy, a map on the cone factors
through the suspension precisely when its restriction to the target is pointed-nullhomotopic. -/
theorem exists_homotopicRel_comp_collapse_iff :
    (∃ d : Hom (reducedSuspension.obj X) Z,
      h.toContinuousMap.HomotopicRel (d.comp (collapse f)).toContinuousMap
        {(reducedMappingCone f).basepoint}) ↔
      (h.comp (incl f)).toContinuousMap.HomotopicRel (.const _ Z.basepoint) {Y.basepoint} := by
  constructor
  · rintro ⟨d, hd⟩
    have hr := (hd.precomp (incl f).toContinuousMap).mono (T := {Y.basepoint}) (by simp)
    have hc : (d.comp (collapse f)).toContinuousMap.comp (incl f).toContinuousMap =
        .const _ Z.basepoint := ContinuousMap.ext fun y ↦ by
      simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, Hom.coe_toContinuousMap,
        collapse_incl, Hom.map_basepoint_apply, ContinuousMap.const_apply]
    simpa only [Hom.toContinuousMap_comp, ← hc] using hr
  · rintro ⟨H⟩
    obtain ⟨h', L, hL⟩ := exists_homotopy_extension f h (g := ⟨.const _ Z.basepoint, rfl⟩) H
    have hy (y : Y.carrier) : h' (incl f y) = Z.basepoint :=
      (L.apply_one _).symm.trans ((hL 1 y).trans (H.apply_one y))
    let P := targetPair f
    let d := P.ordinaryPairQuotientDesc (_root_.TopCat.ofHom h'.toContinuousMap) Z.basepoint
      (fun ⟨_, y, hy'⟩ ↦ hy' ▸ hy y)
    let e := quotientTargetHomeomorph f
    let k : Hom (reducedSuspension.obj X) Z :=
      ⟨d.hom.comp e.symm.toContinuousMap,
        (congrArg d (quotientTargetHomeomorph_symm_basepoint f)).trans
          (P.ordinaryPairQuotientDesc_basepoint _ _ _)⟩
    refine ⟨k, ⟨L.cast rfl (ContinuousMap.ext fun z ↦ ?_)⟩⟩
    have hz := e.symm_apply_apply (P.ordinaryPairQuotientπ z)
    rw [quotientTargetHomeomorph_π] at hz
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply]
    exact ((congrArg d hz).trans (P.ordinaryPairQuotientπ_desc_apply _ _ _ z)).symm

section ConeContraction

variable {X Y : BasedTopologicalSpace.{u}} (f : Hom X Y)
  (e : Hom Y (trackSpace (reducedMappingCone f)))

-- On a cone line at height `s`, the track advances to height `s + t(1 - s)` at time `t`.
private def contractingLine : C(I × X.carrier, C(I, (reducedMappingCone f).carrier)) :=
  ((line f).comp
    ⟨fun q : (I × X.carrier) × I ↦
      (projIcc 0 1 zero_le_one (q.1.1 + q.2 * (1 - q.1.1)), q.1.2), by fun_prop⟩).curry

private lemma contractingLine_apply (p : I × X.carrier) (t : I) :
    contractingLine f p t = line f (projIcc 0 1 zero_le_one (p.1 + t * (1 - p.1)), p.2) :=
  (rfl)

/-- Extend tracks on the target of a reduced mapping cone by contracting each cone line towards
its apex. The track of an attaching point must agree with its cone line. -/
def contractingTrack (he : ∀ (a : X.carrier) (t : I), e (f a) t = line f (t, a)) :
    Hom (reducedMappingCone f) (trackSpace (reducedMappingCone f)) :=
  desc f e
    { toContinuousMap := contractingLine f
      map_zero_left := fun a ↦ ContinuousMap.ext fun t ↦ by
        simp only [ContinuousMap.toFun_eq_coe, contractingLine_apply, Icc.coe_zero,
          sub_zero, mul_one, zero_add, projIcc_val, ContinuousMap.comp_apply]
        rw [Hom.coe_toContinuousMap e, Hom.coe_toContinuousMap f]
        exact (he a t).symm
      map_one_left := fun a ↦ ContinuousMap.ext fun t ↦ by simp [contractingLine_apply]
      prop' := fun s a ha ↦ ContinuousMap.ext fun t ↦ by
        obtain rfl := mem_singleton_iff.1 ha
        simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.coe_mk, contractingLine_apply,
          ContinuousMap.comp_apply, Hom.coe_toContinuousMap, line_basepoint]
        exact ((he X.basepoint t).trans (line_basepoint f t)).symm }

variable (he : ∀ (a : X.carrier) (t : I), e (f a) t = line f (t, a))

/-- The extended track restricts to the prescribed track on the target. -/
@[simp]
lemma contractingTrack_incl (y : Y.carrier) (t : I) :
    contractingTrack f e he (incl f y) t = e y t := by
  rw [contractingTrack, desc_incl]

/-- On a cone line the extended track moves linearly in height to the apex. -/
lemma contractingTrack_line (p : I × X.carrier) (t : I) :
    contractingTrack f e he (line f p) t =
      line f (projIcc 0 1 zero_le_one (p.1 + t * (1 - p.1)), p.2) := by
  rw [contractingTrack, desc_line]
  exact contractingLine_apply f p t

end ConeContraction

end TauCeti.BasedTopologicalSpace.reducedMappingCone

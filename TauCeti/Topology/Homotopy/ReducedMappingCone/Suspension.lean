/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.ReducedMappingCone.Sequence
public import TauCeti.Topology.Category.BasedTopologicalSpace.TrackSpace

/-!
# Suspension of a reduced mapping cone

The reduced mapping cone of the suspended map `Σf` is based homeomorphic to `ΣC_f`.
The comparison sends the cone line of a suspended point `[x, s]` to the suspension
of the cone line through `x` at the same suspension parameter `s`.
Together with reversal of the suspension coordinate, it identifies the cone term in
each block of the Puppe sequence with the suspension of the preceding cone term.
-/

public section

noncomputable section

universe u

open CategoryTheory Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y)

private abbrev suspendedCone := reducedMappingCone (reducedSuspension.map f)

private def suspendedNullhomotopy :
    ((reducedSuspension.map (incl f)).toContinuousMap.comp
      (reducedSuspension.map f).toContinuousMap).HomotopyRel
      (.const _ (reducedSuspension.obj (reducedMappingCone f)).basepoint)
      {(reducedSuspension.obj X).basepoint} :=
  ((nullhomotopy f (Hom.id (reducedMappingCone f))).reducedSuspensionMap
    (y₀ := (reducedMappingCone f).basepoint) (by simp) rfl).cast
    (by simp only [Hom.id_comp, reducedSuspension_map_toContinuousMap]; exact
      ReducedSuspension.map_comp _ _ _ _)
    (ReducedSuspension.continuousMap_ext fun p ↦
      (ReducedSuspension.map_mk (.const X.carrier (reducedMappingCone f).basepoint)
        (x₀ := X.basepoint) (y₀ := (reducedMappingCone f).basepoint) rfl p).trans
        (ReducedSuspension.mk_basepoint p.2))

private def toSuspendedCone :
    Hom (suspendedCone f) (reducedSuspension.obj (reducedMappingCone f)) :=
  desc (reducedSuspension.map f) (reducedSuspension.map (incl f)) (suspendedNullhomotopy f)

private theorem toSuspendedCone_incl (y : (reducedSuspension.obj Y).carrier) :
    toSuspendedCone f (incl (reducedSuspension.map f) y) =
      DFunLike.coe (F := Hom (reducedSuspension.obj Y) _) (reducedSuspension.map (incl f)) y :=
  desc_incl _ _ _ y

private theorem toSuspendedCone_line (t : I) (p : X.carrier × I) :
    toSuspendedCone f (line (reducedSuspension.map f) (t, ReducedSuspension.mk p)) =
      ReducedSuspension.mk (line f (t, p.1), p.2) := by
  rw [toSuspendedCone, desc_line]
  exact (ContinuousMap.HomotopyRel.cast_apply ..).trans <|
    (ContinuousMap.HomotopyRel.reducedSuspensionMap_apply_mk ..).trans <| by
      rw [nullhomotopy_apply, Hom.id_apply]

private def targetSuspensionTrack : Hom Y (trackSpace (suspendedCone f)) where
  toContinuousMap := ((incl (reducedSuspension.map f)).toContinuousMap.comp
    ReducedSuspension.mk).curry
  map_basepoint := ContinuousMap.ext fun s ↦ by
    rw [ContinuousMap.curry_apply, ContinuousMap.comp_apply,
      ReducedSuspension.mk_basepoint (x₀ := Y.basepoint), ← reducedSuspension_obj_basepoint]
    exact (incl (reducedSuspension.map f)).map_basepoint

private theorem targetSuspensionTrack_apply (y : Y.carrier) (s : I) :
    targetSuspensionTrack f y s = incl (reducedSuspension.map f) (ReducedSuspension.mk (y, s)) :=
  (rfl)

private def lineSuspensionTrack : C(I × X.carrier, (trackSpace (suspendedCone f)).carrier) :=
  ((line (reducedSuspension.map f)).comp
    ⟨fun p : (I × X.carrier) × I ↦ (p.1.1, ReducedSuspension.mk (p.1.2, p.2)),
      by fun_prop⟩).curry

private theorem lineSuspensionTrack_apply (t : I) (x : X.carrier) (s : I) :
    lineSuspensionTrack f (t, x) s =
      line (reducedSuspension.map f) (t, ReducedSuspension.mk (x, s)) := (rfl)

private def suspensionTrack : Hom (reducedMappingCone f) (trackSpace (suspendedCone f)) :=
  desc f (targetSuspensionTrack f)
    { toContinuousMap := lineSuspensionTrack f
      map_zero_left := fun x ↦ ContinuousMap.ext fun s ↦ by
        -- Evaluate the two tracks at time `s` to compare their cone attaching faces.
        change lineSuspensionTrack f (0, x) s = targetSuspensionTrack f (f.toContinuousMap x) s
        rw [lineSuspensionTrack_apply, line_zero, reducedSuspension_map_apply_mk,
          targetSuspensionTrack_apply, Hom.coe_toContinuousMap]
      map_one_left := fun x ↦ ContinuousMap.ext fun s ↦ by
        exact (lineSuspensionTrack_apply f 1 x s).trans (line_one _ _)
      prop' := by
        rintro t x rfl
        exact ContinuousMap.ext fun s ↦ by
          -- The marked meridian is a constant track at both ends of this equality.
          change lineSuspensionTrack f (t, X.basepoint) s =
            targetSuspensionTrack f (f.toContinuousMap X.basepoint) s
          rw [lineSuspensionTrack_apply, targetSuspensionTrack_apply, f.map_basepoint]
          rw [ReducedSuspension.mk_basepoint (x₀ := X.basepoint),
            ReducedSuspension.mk_basepoint (x₀ := Y.basepoint),
            ← reducedSuspension_obj_basepoint X, ← reducedSuspension_obj_basepoint Y,
            line_basepoint, Hom.map_basepoint_apply] }

@[simp]
private theorem suspensionTrack_incl (y : Y.carrier) (s : I) :
    suspensionTrack f (incl f y) s = incl (reducedSuspension.map f) (ReducedSuspension.mk (y, s)) :=
  (congrArg (fun c : C(I, (suspendedCone f).carrier) ↦ c s) (desc_incl _ _ _ y)).trans
    (targetSuspensionTrack_apply f y s)

@[simp]
private theorem suspensionTrack_line (t : I) (x : X.carrier) (s : I) :
    suspensionTrack f (line f (t, x)) s =
      line (reducedSuspension.map f) (t, ReducedSuspension.mk (x, s)) :=
  (congrArg (fun c : C(I, (suspendedCone f).carrier) ↦ c s) (desc_line _ _ _ (t, x))).trans
    (lineSuspensionTrack_apply f t x s)

private theorem suspensionTrack_eq_basepoint (p : (reducedMappingCone f).carrier × I)
    (hp : p ∈ reducedSuspensionLocus _ (reducedMappingCone f).basepoint) :
    suspensionTrack f p.1 p.2 = (suspendedCone f).basepoint := by
  obtain ⟨z, s⟩ := p
  have hend : z = (reducedMappingCone f).basepoint ∨ s = 0 ∨ s = 1 :=
    mem_reducedSuspensionLocus.1 hp
  rcases hend with rfl | hend
  · exact congrArg (fun c : C(I, (suspendedCone f).carrier) ↦ c s)
      (suspensionTrack f).map_basepoint
  · -- At either suspension endpoint, the suspended source and target points are basepoints.
    induction z using ind f with
    | target y =>
      rw [suspensionTrack_incl]
      rcases hend with rfl | rfl <;>
        simp only [ReducedSuspension.mk_zero, ReducedSuspension.mk_one,
          ← reducedSuspension_obj_basepoint, Hom.map_basepoint_apply]
    | cone p =>
      obtain ⟨t, x⟩ := p
      rw [suspensionTrack_line]
      rcases hend with rfl | rfl <;>
        simp only [ReducedSuspension.mk_zero, ReducedSuspension.mk_one,
          ← reducedSuspension_obj_basepoint, line_basepoint]

private def fromSuspendedCone :
    Hom (reducedSuspension.obj (reducedMappingCone f)) (suspendedCone f) where
  toContinuousMap := ReducedSuspension.lift (suspensionTrack f).toContinuousMap.uncurry
    (suspendedCone f).basepoint (suspensionTrack_eq_basepoint f)
  map_basepoint := ReducedSuspension.lift_basepoint _ _ _

private theorem fromSuspendedCone_mk (p : (reducedMappingCone f).carrier × I) :
    fromSuspendedCone f (ReducedSuspension.mk p) = suspensionTrack f p.1 p.2 :=
  ReducedSuspension.lift_mk _ _ _ p

/-- The based homeomorphism from the reduced mapping cone of `Σf` to `ΣC_f`. -/
def suspensionIso :
    reducedMappingCone (reducedSuspension.map f) ≅
      reducedSuspension.obj (reducedMappingCone f) where
  hom := toSuspendedCone f
  inv := fromSuspendedCone f
  hom_inv_id := by
    refine hom_ext _ (fun y ↦ ?_) (fun ⟨t, z⟩ ↦ ?_)
    · obtain ⟨p, rfl⟩ := ReducedSuspension.mk_surjective y
      rw [comp_eq_hom_comp, Hom.comp_apply, toSuspendedCone_incl, reducedSuspension_map_apply_mk,
        fromSuspendedCone_mk, suspensionTrack_incl, id_eq_hom_id, Hom.id_apply]
    · obtain ⟨p, rfl⟩ := ReducedSuspension.mk_surjective z
      rw [comp_eq_hom_comp, Hom.comp_apply, toSuspendedCone_line, fromSuspendedCone_mk,
        suspensionTrack_line, id_eq_hom_id, Hom.id_apply]
  inv_hom_id := Hom.ext (ReducedSuspension.continuousMap_ext fun ⟨z, s⟩ ↦ by
    have h : toSuspendedCone f (suspensionTrack f z s) = ReducedSuspension.mk (z, s) := by
      induction z using ind f with
      | target y => rw [suspensionTrack_incl, toSuspendedCone_incl, reducedSuspension_map_apply_mk]
      | cone p =>
        obtain ⟨t, x⟩ := p
        rw [suspensionTrack_line, toSuspendedCone_line]
    simpa only [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      id_eq_hom_id, Hom.toContinuousMap_id] using!
      (congrArg (toSuspendedCone f) (fromSuspendedCone_mk f (z, s))).trans h)

@[simp]
theorem suspensionIso_hom_incl (y : (reducedSuspension.obj Y).carrier) :
    DFunLike.coe (F := Hom (reducedMappingCone (reducedSuspension.map f)) _) (suspensionIso f).hom
      (incl (reducedSuspension.map f) y) =
    DFunLike.coe (F := Hom (reducedSuspension.obj Y) _) (reducedSuspension.map (incl f)) y :=
  toSuspendedCone_incl f y

@[simp]
theorem suspensionIso_hom_line (t : I) (p : X.carrier × I) :
    DFunLike.coe (F := Hom (reducedMappingCone (reducedSuspension.map f)) _) (suspensionIso f).hom
      (line (reducedSuspension.map f) (t, ReducedSuspension.mk p)) =
    ReducedSuspension.mk (line f (t, p.1), p.2) :=
  toSuspendedCone_line f t p

/-- The comparison of cones identifies the target inclusion with its suspension. -/
@[reassoc]
theorem incl_comp_suspensionIso_hom :
    incl (reducedSuspension.map f) ≫ (suspensionIso f).hom = reducedSuspension.map (incl f) :=
  Hom.ext <| ContinuousMap.ext fun y ↦ by
    simpa only [comp_eq_hom_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      Hom.coe_toContinuousMap] using! suspensionIso_hom_incl f y

@[simp]
theorem suspensionIso_inv_mk_incl (y : Y.carrier) (s : I) :
    DFunLike.coe (F := Hom (reducedSuspension.obj (reducedMappingCone f)) _) (suspensionIso f).inv
      (ReducedSuspension.mk (incl f y, s)) =
    incl (reducedSuspension.map f) (ReducedSuspension.mk (y, s)) :=
  (fromSuspendedCone_mk f _).trans (suspensionTrack_incl f y s)

@[simp]
theorem suspensionIso_inv_mk_line (t : I) (x : X.carrier) (s : I) :
    DFunLike.coe (F := Hom (reducedSuspension.obj (reducedMappingCone f)) _) (suspensionIso f).inv
      (ReducedSuspension.mk (line f (t, x), s)) =
    line (reducedSuspension.map f) (t, ReducedSuspension.mk (x, s)) :=
  (fromSuspendedCone_mk f _).trans (suspensionTrack_line f t x s)

/-- The comparison of suspended cones commutes with the maps induced by commutative squares. -/
def suspensionConeNatIso :
    reducedSuspension.mapArrow ⋙ functor.{u} ≅ functor ⋙ reducedSuspension :=
  NatIso.ofComponents (fun a ↦ suspensionIso a.hom) fun {a b} s ↦ by
    apply hom_ext (reducedSuspension.map a.hom) <;> intro p
    · obtain ⟨q, rfl⟩ := ReducedSuspension.mk_surjective p
      have h : map (reducedSuspension.mapArrow.map s)
          (incl (reducedSuspension.map a.hom) (ReducedSuspension.mk q)) =
          incl (reducedSuspension.map b.hom)
            (ReducedSuspension.mk (s.right.toContinuousMap q.1, q.2)) := by
        refine Eq.trans ?_ (congrArg (incl (reducedSuspension.map b.hom))
          (reducedSuspension_map_apply_mk s.right q))
        simpa only [Functor.mapArrow_obj, Arrow.mk_hom, Functor.mapArrow_map, Arrow.homMk_right]
          using! map_incl (reducedSuspension.mapArrow.map s) (ReducedSuspension.mk q)
      simp only [comp_eq_hom_comp, Hom.comp_apply, Functor.comp_map, functor_map]
      rw [h, suspensionIso_hom_incl, suspensionIso_hom_incl, reducedSuspension_map_apply_mk,
        reducedSuspension_map_apply_mk, reducedSuspension_map_apply_mk, map_incl]
      rfl
    · obtain ⟨t, z⟩ := p
      obtain ⟨q, rfl⟩ := ReducedSuspension.mk_surjective z
      have h : map (reducedSuspension.mapArrow.map s)
          (line (reducedSuspension.map a.hom) (t, ReducedSuspension.mk q)) =
          line (reducedSuspension.map b.hom)
            (t, ReducedSuspension.mk (s.left.toContinuousMap q.1, q.2)) := by
        refine Eq.trans ?_ (congrArg (fun w ↦ line (reducedSuspension.map b.hom) (t, w))
          (reducedSuspension_map_apply_mk s.left q))
        simpa only [Functor.mapArrow_obj, Arrow.mk_hom, Functor.mapArrow_map, Arrow.homMk_left]
          using! map_line (reducedSuspension.mapArrow.map s) (t, ReducedSuspension.mk q)
      simp only [comp_eq_hom_comp, Hom.comp_apply, Functor.comp_map, functor_map]
      rw [h, suspensionIso_hom_line, suspensionIso_hom_line, reducedSuspension_map_apply_mk,
        map_line]
      rfl

private def signedSuspensionArrowIso (a : Arrow BasedTopologicalSpace.{u}) :
    signedSuspension.obj a ≅ reducedSuspension.mapArrow.obj a :=
  Arrow.isoMk
    { hom := reducedSuspensionReverse a.left
      inv := reducedSuspensionReverse a.left
      hom_inv_id := reducedSuspensionReverse_comp_reducedSuspensionReverse
      inv_hom_id := reducedSuspensionReverse_comp_reducedSuspensionReverse }
    (Iso.refl (reducedSuspension.obj a.right)) (Category.comp_id _).symm

@[simp]
private theorem signedSuspensionArrowIso_hom_left (a : Arrow BasedTopologicalSpace.{u}) :
    (signedSuspensionArrowIso a).hom.left = reducedSuspensionReverse a.left := (rfl)

@[simp]
private theorem signedSuspensionArrowIso_hom_right (a : Arrow BasedTopologicalSpace.{u}) :
    (signedSuspensionArrowIso a).hom.right = 𝟙 (reducedSuspension.obj a.right) := (rfl)

/-- On each successive block of the Puppe sequence the cone is the suspension of the previous
cone. The comparison first changes the source coordinate by reversal. -/
def signedSuspensionConeNatIso :
    signedSuspension ⋙ functor.{u} ≅ functor ⋙ reducedSuspension :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents signedSuspensionArrowIso (fun s ↦ Arrow.hom_ext _ _
      (by simpa only [Functor.mapArrow_map, Arrow.homMk_left, signedSuspension_map_left,
        Arrow.comp_left, signedSuspensionArrowIso_hom_left] using!
        reducedSuspension_map_comp_reducedSuspensionReverse s.left)
      (by simp only [Functor.mapArrow_map, Arrow.homMk_right, signedSuspension_map_right,
            Arrow.comp_right, signedSuspensionArrowIso_hom_right]
          exact (Category.comp_id _).trans (Category.id_comp _).symm)))
    functor ≪≫ suspensionConeNatIso

end TauCeti.BasedTopologicalSpace.reducedMappingCone

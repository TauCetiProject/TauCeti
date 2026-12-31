/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic
import TauCeti.Topology.Category.BasedTopologicalSpace.TrackSpace

/-!
# The mapping cone of a cofibration

Let `A` be a subset of a based space `X` which contains the basepoint, with inclusion `i : A → X`.
Collapsing the cone is a based map `C_i → X/A` from the reduced mapping cone to the pointed quotient
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.toPairQuotient`). If `A` has the homotopy
extension property, this map is a pointed homotopy equivalence
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.exists_homotopyInverse_toPairQuotient`).

The homotopy extension property extends the homotopy which pushes `A` along the cone to its apex to
a homotopy of maps `X → C_i` starting at the inclusion. Its end sends `A` to the apex, so it induces
the homotopy inverse `X/A → C_i`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (homotopy extension,
  collapsing contractible subcomplexes, mapping cones).
-/

public section

noncomputable section

universe u

open CategoryTheory Set
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable (X : BasedTopologicalSpace.{u}) {A : Set X.carrier} (hA : X.basepoint ∈ A)

private theorem pairQuotientπ_comp_ofSubsetι :
    (pairQuotientπ X hA).toContinuousMap.comp (ofSubsetι X hA).toContinuousMap =
      .const _ (pairQuotient X A).basepoint := by
  simpa only [comp_eq_hom_comp, Hom.toContinuousMap_comp] using
    congrArg Hom.toContinuousMap (ofSubsetι_comp_pairQuotientπ X hA)

/-- The map from the reduced mapping cone of the inclusion `A ⟶ X` to `X/A` which collapses the
cone. -/
def toPairQuotient : Hom (reducedMappingCone (ofSubsetι X hA)) (pairQuotient X A) :=
  desc _ (pairQuotientπ X hA) <| (ContinuousMap.HomotopyRel.refl (.const _ _) _).cast
    (pairQuotientπ_comp_ofSubsetι X hA).symm rfl

@[simp]
theorem toPairQuotient_incl (x : X.carrier) :
    toPairQuotient X hA (incl (ofSubsetι X hA) x) =
      (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x := by
  rw [toPairQuotient, desc_incl, pairQuotientπ_apply]

/-- The cone is sent to the basepoint. -/
@[simp]
theorem toPairQuotient_line (p : I × A) :
    toPairQuotient X hA (line (ofSubsetι X hA) p) = (pairQuotient X A).basepoint := by
  rw [toPairQuotient, desc_line]
  -- The nullhomotopy which defines `toPairQuotient` is constant at the basepoint.
  rfl

/-- The composite `X → C_i → X/A` is the collapse map of `A`. -/
@[simp]
theorem toPairQuotient_comp_incl :
    (toPairQuotient X hA).comp (incl (ofSubsetι X hA)) = pairQuotientπ X hA :=
  DFunLike.ext _ _ fun x ↦ by
    rw [Hom.comp_apply, toPairQuotient_incl, pairQuotientπ_apply]

section Inverse

variable {X} {hA} (H : C(I × X.carrier, (reducedMappingCone (ofSubsetι X hA)).carrier))
  (HA : ∀ (t : I) (a : A), H (t, a) = line (ofSubsetι X hA) (t, a))

/-- The map `X/A → C_i` induced by the end of a homotopy on `X` which pushes `A` along the cone to
its apex. -/
private def ofPairQuotient : Hom (pairQuotient X A) (reducedMappingCone (ofSubsetι X hA)) :=
  pairQuotientDesc X (H.comp ⟨fun x ↦ (1, x), by fun_prop⟩) fun a ha ↦
    (HA 1 ⟨a, ha⟩).trans (line_one _ _)

private theorem ofPairQuotient_π (x : X.carrier) :
    ofPairQuotient H HA ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x) =
      H (1, x) :=
  pairQuotientDesc_π X _ _ x

variable (H₀ : ∀ x, H (0, x) = incl (ofSubsetι X hA) x)

include HA in
private theorem apply_ofSubsetι (t : I) (a : (ofSubset X A hA).carrier) :
    H (t, DFunLike.coe (F := Hom (ofSubset X A hA) X) (ofSubsetι X hA) a) =
      line (ofSubsetι X hA) (t, a) :=
  (congrArg (fun x ↦ H (t, x)) (ofSubsetι_apply X hA a)).trans (HA t a)

/-- The track of a point of the mapping cone: `H` on `X`, and up to the apex on the cone lines. -/
private def coneTrack :
    Hom (reducedMappingCone (ofSubsetι X hA)) (trackSpace (reducedMappingCone (ofSubsetι X hA))) :=
  desc _
    ⟨(H.comp .prodSwap).curry, ContinuousMap.ext fun t ↦
      (HA t ⟨X.basepoint, hA⟩).trans (line_basepoint (ofSubsetι X hA) t)⟩
    { toContinuousMap := ((line (ofSubsetι X hA)).comp
        ⟨fun p : (I × A) × I ↦ (max p.1.1 p.2, p.1.2), by fun_prop⟩).curry
      map_zero_left a := ContinuousMap.ext fun t ↦ by
        simpa [-ofSubsetι_apply] using (apply_ofSubsetι H HA t a).symm
      map_one_left a := ContinuousMap.ext fun t ↦ by
        simp [max_eq_left (unitInterval.le_one' (t := t))]
      prop' s a ha := ContinuousMap.ext fun t ↦ by
        obtain rfl := mem_singleton_iff.1 ha
        simpa [-ofSubsetι_apply, -ofSubset_basepoint] using ((apply_ofSubsetι H HA t _).trans
          (line_basepoint (ofSubsetι X hA) t)).symm }

private theorem coneTrack_incl (x : X.carrier) (t : I) :
    coneTrack H HA (incl (ofSubsetι X hA) x) t = H (t, x) :=
  -- The curried map `t ↦ H (t, x)` which defines `coneTrack` on `X` is evaluated by definition.
  DFunLike.congr_fun (desc_incl (Z := trackSpace _) _ _ _ x) t

private theorem coneTrack_line (s : I) (a : A) (t : I) :
    coneTrack H HA (line (ofSubsetι X hA) (s, a)) t = line (ofSubsetι X hA) (max s t, a) :=
  -- The homotopy which defines `coneTrack` on the cone is, by definition, given by the curried map
  -- `t ↦ line (max s t, a)`.
  DFunLike.congr_fun (desc_line (Z := trackSpace _) (ofSubsetι X hA) _ _ (s, a)) t

include H₀ in
private theorem homotopicRel_id_ofPairQuotient_comp :
    (Hom.id (reducedMappingCone (ofSubsetι X hA))).toContinuousMap.HomotopicRel
      ((ofPairQuotient H HA).comp (toPairQuotient X hA)).toContinuousMap
      {(reducedMappingCone (ofSubsetι X hA)).basepoint} := by
  refine ⟨trackSpace.homotopyRel (coneTrack H HA) (fun z ↦ ?_) fun z ↦ ?_⟩
  · induction z using ind _ with
    | target x => rw [coneTrack_incl, H₀, Hom.id_apply]
    | cone p =>
      rw [← Prod.mk.eta (p := p), coneTrack_line, max_eq_left unitInterval.nonneg', Hom.id_apply]
  · induction z using ind _ with
    | target x => rw [coneTrack_incl, Hom.comp_apply, toPairQuotient_incl, ofPairQuotient_π]
    | cone p =>
      rw [← Prod.mk.eta (p := p), coneTrack_line, max_eq_right unitInterval.le_one', line_one,
        Hom.comp_apply, toPairQuotient_line, Hom.map_basepoint_apply]

include H₀ in
private theorem homotopicRel_id_toPairQuotient_comp :
    (Hom.id (pairQuotient X A)).toContinuousMap.HomotopicRel
      ((toPairQuotient X hA).comp (ofPairQuotient H HA)).toContinuousMap
      {(pairQuotient X A).basepoint} := by
  let G : Hom (pairQuotient X A) (trackSpace (pairQuotient X A)) :=
    pairQuotientDesc X (((toPairQuotient X hA).toContinuousMap.comp (H.comp .prodSwap)).curry)
      fun a ha ↦ ContinuousMap.ext fun t ↦
        (congrArg (toPairQuotient X hA) (HA t ⟨a, ha⟩)).trans (toPairQuotient_line X hA _)
  have hG (x : X.carrier) (t : I) :
      G ((TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotientπ x) t =
        toPairQuotient X hA (H (t, x)) :=
    -- The curried map which defines `G` is evaluated by definition.
    DFunLike.congr_fun (pairQuotientDesc_π X (Z := trackSpace _) _ _ x) t
  refine ⟨trackSpace.homotopyRel G (fun z ↦ ?_) fun z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := pairQuotientπ_surjective X hA z
    rw [pairQuotientπ_apply, hG, H₀, toPairQuotient_incl, Hom.id_apply]
  · obtain ⟨x, rfl⟩ := pairQuotientπ_surjective X hA z
    rw [pairQuotientπ_apply, hG, Hom.comp_apply, ofPairQuotient_π]

end Inverse

/-- **The cone of a cofibration is its quotient.** For a subset with the homotopy extension
property, collapsing the cone has a pointed homotopy inverse. -/
theorem exists_homotopyInverse_toPairQuotient (h : HasHomotopyExtensionProperty A) :
    ∃ r : Hom (pairQuotient X A) (reducedMappingCone (ofSubsetι X hA)),
      (r.comp (toPairQuotient X hA)).toContinuousMap.HomotopicRel (.id _)
        {(reducedMappingCone (ofSubsetι X hA)).basepoint} ∧
      ((toPairQuotient X hA).comp r).toContinuousMap.HomotopicRel (.id _)
        {(pairQuotient X A).basepoint} := by
  obtain ⟨H, H₀, HA⟩ := h.exists_extension (incl (ofSubsetι X hA)).toContinuousMap
    (line (ofSubsetι X hA)) fun a ↦ by
      rw [line_zero, Hom.coe_toContinuousMap, ofSubsetι_apply]
  refine ⟨ofPairQuotient H HA, ?_, ?_⟩
  · simpa using (homotopicRel_id_ofPairQuotient_comp H HA H₀).symm
  · simpa using (homotopicRel_id_toPairQuotient_comp H HA H₀).symm

end TauCeti.BasedTopologicalSpace.reducedMappingCone

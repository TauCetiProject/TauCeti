/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.DoubleAlong.Map
public import TauCeti.Topology.VectorBundle.FiniteRank.DoubleAlong
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

/-!
# Pulling back doubled bundle pairs

Pulling back a complex bundle core under a continuous map of pairs preserves its real structure.
The double of the pulled-back core is isomorphic to the pullback of the doubled core.
-/

public noncomputable section

open CategoryTheory Set

namespace TauCeti.FiniteRankBundleCore

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}

/-- Pullback along a map of pairs preserves the real coordinate subbundle. -/
theorem IsRealAlong.pullback {C : FiniteRankBundleCore ℂ Y}
    (hC : C.IsRealAlong B) (f : C(X, Y)) (hf : MapsTo f A B) : (C.pullback f).IsRealAlong A :=
  isRealAlong_iff_coordChange_star.2 fun i j x hx hi hj v ↦
    (isRealAlong_iff_coordChange_star.1 hC) (f i) (f j) (f x) (hf hx) hi hj v

variable (C : FiniteRankBundleCore ℂ Y) (hC : C.IsRealAlong B)
  (f : C(X, Y)) (hf : MapsTo f A B)

private theorem doubleAlong_pullback_baseSet (i x : DoubleAlong A) :
    x ∈ ((C.pullback f).doubleAlong (hC.pullback f hf)).core.baseSet i ↔
      x ∈ ((C.doubleAlong hC).pullback (DoubleAlong.mapPair f hf)).core.baseSet i := by
  rw [mem_baseSet_doubleAlong, mem_baseSet_pullback,
    mem_baseSet_pullback, mem_baseSet_doubleAlong,
    DoubleAlong.fold_mapPair, DoubleAlong.fold_mapPair]

private abbrev sourceDouble := (C.pullback f).doubleAlong (hC.pullback f hf)
private abbrev targetDouble := (C.doubleAlong hC).pullback (DoubleAlong.mapPair f hf)

private theorem doubleAlong_pullback_coord (i j x : DoubleAlong A)
    (hi : x ∈ (sourceDouble C hC f hf).core.baseSet i)
    (hj : x ∈ (sourceDouble C hC f hf).core.baseSet j) :
    (sourceDouble C hC f hf).core.coordChange i j x =
      (targetDouble C hC f hf).core.coordChange i j x := by
  let g := DoubleAlong.mapPair f hf
  induction x using DoubleAlong.induction_on with
  | hl x =>
    change doubleAlongCoordChange (C.pullback f) A i j (DoubleAlong.inl A x) =
      doubleAlongCoordChange C B (g i) (g j) (g (DoubleAlong.inl A x))
    rw [DoubleAlong.mapPair_inl, doubleAlongCoordChange_inl, doubleAlongCoordChange_inl]
    rw [DoubleAlong.fold_mapPair, DoubleAlong.fold_mapPair]
    rfl
  | hr x =>
    have hi' : x ∈ (C.pullback f).core.baseSet (DoubleAlong.fold A i) :=
      by simpa only [DoubleAlong.fold_inr] using (mem_baseSet_doubleAlong _ _).1 hi
    have hj' : x ∈ (C.pullback f).core.baseSet (DoubleAlong.fold A j) :=
      by simpa only [DoubleAlong.fold_inr] using (mem_baseSet_doubleAlong _ _).1 hj
    have hfi : f x ∈ C.core.baseSet (DoubleAlong.fold B (g i)) := by
      rw [DoubleAlong.fold_mapPair]
      exact hi'
    have hfj : f x ∈ C.core.baseSet (DoubleAlong.fold B (g j)) := by
      rw [DoubleAlong.fold_mapPair]
      exact hj'
    change doubleAlongCoordChange (C.pullback f) A i j (DoubleAlong.inr A x) =
      doubleAlongCoordChange C B (g i) (g j) (g (DoubleAlong.inr A x))
    rw [DoubleAlong.mapPair_inr, doubleAlongCoordChange_inr (hC.pullback f hf) hi' hj',
      doubleAlongCoordChange_inr hC hfi hfj, DoubleAlong.fold_mapPair, DoubleAlong.fold_mapPair]
    rfl

/-- Doubling the pullback of a pair gives the actual pullback of its doubled core along the
two-sheet map. The comparison is the identity in the preferred coordinate fibre. -/
def doubleAlongPullbackIso :
    (C.pullback f).doubleAlong (hC.pullback f hf) ≅
      (C.doubleAlong hC).pullback (DoubleAlong.mapPair f hf) :=
  constIso (fun i _ hx ↦ (doubleAlong_pullback_baseSet C hC f hf i _).1 hx)
    (ContinuousLinearEquiv.refl ℂ (Fin C.rank → ℂ)) fun i j x hi hj ↦ by
      have h := doubleAlong_pullback_coord C hC f hf i j x hi hj
      exact ContinuousLinearMap.ext fun v ↦ congrArg (fun K : (Fin C.rank → ℂ) →L[ℂ] _ ↦ K v) h

/-- In the native coordinate fibre the comparison reads the identity. -/
theorem doubleAlongPullbackIso_hom_apply (z : DoubleAlong A) (v : Fin C.rank → ℂ) :
    (doubleAlongPullbackIso C hC f hf).hom.fiberMap z v = v := by
  have h : (doubleAlongPullbackIso C hC f hf).hom.fiberMap z =
      (ContinuousLinearEquiv.refl ℂ (Fin C.rank → ℂ)).toContinuousLinearMap := by
    unfold doubleAlongPullbackIso
    exact fiberMap_constIso_hom _ _ _ z
  exact congrArg (fun K : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ) ↦ K v) h

/-- The inverse comparison also reads as the identity on the native coordinate fibre. -/
theorem doubleAlongPullbackIso_inv_apply (z : DoubleAlong A) (v : Fin C.rank → ℂ) :
    (doubleAlongPullbackIso C hC f hf).inv.fiberMap z v = v := by
  have h : (doubleAlongPullbackIso C hC f hf).inv.fiberMap z =
      (ContinuousLinearEquiv.refl ℂ (Fin C.rank → ℂ)).symm.toContinuousLinearMap := by
    unfold doubleAlongPullbackIso
    exact fiberMap_constIso_inv _ _ _ z
  exact congrArg (fun K : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ) ↦ K v) h

end TauCeti.FiniteRankBundleCore

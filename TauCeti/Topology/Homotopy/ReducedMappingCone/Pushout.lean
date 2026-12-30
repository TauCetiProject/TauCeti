/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.ReducedMappingCone.Basic
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# The reduced mapping cone as a pushout

The reduced mapping cone `C_f` of a based map `f : X → Y` is `Y` with the cylinder `X × I` glued to
it along the subspace `X × {0, 1} ∪ {x₀} × I`, the locus that the reduced suspension collapses. The
gluing map `TauCeti.BasedTopologicalSpace.reducedMappingCone.attachingMap` sends `(x, 0)` to `f x`
and every other point of the locus to the basepoint of `Y`. It is continuous for all based spaces,
and the square it forms with the cone lines and the inclusion of `Y` is a pushout of topological
spaces (`TauCeti.BasedTopologicalSpace.reducedMappingCone.isPushout_attachingMap`).

When `X` is a `T₁` space the locus is closed, so `Y` is a closed subspace of `C_f`
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.isClosedEmbedding_incl`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, for spaces glued
  along a map and the mapping cone.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}} (f : Hom X Y)

/-- The map along which the cylinder `X × I` is glued to `Y` to form the reduced mapping cone of
`f`. It is defined on `X × {0, 1} ∪ {x₀} × I`, sends `(x, 0)` to `f x`, and sends every other point
to the basepoint. -/
def attachingMap : C(reducedSuspensionLocus X.carrier X.basepoint, Y.carrier) where
  toFun p := if p.val.2 = 0 then f p.val.1 else Y.basepoint
  continuous_toFun := by
    have ht (t : I) : IsOpen {p : reducedSuspensionLocus X.carrier X.basepoint | p.val.2 ≠ t} :=
      isOpen_ne_fun (by fun_prop) (by fun_prop)
    refine continuous_def.2 fun U hU ↦ ?_
    have hfU : IsOpen {p : reducedSuspensionLocus X.carrier X.basepoint | f p.val.1 ∈ U} :=
      hU.preimage (by fun_prop)
    by_cases hy : Y.basepoint ∈ U
    · convert (ht 0).union hfU using 1
      ext p
      by_cases hp : p.val.2 = 0 <;> simp [hp, hy]
    · convert (ht 1).inter hfU using 1
      ext p
      obtain ⟨⟨x, t⟩, hp⟩ := p
      obtain rfl | rfl | rfl := mem_reducedSuspensionLocus.1 hp <;>
        simp [hy, Hom.map_basepoint_apply]

theorem attachingMap_apply (p : reducedSuspensionLocus X.carrier X.basepoint) :
    attachingMap f p = if p.val.2 = 0 then f p.val.1 else Y.basepoint :=
  (rfl)

@[simp]
theorem attachingMap_zero (x : X.carrier)
    (h : (x, (0 : I)) ∈ reducedSuspensionLocus X.carrier X.basepoint) :
    attachingMap f ⟨(x, 0), h⟩ = f x :=
  ite_eq_left rfl

@[simp]
theorem attachingMap_one (x : X.carrier)
    (h : (x, (1 : I)) ∈ reducedSuspensionLocus X.carrier X.basepoint) :
    attachingMap f ⟨(x, 1), h⟩ = Y.basepoint :=
  ite_eq_right one_ne_zero

@[simp]
theorem attachingMap_basepoint (t : I)
    (h : (X.basepoint, t) ∈ reducedSuspensionLocus X.carrier X.basepoint) :
    attachingMap f ⟨(X.basepoint, t), h⟩ = Y.basepoint := by
  rw [attachingMap_apply, Hom.map_basepoint_apply, ite_self]

/-- On the locus along which it is glued, the cylinder is included in the cone through the attaching
map. -/
@[simp]
theorem incl_attachingMap (p : reducedSuspensionLocus X.carrier X.basepoint) :
    incl f (attachingMap f p) = line f p.val.swap := by
  obtain ⟨⟨x, t⟩, hp⟩ := p
  obtain rfl | rfl | rfl := mem_reducedSuspensionLocus.1 hp <;> simp

/-- A pair of maps on the cylinder and on `Y` that agree along the attaching map gives a
nullhomotopy. -/
private def nullhomotopyOfCocone
    (s : PushoutCocone (reducedSuspensionPair X.carrier X.basepoint).map
      (TopCat.ofHom (attachingMap f))) :
    (s.inr.hom.comp f.toContinuousMap).HomotopyRel (.const _ (s.inr Y.basepoint))
      {X.basepoint} :=
  have hs (p : reducedSuspensionLocus X.carrier X.basepoint) :
      s.inl p.val = s.inr (attachingMap f p) :=
    ConcreteCategory.congr_hom s.condition p
  { toContinuousMap := s.inl.hom.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left x := by
      simpa using hs ⟨(x, 0), by simp⟩
    map_one_left x := by
      simpa using hs ⟨(x, 1), by simp⟩
    prop' t x hx := by
      obtain rfl := mem_singleton_iff.1 hx
      simpa using hs ⟨(X.basepoint, t), by simp⟩ }

/-- **The reduced mapping cone is a pushout.** It is the space obtained by gluing the cylinder
`X × I` to `Y` along `TauCeti.BasedTopologicalSpace.reducedMappingCone.attachingMap`, with the cone
lines and the inclusion of `Y` as the maps into it. -/
theorem isPushout_attachingMap :
    IsPushout (reducedSuspensionPair X.carrier X.basepoint).map (TopCat.ofHom (attachingMap f))
      (TopCat.ofHom ((line f).comp ⟨Prod.swap, continuous_swap⟩))
      (TopCat.ofHom (incl f).toContinuousMap) := by
  refine ⟨⟨by ext p; exact (incl_attachingMap f p).symm⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ TopCat.ofHom (desc f (Z := ⟨s.pt, s.inr Y.basepoint⟩) ⟨s.inr.hom, rfl⟩
      (nullhomotopyOfCocone f s)).toContinuousMap) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m h₁ h₂ ↦ ?_⟩⟩
  · ext p
    exact desc_line f _ _ p.swap
  · ext y
    exact desc_incl f _ _ y
  · ext z
    induction z using ind f with
    | target y =>
      refine (ConcreteCategory.congr_hom h₂ y).trans (Eq.symm ?_)
      exact desc_incl f _ _ y
    | cone p =>
      refine (ConcreteCategory.congr_hom h₁ p.swap).trans (Eq.symm ?_)
      exact desc_line f _ _ p

/-- **The target is a closed subspace of the reduced mapping cone** of a based map out of a `T₁`
space. -/
theorem isClosedEmbedding_incl [T1Space X.carrier] : IsClosedEmbedding (incl f) :=
  TopCat.isClosedEmbedding_of_isPushout (isPushout_attachingMap f).flip
    isClosed_reducedSuspensionLocus.isClosedEmbedding_subtypeVal

end TauCeti.BasedTopologicalSpace.reducedMappingCone

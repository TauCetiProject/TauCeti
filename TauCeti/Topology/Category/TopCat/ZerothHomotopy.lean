/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.Topology.Homotopy.CompactApproximation
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Path components as a functor

The set of path components `ZerothHomotopy X` of a space is a functor of `X`
(`TauCeti.TopCat.zerothHomotopyFunctor`). It sees a space only through its points and paths, which
are maps of compact spaces, so it commutes with coherent approximations on compact sets: if a cocone
over a filtered diagram of spaces approximates its apex coherently on compact sets
(`CategoryTheory.Limits.Cocone.IsCoherentCompactApprox`), then the set of path components of the
apex is the colimit of the sets of path components of the spaces of the diagram
(`TauCeti.TopCat.isColimitMapCoconeZerothHomotopyFunctor`). No base point is chosen.

## Main declarations

* `TauCeti.TopCat.zerothHomotopyFunctor`: the functor `X ↦ ZerothHomotopy X`.
* `TauCeti.TopCat.isColimitMapCoconeZerothHomotopyFunctor`: it sends coherent approximations over
  filtered diagrams to colimit cocones.
-/

public section

open CategoryTheory Limits

universe w

namespace TauCeti.TopCat

/-- The functor sending a space to its set of path components. A continuous map `f` sends the path
component of `x` to that of `f x`. -/
-- Exposed so that the path component of a point is an element of the value of the functor.
@[expose, simps obj]
def zerothHomotopyFunctor : TopCat.{w} ⥤ Type w where
  obj X := ZerothHomotopy X
  map f := ↾ZerothHomotopy.lift (fun x ↦ .mk (f x)) fun _ _ γ ↦
    ZerothHomotopy.sound (γ.map f.hom.continuous)
  map_id X := by ext x; induction x; rfl
  map_comp f g := by ext x; induction x; rfl

/-- A continuous map `f` sends the path component of `x` to that of `f x`. -/
@[simp]
theorem zerothHomotopyFunctor_map_mk {X Y : TopCat.{w}} (f : X ⟶ Y) (x : X) :
    dsimp% zerothHomotopyFunctor.map f (.mk x) = ZerothHomotopy.mk (f x) := (rfl)

variable {J : Type*} [Category J] [IsFiltered J] {F : J ⥤ TopCat.{w}} {c : Cocone F}

/-- **Path components commute with coherent approximations.** If a cocone over a filtered diagram of
spaces approximates its apex coherently on compact sets, then the set of path components of the apex
is the colimit of the sets of path components of the spaces of the diagram. -/
noncomputable def isColimitMapCoconeZerothHomotopyFunctor (hc : c.IsCoherentCompactApprox) :
    IsColimit (zerothHomotopyFunctor.mapCocone c) := by
  have : Nonempty J := IsFiltered.nonempty
  -- By definition, `zerothHomotopyFunctor` sends the path component of a point to that of its image
  -- (`zerothHomotopyFunctor_map_mk`), so both conditions are about paths.
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) fun j x y hxy ↦ ?_
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨j, e, ⟨G⟩⟩ := hc.exists_ι_app_comp_homotopic {x} isCompact_singleton
    exact ⟨j, .mk (e ⟨x, rfl⟩), (ZerothHomotopy.sound (G.evalAt ⟨x, rfl⟩)).symm⟩
  · -- A path is a homotopy between maps of a point.
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y
    have hγ : Joined (c.ι.app j x) (c.ι.app j y) := ZerothHomotopy.mk_eq_mk_iff.1 hxy
    obtain ⟨k, f, ⟨H⟩⟩ := exists_map_comp_homotopic_map_comp (T := PUnit.{1})
      hc.exists_comp_ι_app_homotopic_map (ψ₀ := .const _ x) (ψ₁ := .const _ y)
      (ContinuousMap.homotopic_const_iff.2 hγ)
    exact ⟨k, f, ZerothHomotopy.sound (H.evalAt PUnit.unit)⟩

end TauCeti.TopCat

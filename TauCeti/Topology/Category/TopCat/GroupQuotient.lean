/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.CategoryTheory.Aut.CategoricalQuotient
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Category.TopCat.Limits.Basic
import TauCeti.CategoryTheory.Limits.Shapes.SingleObj

/-!
# Quotients of topological spaces by groups

Let a group `G` act on a topological space `T` by automorphisms, `σ : G →* Aut T`. This file
describes a categorical quotient `p : T ⟶ S` of the action in `TopCat`: it is a quotient map whose
fibres are the orbits of `G`, so `S` is the orbit space. The colimit property of `p` is a
hypothesis, so the results apply to every construction of the quotient.

## Main results

* `TopCat.isQuotientMap_of_isCategoricalQuotient`: `p` is a quotient map.
* `TopCat.apply_eq_apply_iff_of_isCategoricalQuotient`: the fibres of `p` are the orbits of `G`.
-/

public section

open CategoryTheory Limits Topology
open TauCeti.CategoryTheory

universe u w

namespace TopCat

/-- **The categorical quotient of a topological space by a group is a quotient map.** This also
holds for a monoid acting by automorphisms. -/
theorem isQuotientMap_of_isCategoricalQuotient {G : Type w} [Monoid G] {T S : TopCat.{u}}
    {σ : G →* Aut T} {p : T ⟶ S} (h : IsCategoricalQuotient σ p) : IsQuotientMap p := by
  have : Epi p := ⟨fun _ _ ↦ h.hom_ext⟩
  refine ⟨isCoinducing_iff.2 fun U ↦ ?_, (epi_iff_surjective p).1 this⟩
  exact (isOpen_iff_of_isColimit _ h.nonempty_isColimit.some U).trans
    ⟨fun hU ↦ hU (SingleObj.star G), fun hU _ ↦ hU⟩ |>.symm

/-- **The points of the categorical quotient are the orbits**: two points have the same image in
the quotient exactly when an element of the group carries one to the other. -/
theorem apply_eq_apply_iff_of_isCategoricalQuotient {G : Type w} [Group G] {T S : TopCat.{u}}
    {σ : G →* Aut T} {p : T ⟶ S} (h : IsCategoricalQuotient σ p) {x y : T} :
    p x = p y ↔ ∃ g, (σ g).asIso.hom x = y :=
  -- the action of `g` on the points of `T` is the map `(σ g).asIso.hom`, by definition
  eq_comm.trans <| ((SingleObj.Types.nonempty_isColimit_iff _).1
    ⟨isColimitOfPreserves (forget TopCat.{u}) h.nonempty_isColimit.some⟩).2 y x

end TopCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Topology.ContinuousMap.CodRestrict

/-!
# Functoriality of generalized loops

Mathlib defines the generalized loop space `Ω^ N X x`, the maps `I^N → X` sending the cube boundary
to `x`. This file supplies the map induced by a based continuous map: postcomposition sends
generalized loops based at `x` to generalized loops based at `y`; it respects identity and
composition, constant maps, homotopies relative to the cube boundary, and concatenation and
inversion in a cube direction. A generalized loop based at `x` with values in a set `s` containing
`x` is also a generalized loop in `s` (`GenLoop.codRestrict`), and a homotopy relative to the
boundary with values in `s` makes two such loops homotopic in `s`
(`GenLoop.homotopic_codRestrict`). The condition `x ∈ s` is a separate one: the cube boundary is
empty when `N` is.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace GenLoop

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

/-- A based continuous map sends generalized loops to generalized loops by postcomposition. -/
def map (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p.val, fun t ht => by simpa [hf] using congrArg f (_root_.GenLoop.boundary p t ht)⟩

@[simp]
theorem map_apply (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) (t : I^N) :
    map f hf p t = f (p t) := by
  rw [map]; rfl

/-- The underlying continuous map of `GenLoop.map f hf p` is the composite `f ∘ p`. -/
theorem coe_map (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    ((map f hf p : Ω^ N Y y) : C(I^N, Y)) = f.comp (p : C(I^N, X)) := by
  rw [map]

/-- Postcomposition `GenLoop.map f` is continuous for the compact-open topologies on spaces of
generalized loops. -/
theorem continuous_map (f : C(X, Y)) (hf : f x = y) :
    Continuous (map (N := N) f hf) := by
  refine Continuous.subtype_mk ?_ _
  exact (ContinuousMap.continuous_postcomp f).comp continuous_subtypeVal

@[simp]
theorem map_const (f : C(X, Y)) (hf : f x = y) :
    map f hf (_root_.GenLoop.const : Ω^ N X x) =
      (_root_.GenLoop.const : Ω^ N Y y) := by
  apply _root_.GenLoop.ext
  intro t
  simp [hf]

/-- Postcomposition by a constant map yields the constant generalized loop. -/
@[simp]
theorem map_continuousMap_const (c : Y) (hc : ContinuousMap.const X c x = y) (p : Ω^ N X x) :
    map (ContinuousMap.const X c) hc p = (_root_.GenLoop.const : Ω^ N Y y) := by
  apply _root_.GenLoop.ext
  intro t
  simpa using hc

@[simp]
theorem map_id (p : Ω^ N X x) :
    map (ContinuousMap.id X) rfl p = p := by
  apply _root_.GenLoop.ext
  intro t
  rfl

@[simp]
theorem map_comp (g : C(Y, Z)) (hg : g y = z) (f : C(X, Y)) (hf : f x = y) (p : Ω^ N X x) :
    map g hg (map f hf p) = map (g.comp f) (by simp [hf, hg]) p := by
  apply _root_.GenLoop.ext
  intro t
  rfl

/-- Postcomposition preserves homotopy relative to the cube boundary. -/
theorem map_homotopic {f g : Ω^ N X x} (h : _root_.GenLoop.Homotopic f g)
    (F : C(X, Y)) (hF : F x = y) :
    _root_.GenLoop.Homotopic (map F hF f) (map F hF g) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h F

/-- A generalized loop based at `x` with values in a set `s` containing `x`, read as a generalized
loop in `s` based at `x`. -/
def codRestrict {s : Set X} (hx : x ∈ s) (p : Ω^ N X x) (hp : ∀ t, p t ∈ s) :
    Ω^ N s ⟨x, hx⟩ :=
  ⟨p.val.codRestrict s hp,
    fun t ht ↦ Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ t).trans (p.property t ht))⟩

@[simp]
theorem coe_codRestrict_apply {s : Set X} (hx : x ∈ s) (p : Ω^ N X x) (hp : ∀ t, p t ∈ s)
    (t : I^N) : (codRestrict hx p hp t : X) = p t :=
  ContinuousMap.coe_codRestrict_apply _ _ _ t

/-- Reading a generalized loop in `s` back in the ambient space gives the loop itself. -/
@[simp]
theorem map_subtypeVal_codRestrict {s : Set X} (hx : x ∈ s) (p : Ω^ N X x) (hp : ∀ t, p t ∈ s) :
    map (ContinuousMap.subtypeVal s) rfl (codRestrict hx p hp) = p :=
  _root_.GenLoop.ext _ _ fun t ↦ (map_apply _ _ _ t).trans (coe_codRestrict_apply hx p hp t)

/-- Reading a generalized loop in `s` through a map `r : s → t` over `g` is reading its image under
`g` in `t`. -/
theorem map_codRestrict {s : Set X} {t : Set Y} (g : C(X, Y)) (r : C(s, t))
    (hr : ∀ w, (r w : Y) = g w) (hx : x ∈ s) (p : Ω^ N X x) (hp : ∀ u, p u ∈ s) :
    map r rfl (codRestrict hx p hp) =
      codRestrict (r ⟨x, hx⟩).property (map g (hr ⟨x, hx⟩).symm p)
        fun u ↦ by simpa [hr] using (r ⟨p u, hp u⟩).property :=
  _root_.GenLoop.ext _ _ fun u ↦ Subtype.ext (by
    rw [map_apply, hr, coe_codRestrict_apply, coe_codRestrict_apply, map_apply])

/-- Generalized loops based at `x` that are homotopic relative to the cube boundary through a
homotopy with values in a set `s` containing `x` are homotopic in `s`. -/
theorem homotopic_codRestrict {s : Set X} (hx : x ∈ s) {p p' : Ω^ N X x}
    (Φ : p.val.HomotopyRel p'.val (Cube.boundary N)) (hΦ : ∀ w, Φ w ∈ s) (hp : ∀ t, p t ∈ s)
    (hp' : ∀ t, p' t ∈ s) :
    _root_.GenLoop.Homotopic (codRestrict hx p hp) (codRestrict hx p' hp') :=
  ⟨{ toFun := fun w ↦ ⟨Φ w, hΦ w⟩
     continuous_toFun := (map_continuous Φ).subtype_mk _
     map_zero_left := fun t ↦ Subtype.ext ((Φ.apply_zero t).trans
       (coe_codRestrict_apply hx p hp t).symm)
     map_one_left := fun t ↦ Subtype.ext ((Φ.apply_one t).trans
       (coe_codRestrict_apply hx p' hp' t).symm)
     prop' := fun u t ht ↦ Subtype.ext ((Φ.eq_fst u ht).trans
       (coe_codRestrict_apply hx p hp t).symm) }⟩

variable [DecidableEq N]

@[simp]
theorem map_transAt (F : C(X, Y)) (hF : F x = y) (i : N) (p q : Ω^ N X x) :
    map F hF (_root_.GenLoop.transAt i p q) =
      _root_.GenLoop.transAt i (map F hF p) (map F hF q) := by
  apply _root_.GenLoop.ext
  intro t
  simp only [map_apply, _root_.GenLoop.transAt, _root_.GenLoop.coe_copy]
  split_ifs <;> rfl

@[simp]
theorem map_symmAt (F : C(X, Y)) (hF : F x = y) (i : N) (p : Ω^ N X x) :
    map F hF (_root_.GenLoop.symmAt i p) =
      _root_.GenLoop.symmAt i (map F hF p) := by
  apply _root_.GenLoop.ext
  intro t
  simp only [map_apply, _root_.GenLoop.symmAt, _root_.GenLoop.coe_copy]

end GenLoop

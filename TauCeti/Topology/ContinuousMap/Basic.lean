/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Basic facts about continuous maps

For a nontrivial space `Y`, the space `C(X, Y)` of continuous maps is a subsingleton exactly when
`X` is empty (`TauCeti.subsingleton_continuousMap_iff_isEmpty`). In particular, for a nontrivial
topological ring `R`, the ring `C(X, R)` is the zero ring exactly when `X` is empty.

The iterates `φ^[n]` of a continuous self-map `φ`, as continuous maps, compose by adding the
numbers of iterations (`ContinuousMap.mk_iterate_comp_mk_iterate`).

The inclusion `s → t` of subsets, as a continuous map, takes only `a` to `a`
(`ContinuousMap.preimage_inclusion_singleton`), and the exchange of the factors of a product takes
only `(x, y)` to `(y, x)` (`ContinuousMap.preimage_prodSwap_singleton`): this is the hypothesis
under which they induce maps of local homology at a point.

The projections of `X × Y`, as continuous maps, are maps of pairs from `(X × Y, s × Y)` to `(X, s)`
(`ContinuousMap.mapsTo_fst_preimage`) and from `(X × Y, X × t)` to `(Y, t)`
(`ContinuousMap.mapsTo_snd_preimage`).

Commutative squares of continuous maps paste to commutative rectangles, side by side
(`ContinuousMap.comp_eq_comp_horiz`) and on top of each other (`ContinuousMap.comp_eq_comp_vert`).
-/

public section

namespace TauCeti

/-- For a nontrivial space `Y`, the continuous maps `X → Y` form a subsingleton exactly when `X` is
empty. -/
@[simp]
theorem subsingleton_continuousMap_iff_isEmpty {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nontrivial Y] : Subsingleton C(X, Y) ↔ IsEmpty X :=
  ⟨fun _ ↦ not_nonempty_iff.1 fun _ ↦ not_nontrivial C(X, Y) inferInstance,
    fun _ ↦ inferInstance⟩

end TauCeti

namespace ContinuousMap

/-- The composite of the iterates `φ^[m]` and `φ^[n]` of a continuous self-map `φ`, as continuous
maps, is the iterate `φ^[m + n]`. -/
theorem mk_iterate_comp_mk_iterate {X : Type*} [TopologicalSpace X] (φ : C(X, X)) (m n : ℕ) :
    (⟨φ^[m], φ.continuous.iterate m⟩ : C(X, X)).comp ⟨φ^[n], φ.continuous.iterate n⟩ =
      ⟨φ^[m + n], φ.continuous.iterate (m + n)⟩ :=
  ext fun z ↦ (Function.iterate_add_apply φ m n z).symm

/-- The inclusion `s → t` of subsets, as a continuous map, takes only `a` to `a`. -/
theorem preimage_inclusion_singleton {X : Type*} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t)
    (a : s) : inclusion h ⁻¹' {Set.inclusion h a} = {a} :=
  Set.ext fun _ ↦ (Set.inclusion_injective h).eq_iff

/-- The exchange `(x, y) ↦ (y, x)` of the factors takes only `(x, y)` to `(y, x)`. -/
theorem preimage_prodSwap_singleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : (prodSwap : C(X × Y, Y × X)) ⁻¹' {(y, x)} = {(x, y)} :=
  Set.ext fun _ ↦ Prod.swap_injective.eq_iff (b := (x, y))

/-- The first projection, as a continuous map, sends the preimage of `s` under `Prod.fst` to `s`. -/
theorem mapsTo_fst_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) :
    Set.MapsTo (fst : C(X × Y, X)) (Prod.fst ⁻¹' s) s :=
  fun _ h ↦ h

/-- The second projection, as a continuous map, sends the preimage of `t` under `Prod.snd` to
`t`. -/
theorem mapsTo_snd_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (t : Set Y) :
    Set.MapsTo (snd : C(X × Y, Y)) (Prod.snd ⁻¹' t) t :=
  fun _ h ↦ h

/-! ### Pasting commutative squares -/

section Horiz

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {α' : C(E'', E')} {α : C(E', E)} {p'' : C(E'', B'')} {p' : C(E', B')} {p : C(E, B)}
  {h' : C(B'', B')} {h : C(B', B)}

/-- Two strictly commutative squares side by side paste to a strictly commutative rectangle. -/
theorem comp_eq_comp_horiz (hL : p'.comp α' = h'.comp p'') (hR : p.comp α = h.comp p') :
    p.comp (α.comp α') = (h.comp h').comp p'' := by
  rw [← comp_assoc, hR, comp_assoc, hL, comp_assoc]

end Horiz

section Vert

variable {E E' B B' C C' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] [TopologicalSpace C']
  {α : C(E', E)} {p' : C(E', B')} {p : C(E, B)} {h : C(B', B)} {q' : C(B', C')} {q : C(B, C)}
  {k : C(C', C)}

/-- Two strictly commutative squares on top of each other paste to a strictly commutative
rectangle. -/
theorem comp_eq_comp_vert (hT : p.comp α = h.comp p') (hS : q.comp h = k.comp q') :
    (q.comp p).comp α = k.comp (q'.comp p') := by
  rw [comp_assoc, hT, ← comp_assoc, hS, comp_assoc]

end Vert

end ContinuousMap

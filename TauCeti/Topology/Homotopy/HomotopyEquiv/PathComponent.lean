/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Topology.Homotopy.Path

/-!
# Homotopy equivalences restrict to path components

A homotopy equivalence `e : X ≃ₕ Y` sends each path component of `X` into a path component of `Y`,
and the homotopies `e.symm ∘ e ≃ id` and `e ∘ e.symm ≃ id` move every point along a path, so they
never leave its path component. Hence `e` restricts to a homotopy equivalence between the path
component of `a` and the path component of `e a`
(`ContinuousMap.HomotopyEquiv.pathComponent`). This is the homotopy form of
`Homeomorph.pathComponent`. It lets a homotopy equivalence of whole spaces, such as the comparison
of two models of a free loop space, be read one path component at a time.

## Main declarations

* `ContinuousMap.HomotopyEquiv.pathComponent`: a homotopy equivalence sending `a` to `b` restricts
  to a homotopy equivalence `pathComponent a ≃ₕ pathComponent b`.
-/

public section

open scoped ContinuousMap unitInterval

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A self-map of a path component that agrees with a map `f` homotopic to the identity is itself
homotopic to the identity: the track `t ↦ H (t, x)` of a homotopy `H : f ≃ id` starts at `f x` and
ends at `x`, so it stays in the path component of `x`. -/
private theorem homotopic_id_of_coe_apply {a : X} {f : C(X, X)}
    (hf : f.Homotopic (ContinuousMap.id X))
    (F : C(_root_.pathComponent a, _root_.pathComponent a)) (hF : ∀ x, (F x : X) = f x) :
    F.Homotopic (ContinuousMap.id _) := by
  obtain ⟨H⟩ := hf
  have hmem (p : I × _root_.pathComponent a) : H (p.1, p.2) ∈ _root_.pathComponent a :=
    (H.evalAt p.2).mem_pathComponent_of_mem
      (Joined.mem_pathComponent ⟨(H.evalAt p.2).symm⟩ p.2.property) p.1
  exact ⟨{ toFun p := ⟨H (p.1, p.2), hmem p⟩
           continuous_toFun := (H.continuous.comp
             (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
           map_zero_left x := Subtype.ext ((H.apply_zero x).trans (hF x).symm)
           map_one_left x := Subtype.ext (H.apply_one x) }⟩

/-- The homotopy inverse of `e` sends the path component of `e a` into the path component of `a`:
the homotopy `e.symm ∘ e ≃ id` joins `e.symm (e a)` to `a`. -/
private theorem symm_apply_mem_pathComponent (e : X ≃ₕ Y) {a : X} {b : Y} (h : e a = b) {y : Y}
    (hy : y ∈ _root_.pathComponent b) : e.symm y ∈ _root_.pathComponent a := by
  subst h
  rw [← pathComponent_congr (⟨(e.left_inv.some.evalAt a).symm⟩ : Joined a (e.symm (e a)))]
  exact e.symm.continuous.mapsTo_pathComponent _ hy

/-- **A homotopy equivalence restricts to path components.** If `e : X ≃ₕ Y` sends `a` to `b`,
then `e` and its homotopy inverse restrict to a homotopy equivalence between the path component
of `a` and the path component of `b`. -/
def HomotopyEquiv.pathComponent (e : X ≃ₕ Y) {a : X} {b : Y} (h : e a = b) :
    _root_.pathComponent a ≃ₕ _root_.pathComponent b where
  toFun := ⟨fun x ↦ ⟨e x, h ▸ e.continuous.mapsTo_pathComponent a x.property⟩,
    (e.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  invFun := ⟨fun y ↦ ⟨e.symm y, symm_apply_mem_pathComponent e h y.property⟩,
    (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  left_inv := homotopic_id_of_coe_apply e.left_inv _ fun _ ↦ (rfl)
  right_inv := homotopic_id_of_coe_apply e.right_inv _ fun _ ↦ (rfl)

/-- The restriction of `e` to path components is `e` on underlying points. -/
@[simp]
theorem HomotopyEquiv.coe_pathComponent_apply (e : X ≃ₕ Y) {a : X} {b : Y} (h : e a = b)
    (x : _root_.pathComponent a) : (e.pathComponent h x : Y) = e x :=
  (rfl)

/-- The homotopy inverse of the restriction of `e` to path components is the homotopy inverse of
`e` on underlying points. -/
@[simp]
theorem HomotopyEquiv.coe_pathComponent_symm_apply (e : X ≃ₕ Y) {a : X} {b : Y} (h : e a = b)
    (y : _root_.pathComponent b) : ((e.pathComponent h).symm y : X) = e.symm y :=
  (rfl)

end ContinuousMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Topology.Category.CompHaus.Limits
public import TauCeti.Geometry.Manifold.FiberProduct.Iterated.Basic

import TauCeti.AlgebraicTopology.CechNerve.Basic

/-!
# The Čech nerve of a map of compact Hausdorff spaces

The Čech nerve of a morphism `p : T ⟶ S` of compact Hausdorff spaces is given by wide pullbacks in
the category `CompHaus`. In degree `n` it is homeomorphic to the subspace
`TauCeti.IteratedFiberProduct p (n + 1)` of tuples in `Tⁿ⁺¹` whose entries have the same image in
`S` (`CompHaus.cechNerveHomeomorph`). The projections to `T` and `S` correspond to the entries of a
tuple and their common image (`CompHaus.cechNerveHomeomorph_val_apply`,
`CompHaus.baseProj_cechNerveHomeomorph`), and the face maps correspond to omitting an entry
(`CompHaus.cechNerveHomeomorph_δ`).
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace CompHaus

variable {T S : CompHaus.{u}} (p : T ⟶ S)

/-- The morphism from the space of tuples to the wide pullback, given by the coordinates. -/
private noncomputable def iteratedFiberProductLift (n : ℕ) :
    of (IteratedFiberProduct p (n + 1)) ⟶ (Arrow.mk p).cechNerve _⦋n⦌ :=
  WidePullback.lift
    (ConcreteCategory.ofHom (Y := S) ⟨IteratedFiberProduct.baseProj,
      IteratedFiberProduct.continuous_baseProj p.hom.hom.continuous n⟩)
    (fun i ↦ ConcreteCategory.ofHom (Y := T) ⟨IteratedFiberProduct.eval i,
      IteratedFiberProduct.continuous_eval i⟩)
    fun i ↦ by ext y; exact IteratedFiberProduct.map_eval_eq_baseProj y i

private theorem iteratedFiberProductLift_π {n : ℕ} (y : IteratedFiberProduct p (n + 1))
    (i : Fin (n + 1)) :
    WidePullback.π (fun _ : Fin (n + 1) ↦ p) i (iteratedFiberProductLift p n y) = y.val i := by
  rw [← IteratedFiberProduct.eval_apply, iteratedFiberProductLift, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (X := of (IteratedFiberProduct p (n + 1)))
    (WidePullback.lift_π (fun _ : Fin (n + 1) ↦ p) _ _ _ i) y

/-- The morphism from the wide pullback to the space of tuples, given by the projections. -/
private noncomputable def cechNerveCoordinates (n : ℕ) :
    (Arrow.mk p).cechNerve _⦋n⦌ ⟶ of (IteratedFiberProduct p (n + 1)) :=
  ConcreteCategory.ofHom (Y := of (IteratedFiberProduct p (n + 1)))
    ⟨fun x ↦ ⟨fun i ↦ WidePullback.π (fun _ : Fin (n + 1) ↦ p) i x, fun i j ↦ by
      simp only [← ConcreteCategory.comp_apply, WidePullback.π_arrow]⟩, by fun_prop⟩

private theorem cechNerveCoordinates_comp_lift (n : ℕ) :
    cechNerveCoordinates p n ≫ iteratedFiberProductLift p n = 𝟙 _ := by
  have h (i : Fin (n + 1)) : (cechNerveCoordinates p n ≫ iteratedFiberProductLift p n) ≫
      WidePullback.π (fun _ : Fin (n + 1) ↦ p) i = 𝟙 _ ≫ WidePullback.π (fun _ ↦ p) i := by
    ext x
    exact iteratedFiberProductLift_π p (cechNerveCoordinates p n x) i
  apply WidePullback.hom_ext
  · exact h
  · -- The projection to the base factors through the coordinate `0`.
    rw [← WidePullback.π_arrow (fun _ : Fin (n + 1) ↦ (Arrow.mk p).hom) 0, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ p) (h 0)

/-- The Čech nerve of a map `p : T ⟶ S` of compact Hausdorff spaces in degree `n` is the space of
`(n + 1)`-tuples of points of `T` with the same image in `S`. -/
noncomputable def cechNerveHomeomorph (n : ℕ) :
    (Arrow.mk p).cechNerve _⦋n⦌ ≃ₜ IteratedFiberProduct p (n + 1) where
  toFun := cechNerveCoordinates p n
  invFun := iteratedFiberProductLift p n
  left_inv x := ConcreteCategory.congr_hom (cechNerveCoordinates_comp_lift p n) x
  right_inv y := Subtype.ext <| funext fun i ↦ iteratedFiberProductLift_π p y i
  continuous_toFun := (cechNerveCoordinates p n).hom.hom.continuous
  continuous_invFun := (iteratedFiberProductLift p n).hom.hom.continuous

/-- The coordinates of `cechNerveHomeomorph p n x` are the projections of `x`. -/
theorem cechNerveHomeomorph_val_apply {n : ℕ} (x : (Arrow.mk p).cechNerve _⦋n⦌)
    (i : Fin (n + 1)) :
    (cechNerveHomeomorph p n x).val i = WidePullback.π (fun _ : Fin (n + 1) ↦ p) i x :=
  (rfl)

/-- The projections of the point of the Čech nerve given by a tuple `y` are the entries of `y`. -/
theorem π_cechNerveHomeomorph_symm {n : ℕ} (y : IteratedFiberProduct p (n + 1))
    (i : Fin (n + 1)) :
    WidePullback.π (fun _ : Fin (n + 1) ↦ p) i ((cechNerveHomeomorph p n).symm y) = y.val i :=
  iteratedFiberProductLift_π p y i

/-- `cechNerveHomeomorph` is compatible with the projections to `S`. -/
theorem baseProj_cechNerveHomeomorph {n : ℕ} (x : (Arrow.mk p).cechNerve _⦋n⦌) :
    IteratedFiberProduct.baseProj (cechNerveHomeomorph p n x) =
      WidePullback.base (fun _ : Fin (n + 1) ↦ p) x := by
  rw [IteratedFiberProduct.baseProj_eq_apply _ 0, cechNerveHomeomorph_val_apply]
  exact ConcreteCategory.congr_hom (WidePullback.π_arrow (fun _ : Fin (n + 1) ↦ p) 0) x

/-- The `i`-th face of the Čech nerve omits the `i`-th coordinate. -/
theorem cechNerveHomeomorph_δ {n : ℕ} (i : Fin (n + 2)) (x : (Arrow.mk p).cechNerve _⦋n + 1⦌) :
    cechNerveHomeomorph p n ((Arrow.mk p).cechNerve.δ i x) =
      IteratedFiberProduct.face i (cechNerveHomeomorph p (n + 1) x) :=
  Subtype.ext <| funext fun j ↦ by
    rw [IteratedFiberProduct.coe_face, Function.comp_apply, cechNerveHomeomorph_val_apply,
      cechNerveHomeomorph_val_apply]
    exact ConcreteCategory.congr_hom ((Arrow.mk p).cechNerve_δ_comp_π i j) x

/-- Omitting the `i`-th entry of a tuple is the `i`-th face of the Čech nerve. -/
theorem cechNerveHomeomorph_symm_face {n : ℕ} (i : Fin (n + 2))
    (y : IteratedFiberProduct p (n + 2)) :
    (cechNerveHomeomorph p n).symm (IteratedFiberProduct.face i y) =
      (Arrow.mk p).cechNerve.δ i ((cechNerveHomeomorph p (n + 1)).symm y) := by
  rw [Homeomorph.symm_apply_eq, cechNerveHomeomorph_δ, Homeomorph.apply_symm_apply]

end CompHaus

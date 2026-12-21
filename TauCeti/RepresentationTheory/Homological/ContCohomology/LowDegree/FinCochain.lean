/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Low-degree continuous cochains as functions of tuples

The explicit low-degree complex writes its cochains as plain functions of `n` group elements
carrying continuity as a predicate (`C1 G M` and `C2 G M`), while cochain complexes such as the
continuous inhomogeneous complex use continuous functions `C(Fin n → G, M)` of an `n`-tuple. This
file identifies the two in degrees `0`, `1` and `2` by the additive equivalences
`TauCeti.ContCohomology.finCochainEquiv0`, `finCochainEquiv1` and `finCochainEquiv2`, which read a
function of `n` group elements as a function of an `n`-tuple.
-/

public section

namespace TauCeti

namespace ContCohomology

variable (G : Type*) [TopologicalSpace G]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]


/-- Degree-zero cochains: an element `m` is the constant function on the one-point space `G⁰`. -/
def finCochainEquiv0 : M ≃+ C(Fin 0 → G, M) where
  toFun m := ContinuousMap.const _ m
  invFun f := f Fin.elim0
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    rw [ContinuousMap.const_apply, Subsingleton.elim g Fin.elim0]
  map_add' _ _ := (rfl)

/-- `finCochainEquiv0` sends `m` to the constant function with value `m`. -/
@[simp]
theorem finCochainEquiv0_apply (m : M) (g : Fin 0 → G) : finCochainEquiv0 G M m g = m := (rfl)

/-- The inverse of `finCochainEquiv0` evaluates at the empty tuple. -/
@[simp]
theorem finCochainEquiv0_symm_apply (f : C(Fin 0 → G, M)) :
    (finCochainEquiv0 G M).symm f = f Fin.elim0 := (rfl)

/-- Degree-one cochains: a continuous `c : G → M` is the continuous function `g ↦ c (g 0)` on
`G¹ = Fin 1 → G`. -/
def finCochainEquiv1 : C1 G M ≃+ C(Fin 1 → G, M) where
  toFun c := ⟨fun g ↦ c.val (g 0), (mem_C1_iff.mp c.property).comp (continuous_apply 0)⟩
  invFun f := ⟨fun g ↦ f fun _ ↦ g, mem_C1_iff.mpr (by fun_prop)⟩
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    exact congrArg f (funext fun i ↦ congrArg g (Subsingleton.elim 0 i))
  map_add' _ _ := (rfl)

/-- `finCochainEquiv1` sends `c` to `g ↦ c (g 0)`. -/
@[simp]
theorem finCochainEquiv1_apply (c : C1 G M) (g : Fin 1 → G) :
    finCochainEquiv1 G M c g = c.val (g 0) := (rfl)

/-- The inverse of `finCochainEquiv1` evaluates at constant `1`-tuples. -/
@[simp]
theorem finCochainEquiv1_symm_apply (f : C(Fin 1 → G, M)) (g : G) :
    ((finCochainEquiv1 G M).symm f).val g = f fun _ ↦ g := (rfl)

/-- Degree-two cochains: a continuous `c : G × G → M` is the continuous function
`g ↦ c (g 0, g 1)` on `G² = Fin 2 → G`. -/
def finCochainEquiv2 : C2 G M ≃+ C(Fin 2 → G, M) where
  toFun c := ⟨fun g ↦ c.val (g 0, g 1),
    (mem_C2_iff.mp c.property).comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  invFun f := ⟨fun p ↦ f ![p.1, p.2], mem_C2_iff.mpr (by fun_prop)⟩
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    exact congrArg f (by ext i; fin_cases i <;> rfl)
  map_add' _ _ := (rfl)

/-- `finCochainEquiv2` sends `c` to `g ↦ c (g 0, g 1)`. -/
@[simp]
theorem finCochainEquiv2_apply (c : C2 G M) (g : Fin 2 → G) :
    finCochainEquiv2 G M c g = c.val (g 0, g 1) := (rfl)

/-- The inverse of `finCochainEquiv2` evaluates at the pair `![g, h]`. -/
@[simp]
theorem finCochainEquiv2_symm_apply (f : C(Fin 2 → G, M)) (p : G × G) :
    ((finCochainEquiv2 G M).symm f).val p = f ![p.1, p.2] := (rfl)

end ContCohomology

end TauCeti

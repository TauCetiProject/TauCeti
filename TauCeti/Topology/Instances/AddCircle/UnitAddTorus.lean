/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The quotient map from `d → ℝ` onto the unit torus

The unit torus `UnitAddTorus d = (ℝ / ℤ)^d` is the image of `d → ℝ` under the map
`x ↦ fun i ↦ (x i : UnitAddCircle)` reducing each coordinate modulo one. This file records that
this map is a surjective open quotient map whose fibres are the cosets of the integer vectors, so
that functions on the torus are the same as `ℤ^d`-periodic functions on `d → ℝ`, and continuous
functions on the torus are the same as continuous `ℤ^d`-periodic functions on `d → ℝ`. For the
two-dimensional torus it also records the same map read on pairs, `(u, v) ↦ ([u], [v])` from
`ℝ × ℝ`, which is how curves and regions drawn in the plane are carried to the torus.

## Main definitions

* `TauCeti.UnitAddTorus.ofProd`: the point `([u], [v])` of the two-dimensional torus.

## Main results

* `TauCeti.UnitAddTorus.surjective_coe`: every point of the torus comes from a point of `d → ℝ`.
* `TauCeti.UnitAddTorus.isOpenQuotientMap_coe`: the map `d → ℝ → UnitAddTorus d` is an open
  quotient map.
* `TauCeti.UnitAddTorus.coe_eq_coe_iff`: two points have the same image exactly when they differ by
  an integer vector.
* `TauCeti.UnitAddTorus.coe_add_single`: translating by a coordinate vector does not move a point
  of the torus.
* `TauCeti.UnitAddTorus.periodic_comp_coe`: the lift of a function on the torus is `ℤ^d`-periodic.
* `TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq`: a continuous `ℤ^d`-periodic function on
  `d → ℝ` descends to a continuous function on the torus.
* `TauCeti.UnitAddTorus.ofProd_add`, `TauCeti.UnitAddTorus.ofProd_add_intCast`: the map
  `ℝ × ℝ → UnitAddTorus (Fin 2)` is additive, and translating by a pair of integers does not move
  a point.
* `TauCeti.UnitAddTorus.isOpenMap_ofProd`, `TauCeti.UnitAddTorus.surjOn_ofProd_Ico_prod_Ico`: the
  map `ℝ × ℝ → UnitAddTorus (Fin 2)` is open, and every point has a lift in `[0, 1) × [0, 1)`.
* `TauCeti.UnitAddTorus.injOn_ofProd_Ico_prod_Ico`: the map `ℝ × ℝ → UnitAddTorus (Fin 2)` is
  injective on every product of two half-open intervals of length one.
-/

public section

namespace TauCeti.UnitAddTorus

variable {d : Type*}

/-- Every point of the torus is the image of a point of `d → ℝ`. -/
theorem surjective_coe :
    Function.Surjective fun x : d → ℝ ↦ fun i ↦ (x i : UnitAddCircle) := fun z ↦
  ⟨fun i ↦ (z i).out, by ext i; simp⟩

/-- Reducing each coordinate modulo one is an open quotient map from `d → ℝ` onto the torus. -/
theorem isOpenQuotientMap_coe :
    IsOpenQuotientMap fun x : d → ℝ ↦ fun i ↦ (x i : UnitAddCircle) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- A function on the torus is continuous exactly when its lift to `d → ℝ` is continuous. -/
theorem continuous_comp_coe_iff {X : Type*} [TopologicalSpace X] {f : UnitAddTorus d → X} :
    Continuous (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) ↔ Continuous f :=
  isOpenQuotientMap_coe.isQuotientMap.continuous_iff.symm

/-- Two points of `d → ℝ` have the same image on the torus exactly when they differ by an integer
vector. -/
theorem coe_eq_coe_iff {x y : d → ℝ} :
    ((fun i ↦ (x i : UnitAddCircle)) : UnitAddTorus d) = (fun i ↦ (y i : UnitAddCircle)) ↔
      ∃ m : d → ℤ, y = x + fun i ↦ (m i : ℝ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · choose m hm using fun i ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congr_fun h i).symm)
    refine ⟨m, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply]
    have := hm i
    simp only [zsmul_eq_mul, mul_one] at this
    linarith
  · rintro ⟨m, rfl⟩
    ext i
    simp

/-- Translating a point of `d → ℝ` by a coordinate vector does not move its image on the torus. -/
theorem coe_add_single [DecidableEq d] (x : d → ℝ) (i : d) :
    ((fun j ↦ ((x + Pi.single i 1 : d → ℝ) j : UnitAddCircle)) : UnitAddTorus d) =
      fun j ↦ (x j : UnitAddCircle) :=
  (coe_eq_coe_iff.2 ⟨Pi.single i 1, funext fun j ↦ by
    by_cases h : j = i <;> simp [Pi.single_apply, h]⟩).symm

/-- The lift `x ↦ f (fun i ↦ (x i : UnitAddCircle))` of a function on the torus is periodic with
every integer vector as a period. -/
theorem periodic_comp_coe {X : Type*} (f : UnitAddTorus d → X) (m : d → ℤ) :
    Function.Periodic (fun x : d → ℝ ↦ f fun i ↦ (x i : UnitAddCircle)) fun i ↦ (m i : ℝ) :=
  fun _ ↦ congrArg f (coe_eq_coe_iff.2 ⟨m, rfl⟩).symm

/-- A continuous function on `d → ℝ` with every integer vector as a period descends to a
continuous function on the torus. -/
theorem exists_continuous_comp_coe_eq {X : Type*} [TopologicalSpace X] {G : (d → ℝ) → X}
    (hG : Continuous G) (hper : ∀ m : d → ℤ, Function.Periodic G fun i ↦ (m i : ℝ)) :
    ∃ g : UnitAddTorus d → X, Continuous g ∧ ∀ x, g (fun i ↦ (x i : UnitAddCircle)) = G x := by
  have hq := (isOpenQuotientMap_coe (d := d)).isQuotientMap
  have hfac : Function.FactorsThrough G fun x : d → ℝ ↦ fun i ↦ (x i : UnitAddCircle) :=
    fun x y h ↦ by
      obtain ⟨m, rfl⟩ := coe_eq_coe_iff.1 h
      exact (hper m x).symm
  refine ⟨hq.lift (f := ⟨_, hq.continuous⟩) ⟨G, hG⟩ hfac, ContinuousMap.continuous _,
    fun x ↦ ?_⟩
  exact DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) ⟨G, hG⟩ hfac) x

/-! ### The two-dimensional torus as a quotient of `ℝ × ℝ` -/

/-- The point `([u], [v])` of the two-dimensional torus `(ℝ / ℤ)²`, for `(u, v) ∈ ℝ × ℝ`: the
quotient map reducing both coordinates modulo one, read on pairs. -/
def ofProd (q : ℝ × ℝ) : UnitAddTorus (Fin 2) :=
  ![(q.1 : UnitAddCircle), (q.2 : UnitAddCircle)]

/-- The point `TauCeti.UnitAddTorus.ofProd q` of the torus is `([q.1], [q.2])`. -/
theorem ofProd_def (q : ℝ × ℝ) : ofProd q = ![(q.1 : UnitAddCircle), (q.2 : UnitAddCircle)] :=
  (rfl)

@[simp]
theorem ofProd_apply_zero (q : ℝ × ℝ) : ofProd q 0 = q.1 :=
  (rfl)

@[simp]
theorem ofProd_apply_one (q : ℝ × ℝ) : ofProd q 1 = q.2 :=
  (rfl)

/-- Two pairs have the same image on the torus exactly when both coordinates agree modulo one. -/
theorem ofProd_eq_ofProd_iff {p q : ℝ × ℝ} :
    ofProd p = ofProd q ↔ (p.1 : UnitAddCircle) = q.1 ∧ (p.2 : UnitAddCircle) = q.2 := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  ext i
  fin_cases i
  exacts [h₀, h₁]

/-- The map `(u, v) ↦ ([u], [v])` is additive. -/
theorem ofProd_add (p q : ℝ × ℝ) : ofProd (p + q) = ofProd p + ofProd q := by
  ext i
  fin_cases i <;> simp [ofProd_def]

/-- Translating a pair by a pair of integers does not move its image on the torus. -/
theorem ofProd_add_intCast (p : ℝ × ℝ) (m n : ℤ) : ofProd (p + ((m : ℝ), (n : ℝ))) = ofProd p := by
  rw [ofProd_add, add_eq_left]
  ext i
  fin_cases i <;> simp

/-- Translating the first coordinate by one does not move the point `([u], [v])`. -/
theorem ofProd_mk_add_one_left (u v : ℝ) : ofProd (u + 1, v) = ofProd (u, v) := by
  simpa using ofProd_add_intCast (u, v) 1 0

/-- Translating the second coordinate by one does not move the point `([u], [v])`. -/
theorem ofProd_mk_add_one_right (u v : ℝ) : ofProd (u, v + 1) = ofProd (u, v) := by
  simpa using ofProd_add_intCast (u, v) 0 1

/-- The map `(u, v) ↦ ([u], [v])` from `ℝ × ℝ` to the torus is continuous. -/
@[fun_prop]
theorem continuous_ofProd : Continuous ofProd := by
  unfold ofProd
  fun_prop

/-- The map `(u, v) ↦ ([u], [v])` from `ℝ × ℝ` to the torus is open. -/
theorem isOpenMap_ofProd : IsOpenMap ofProd := by
  have h : ofProd = (fun v : Fin 2 → ℝ ↦ fun i ↦ (v i : UnitAddCircle)) ∘
      (Homeomorph.finTwoArrow (X := ℝ)).symm := by
    ext q i
    fin_cases i <;> simp [Homeomorph.finTwoArrow_symm_apply]
  rw [h]
  exact isOpenQuotientMap_coe.isOpenMap.comp (Homeomorph.isOpenMap _)

/-- Every point of the torus is `([u], [v])` for some `0 ≤ u < 1` and `0 ≤ v < 1`. -/
theorem surjOn_ofProd_Ico_prod_Ico :
    Set.SurjOn ofProd (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) Set.univ := fun p _ ↦ by
  obtain ⟨u, hu, hu'⟩ := AddCircle.eq_coe_Ico (p 0)
  obtain ⟨v, hv, hv'⟩ := AddCircle.eq_coe_Ico (p 1)
  refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
  ext i
  fin_cases i
  exacts [hu', hv']

/-- The map `(u, v) ↦ ([u], [v])` is injective on every product of two half-open intervals of
length one. -/
theorem injOn_ofProd_Ico_prod_Ico (a b : ℝ) :
    Set.InjOn ofProd (Set.Ico a (a + 1) ×ˢ Set.Ico b (b + 1)) := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩ h
  obtain ⟨h₀, h₁⟩ := ofProd_eq_ofProd_iff.1 h
  exact Prod.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hu hu').1 h₀)
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico hv hv').1 h₁)

end TauCeti.UnitAddTorus

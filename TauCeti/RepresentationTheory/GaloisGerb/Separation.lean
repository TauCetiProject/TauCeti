/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Separation of free weights by characters

For a free abelian group, characters with values in a group of exponent zero
separate points. In particular, points of the diagonalizable group over an
infinite field distinguish its weights.
-/

public section

namespace Multiplicative

variable {X G : Type*} [AddCommGroup X] [Module.Free ℤ X] [Group G]

/-- A nonzero difference of basis coordinates can be detected by a power of
some element of the target group. No finite rank assumption is needed. -/
theorem injective_eval_of_exponent_eq_zero (hG : Monoid.exponent G = 0) :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* G ↦ d (ofAdd x)) := by
  intro x y h
  let b := Module.Free.chooseBasis ℤ X
  apply b.repr.injective
  ext i
  have hd : (Monoid.exponent G : ℤ) ∣ b.repr x i - b.repr y i := by
    apply Group.exponent_dvd_sub_iff_zpow_eq_zpow.mpr
    intro g
    let d : Multiplicative X →* G :=
      { toFun := fun v ↦ g ^ (b.repr v.toAdd i)
        map_one' := by simp
        map_mul' := by intro v w; simp [zpow_add] }
    exact congrFun h d
  simpa [hG, sub_eq_zero] using hd

/-- Over an infinite field the points of the diagonalizable group of a free
abelian group distinguish weights, even after coercion to field elements. -/
theorem injective_eval_units {K : Type*} [Field K] [Infinite K] :
    Function.Injective (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦ (d (ofAdd x) : K)) := by
  have hK : Monoid.exponent Kˣ = 0 := by
    by_contra hn
    let : NeZero (Monoid.exponent Kˣ) := ⟨hn⟩
    let f : Kˣ → rootsOfUnity (Monoid.exponent Kˣ) K :=
      fun u ↦ ⟨u, mem_rootsOfUnity _ _ |>.mpr (Monoid.pow_exponent_eq_one u)⟩
    have hf : Function.Injective f := fun _ _ h ↦ congrArg Subtype.val h
    have hu : Infinite {x : K // x ≠ 0} :=
      Set.infinite_coe_iff.mpr (Set.finite_singleton (0 : K)).infinite_compl
    exact hu.not_finite
      (Finite.of_injective _ (hf.comp (unitsEquivNeZero (G₀ := K)).symm.injective))
  intro x y h
  apply injective_eval_of_exponent_eq_zero (X := X) hK
  exact funext fun d ↦ Units.ext (congrFun h d)

end Multiplicative

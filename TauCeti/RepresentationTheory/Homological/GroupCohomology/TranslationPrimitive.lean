/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Int.Init

/-!
# A primitive for a translation difference

Given an integer coordinate incremented by a translation, integrate a
function from the zero slice in each orbit. The primitive preserves
invariance under commuting translations fixing the coordinate.
-/

public section

namespace TauCeti

variable {G M : Type*} [Group G] [AddCommGroup M]

private def discreteIntegral (f : ℤ → M) (z : ℤ) : M :=
  Int.inductionOn' (motive := fun _ ↦ M) z 0 0
    (fun k _ y ↦ y + f k) (fun k _ y ↦ y - f (k - 1))

private theorem discreteIntegral_step (f : ℤ → M) (z : ℤ) :
    discreteIntegral f (z + 1) - discreteIntegral f z = f z := by
  by_cases h : 0 ≤ z
  · unfold discreteIntegral
    rw [Int.inductionOn'_add_one h, add_sub_cancel_left]
  · have e : discreteIntegral f z = discreteIntegral f (z + 1) - f z := by
      have h' : z + 1 ≤ 0 := by omega
      have e : discreteIntegral f (z + 1 - 1) =
          discreteIntegral f (z + 1) - f (z + 1 - 1) := by
        unfold discreteIntegral
        rw [Int.inductionOn'_sub_one h']
      simpa using e
    rw [e, sub_sub_cancel]

variable (u : G) (c : G → ℤ) (f : G → M)

/-- The primitive along right translation by u, normalized on the zero slice of c. -/
def translationPrimitive (g : G) : M :=
  discreteIntegral (fun k ↦ f (g * u ^ (k - c g))) (c g)

theorem translationPrimitive_sub (hc : ∀ g, c (g * u) = c g + 1) (g : G) :
    translationPrimitive u c f (g * u) - translationPrimitive u c f g = f g := by
  have e (k : ℤ) : g * u * u ^ (k - (c g + 1)) = g * u ^ (k - c g) := by
    rw [mul_assoc, ← zpow_one_add, show 1 + (k - (c g + 1)) = k - c g by omega]
  simp only [translationPrimitive, hc, e, discreteIntegral_step, sub_self, zpow_zero, mul_one]

theorem translationPrimitive_invariant {v : G} (h : Commute v u)
    (hc : ∀ g, c (g * v) = c g) (hf : ∀ g, f (g * v) = f g) (g : G) :
    translationPrimitive u c f (g * v) = translationPrimitive u c f g := by
  have e (k : ℤ) : f (g * v * u ^ k) = f (g * u ^ k) := by
    rw [mul_assoc, (h.zpow_right k).eq, ← mul_assoc, hf]
  simp only [translationPrimitive, hc, e]

end TauCeti

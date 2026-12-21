/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Bisection.Path
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
import TauCeti.Data.Sigma.Basic

/-!
# Bisections of the truncated loop

Over a nontrivial commutative semiring, either choice of relative signs gives a
compatible bisection at truncation length two. From length three on, the square
survives, so a compatible bisection must have equal signs. In this case even the
path at the truncation length is good, although its class vanishes.
-/

public section

namespace TauCeti.PathAlgebra.Bisection

open TauCeti.Quiver (OneLoop)
open TauCeti.Quiver.OneLoop (loop)

/-- Give the two ends of the loop arbitrary signs. -/
def oneLoop (x y : Bool) : Bisection OneLoop where
  sourceSign _ := x
  targetSign _ := y
  source_injective _ := Function.injective_of_subsingleton _
  target_injective _ := Function.injective_of_subsingleton _

@[simp]
theorem oneLoop_sourceSign (x y : Bool) {i j : OneLoop} (a : i ⟶ j) :
    (oneLoop x y).sourceSign a = x := (rfl)

@[simp]
theorem oneLoop_targetSign (x y : Bool) {i j : OneLoop} (a : i ⟶ j) :
    (oneLoop x y).targetSign a = y := (rfl)

/-- Every bisection of the one-loop quiver is determined by its values on the loop. -/
@[simp]
theorem oneLoop_eq (s : Bisection OneLoop) :
    oneLoop (s.sourceSign loop) (s.targetSign loop) = s := by
  ext i j a <;> cases i <;> cases j <;> rw [Subsingleton.elim a loop] <;> rfl

/-- With equal signs every power of the loop is good. -/
@[simp]
theorem isGood_oneLoop (x : Bool) {i j : OneLoop} (p : _root_.Quiver.Path i j) :
    (oneLoop x x).IsGood p := by
  apply (isGood_iff _ _).mpr
  refine ⟨x, x, ?_⟩
  induction p with
  | nil => simp
  | cons p a ih => simp [ih]

/-- With distinct end signs a bisection is compatible exactly when the square vanishes. -/
@[simp]
theorem compatible_oneLoop_iff {k : Type*} [Semiring k]
    (I : Ideal (pathAlgebra k OneLoop)) (x y : Bool) :
    (oneLoop x y).Compatible I ↔ x = y ∨ ofArrow loop * ofArrow loop ∈ I := by
  rw [compatible_def]
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun hne => h loop loop (by simpa using hne)
  · intro h i j l a b hne
    cases i
    cases j
    cases l
    rw [Subsingleton.elim a loop, Subsingleton.elim b loop]
    exact h.resolve_left (by simpa using hne)

/-- Classification of compatible signs for the truncation at length `n`. -/
@[simp high]
theorem compatible_oneLoop_arrowIdeal_pow_iff {k : Type*} [CommSemiring k] [Nontrivial k]
    (x y : Bool) (n : ℕ) :
    (oneLoop x y).Compatible (arrowIdeal k OneLoop ^ n) ↔ x = y ∨ n ≤ 2 := by
  rw [compatible_oneLoop_iff, ofArrow_mul_ofArrow, ofPath_mem_arrowIdeal_pow_iff]
  rfl

/-- A compatible bisection can have good paths of arbitrary length killed by
additional relations. -/
theorem exists_goodPath_mem_oneLoop_arrowIdeal_pow (k : Type*) [CommSemiring k]
    (x : Bool) (n : ℕ) :
    (oneLoop x x).Compatible (arrowIdeal k OneLoop ^ n) ∧
      ∃ p : Quiver.TotalPath OneLoop, p.2.2.length = n ∧ (oneLoop x x).IsGood p.2.2 ∧
        (ofPath p : pathAlgebra k OneLoop) ∈ arrowIdeal k OneLoop ^ n := by
  refine ⟨(compatible_oneLoop_iff _ _ _).mpr (.inl rfl),
    OneLoop.totalPathEquivNat.symm n, ?_, isGood_oneLoop _ _, ?_⟩
  · simp
  · exact mem_arrowIdeal_pow.mpr (ofPath_mem_pathSpan (by simp))

end TauCeti.PathAlgebra.Bisection

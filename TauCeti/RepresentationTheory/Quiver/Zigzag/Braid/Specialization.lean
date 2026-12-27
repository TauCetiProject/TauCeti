/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.IntegralReflection
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Braid.K0

/-!
# Specializing the zigzag braid action

Evaluate the Laurent coordinates of graded projective classes in the vertex basis.
For every braid this carries the action of the zigzag complexes to the deformed
reflection representation at the chosen unit. At minus one the integral coordinates
detect exactly the Coxeter image of the braid. This is a statement about evaluated
classes, with no assertion of faithfulness of the categorical action.

The grading and sign conventions are those of
`TauCeti.RepresentationTheory.Quiver.Zigzag.Braid.K0`, following Huerfano and Khovanov,
*A category for the adjoint representation*, §4.6, and Khovanov and Seidel,
*Quivers, Floer cohomology, and braid group actions*, §2e.
-/

public section

namespace TauCeti

open LaurentPolynomial

universe u w

variable (k : Type w) [Field k] {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

attribute [local instance] zigzagAlgebraIntegerGradedAlgebra

local notation "E" => gradedFiniteProjectiveModulesExactStructure (zigzagAlgebraIntegerGrade k G)
local notation "coords" => Module.Basis.equivFun (zigzagAlgebraGradedProjectiveClassBasis k G)

/-- Evaluation of the coordinates intertwines the action of every braid with the
reflection representation at the chosen parameter. -/
theorem eval₂_zigzagBraidK0Action {R : Type*} [CommRing R] (q : Rˣ)
    (b : ArtinGroup G.coxeterMatrix)
    (x : LaurentK0.{max u w} E) :
    eval₂ (Int.castRingHom R) q ∘ coords (zigzagBraidK0Action k G b x) =
      G.deformedReflectionRepresentation q b (eval₂ (Int.castRingHom R) q ∘ coords x) := by
  have hq : Units.map (eval₂ (Int.castRingHom R) q).toMonoidHom (isUnit_T 1).unit = q := by
    apply Units.ext
    simp [eval₂_T]
  rw [equivFun_zigzagBraidK0Action, SimpleGraph.map_deformedReflectionRepresentation, hq]

/-- Two braids have the same action on all integral vertex coordinates evaluated at
minus one exactly when they represent the same Coxeter group element. -/
theorem eval₂_neg_one_zigzagBraidK0Action_eq_iff {W : Type*} [Group W]
    (cs : CoxeterSystem G.coxeterMatrix W) (a b : ArtinGroup G.coxeterMatrix) :
    (∀ x : LaurentK0.{max u w} E,
      eval₂ (Int.castRingHom ℤ) (-1) ∘ coords (zigzagBraidK0Action k G a x) =
        eval₂ (Int.castRingHom ℤ) (-1) ∘ coords (zigzagBraidK0Action k G b x)) ↔
      ArtinGroup.toCoxeterGroup cs a = ArtinGroup.toCoxeterGroup cs b := by
  simp only [eval₂_zigzagBraidK0Action, ← G.deformedReflectionRepresentation_neg_one_eq_iff cs]
  constructor
  · intro h
    apply LinearEquiv.ext
    intro y
    have hy : eval₂ (Int.castRingHom ℤ) (-1) ∘ coords ((coords).symm (C ∘ y)) = y := by
      funext i
      rw [LinearEquiv.apply_symm_apply, Function.comp_apply, Function.comp_apply, eval₂_C]
      simp
    simpa only [hy] using h ((coords).symm (C ∘ y))
  · intro h x
    rw [h]

end TauCeti

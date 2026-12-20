/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.Syzygy

/-!
# The quadratic syzygy strand in degree-two Yoneda classes

The degree-two strand of the second syzygy comes from the actual balanced multiplication
kernel. Maps from the second syzygy to a module concentrated in degree two are determined
by their values on these relations: the other homogeneous components map to zero.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace TauCeti.InternalGrading

open scoped DegreeZeroRight

open GradedModuleCat

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
  firstLetterRightModule firstLetterRightTower

local notation "L" => G.firstSyzygySequence.X₁
local notation "R₂" => LinearMap.ker (G.firstLetterMul 1)

/-- An actual relation defines a cycle in the induced right presentation. -/
def quadraticSyzygy (r : R₂) : L :=
  ⟨RightInduced.inclusion G (G.piece 1) 1 r.val,
    (G.rightInducedInclusion_mem_ker_firstPresentationMap_iff 1 r.val).2 r.prop⟩

/-- Including a quadratic syzygy forgets only the proof of its relation. -/
@[simp] theorem quadraticSyzygy_val (r : R₂) :
    (G.quadraticSyzygy r).val = RightInduced.inclusion G (G.piece 1) 1 r.val := by
  unfold quadraticSyzygy
  rfl

/-- Quadratic cycles are homogeneous in internal degree two. -/
theorem quadraticSyzygy_mem (r : R₂) : G.quadraticSyzygy r ∈ (L).grading.piece 2 :=
  (G.mem_kernelObj_firstPresentationMap_piece_iff 1 _).2
    ⟨r.val, r.prop, (G.quadraticSyzygy_val r).symm⟩

/-- Maps from the second syzygy to a target concentrated in degree two are determined by
their values on quadratic relations. -/
theorem quadraticSyzygy_hom_ext {Y : GradedModuleCat.{u} G.opposite.piece}
    (hY : ∀ p, p ≠ 2 → Y.grading.piece p = ⊥) {f g : L ⟶ Y}
    (he : ∀ r : R₂, f.hom (G.quadraticSyzygy r) = g.hom (G.quadraticSyzygy r)) : f = g := by
  apply GradedModuleCat.hom_ext
  apply (L).grading.linearMap_ext
  intro p t ht
  by_cases hp : p = 2
  · subst p
    obtain ⟨r, hr, hrt⟩ := (G.mem_kernelObj_firstPresentationMap_piece_iff 1 t).1 ht
    have heq : G.quadraticSyzygy ⟨r, hr⟩ = t :=
      Subtype.ext ((G.quadraticSyzygy_val _).trans hrt)
    simpa only [heq] using he ⟨r, hr⟩
  · exact GradedModuleCat.hom_apply_eq_of_piece_eq_bot (hY p hp) f g ht

end TauCeti.InternalGrading

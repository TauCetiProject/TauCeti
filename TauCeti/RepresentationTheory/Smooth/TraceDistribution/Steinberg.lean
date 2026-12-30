/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.LocallyConstant

/-!
# A character value of a generalized Steinberg representation

Let `T` be a Tits system in `G` with `G ⧸ B` compact, let `s` be a simple reflection and let `P` be
the maximal standard parabolic subgroup which misses `s`. The generalized Steinberg representation
`Sp` attached to `P` is the quotient of the locally constant functions on `G ⧸ P` by the constants.
Its character is therefore the character of `LC(G ⧸ P, A)` minus `1`. At an element with no fixed
point on `G ⧸ P` the first term vanishes, and the character of `Sp` is `-1`.

For `GL₂` the only such representation is the Steinberg representation, and the elements without
fixed points on the projective line are the elliptic ones.

## Main results

* `TauCeti.TitsSystem.hasFiniteProjectiveInvariants_generalizedSteinberg_compl_singleton`: the
  representation has finite projective invariants.
* `TauCeti.TitsSystem.hasCharacterValueAt_generalizedSteinberg_compl_singleton`: its character is
  `-1` at the elements without fixed points on `G ⧸ P`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §17.5 and §56.
* H. Jacquet, R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §15.
-/

public section

open Function Representation

namespace TauCeti.TitsSystem

variable {A G : Type*} [CommRing A] [Group G] [TopologicalSpace G] (T : TitsSystem G)
  [CompactSpace (G ⧸ T.subgroupB)] (s : T.simple)

/-- The generalized Steinberg representation attached to the maximal standard parabolic subgroup `P`
which misses the simple reflection `s` has finite projective invariants under compact open subgroups
of invertible pro-order: subtracting the value at the base point splits the projection from the
locally constant functions on `G ⧸ P`. -/
instance hasFiniteProjectiveInvariants_generalizedSteinberg_compl_singleton [ContinuousMul G] :
    (T.generalizedSteinberg A A {s}ᶜ).HasFiniteProjectiveInvariants := by
  have := Subgroup.compactSpace_quotient_of_le (T.subgroupB_le_standardParabolic {s}ᶜ)
  let ev : LocallyConstant (G ⧸ T.standardParabolic {s}ᶜ) A →ₗ[A] A :=
    FunLike.evalLinearMap A (LocallyConstant (G ⧸ T.standardParabolic {s}ᶜ) A)
      ((1 : G) : G ⧸ T.standardParabolic {s}ᶜ)
  let r := LinearMap.id - LocallyConstant.constₗ A ∘ₗ ev
  have hr : T.steinbergRelations A A {s}ᶜ ≤ LinearMap.ker r := by
    rw [steinbergRelations_compl_singleton]
    rintro _ ⟨a, rfl⟩
    ext x
    simp [r, ev]
  refine .of_rightInverse (T.generalizedSteinbergMk A A {s}ᶜ) (s := Submodule.liftQ _ r hr)
    fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    rw [Submodule.liftQ_apply, generalizedSteinbergMk_apply, Submodule.Quotient.eq,
      steinbergRelations_compl_singleton]
    exact ⟨-f (1 : G), LocallyConstant.ext fun x ↦ by simp [r, ev]⟩

/-- **The character of `Sp = LC(G ⧸ P, A) / A` is `-1` at the elements without fixed points on
`G ⧸ P`.** Here `P` is the maximal standard parabolic subgroup which misses the simple reflection
`s`, and `Sp` is the generalized Steinberg representation attached to it. -/
theorem hasCharacterValueAt_generalizedSteinberg_compl_singleton [IsTopologicalGroup G] [T2Space G]
    [IsClosed (T.standardParabolic {s}ᶜ : Set G)] (hG : HasCofinalUnitProOrder A G) {g : G}
    (hg : ∀ x : G ⧸ T.standardParabolic {s}ᶜ, g • x ≠ x) :
    (T.generalizedSteinberg A A {s}ᶜ).HasCharacterValueAt hG g (-1) := by
  have := Subgroup.compactSpace_quotient_of_le (T.subgroupB_le_standardParabolic {s}ᶜ)
  have h₁ : (trivial A G A).HasCharacterValueAt hG g 1 := by
    simpa using hasCharacterValueAt_projectiveTrace (ρ := trivial A G A) hG g
  rw [← zero_sub (1 : A)]
  exact (hasCharacterValueAt_locallyConstantRep_zero hG hg).sub_of_exact h₁
    (locallyConstantRepConst A G _ A) (T.generalizedSteinbergMk A A {s}ᶜ)
    locallyConstantRepConst_injective (generalizedSteinbergMk_surjective _)
    (exact_locallyConstantRepConst_generalizedSteinbergMk s)

end TauCeti.TitsSystem

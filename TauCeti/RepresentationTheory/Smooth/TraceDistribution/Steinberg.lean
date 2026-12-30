/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.LocallyConstant

/-!
# The character of a Steinberg representation at an elliptic element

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

variable {A G : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (T : TitsSystem G) [CompactSpace (G ⧸ T.subgroupB)] (s : T.simple)

variable (A) in
/-- The projection `LC(G ⧸ P, A) → Sp` onto the generalized Steinberg representation. -/
private noncomputable def steinbergMk :
    (locallyConstantRep A G (G ⧸ T.standardParabolic {s}ᶜ) A).IntertwiningMap
      (T.generalizedSteinberg A A {s}ᶜ) where
  toLinearMap := (T.steinbergRelations A A {s}ᶜ).mkQ
  isIntertwining' g := LinearMap.ext fun f ↦ (generalizedSteinberg_apply_mk _ g f).symm

omit [CompactSpace (G ⧸ T.subgroupB)] in
private theorem steinbergMk_apply (f : LocallyConstant (G ⧸ T.standardParabolic {s}ᶜ) A) :
    steinbergMk A T s f = Submodule.Quotient.mk f :=
  rfl

variable (A) in
/-- The inclusion of the constant functions in `LC(G ⧸ P, A)`. -/
private noncomputable def constMap :
    (trivial A G A).IntertwiningMap
      (locallyConstantRep A G (G ⧸ T.standardParabolic {s}ᶜ) A) where
  toLinearMap := LocallyConstant.constₗ A
  isIntertwining' g := LinearMap.ext fun a ↦ (locallyConstantRep_apply_const g a).symm

/-- The Steinberg representation of a maximal parabolic subgroup has finite projective invariants
under compact open subgroups of invertible pro-order: subtracting the value at the base point splits
the projection from the locally constant functions on `G ⧸ P`. -/
instance hasFiniteProjectiveInvariants_generalizedSteinberg_compl_singleton :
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
  refine .of_rightInverse (steinbergMk A T s) (s := Submodule.liftQ _ r hr) fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    refine (Submodule.Quotient.eq _).2 ((steinbergRelations_compl_singleton s).ge ?_)
    exact ⟨-f (1 : G), LocallyConstant.ext fun x ↦ by simp [r, ev]⟩

/-- **The character of the Steinberg representation is `-1` at elliptic elements.** Let `P` be the
maximal standard parabolic subgroup missing the simple reflection `s`. If `g` has no fixed point on
`G ⧸ P`, the character of `Sp = LC(G ⧸ P, A) / A` has the value `-1` at `g`. -/
theorem hasCharacterValueAt_generalizedSteinberg_compl_singleton [T2Space G]
    [IsClosed (T.standardParabolic {s}ᶜ : Set G)] (hG : HasCofinalUnitProOrder A G) {g : G}
    (hg : ∀ x : G ⧸ T.standardParabolic {s}ᶜ, g • x ≠ x) :
    (T.generalizedSteinberg A A {s}ᶜ).HasCharacterValueAt hG g (-1) := by
  have := Subgroup.compactSpace_quotient_of_le (T.subgroupB_le_standardParabolic {s}ᶜ)
  have h₁ : (trivial A G A).HasCharacterValueAt hG g 1 := by
    simpa using hasCharacterValueAt_projectiveTrace (ρ := trivial A G A) hG g
  rw [← zero_sub (1 : A)]
  refine (hasCharacterValueAt_locallyConstantRep_zero hG hg).sub_of_exact h₁ (constMap A T s)
    (steinbergMk A T s) (fun a b h ↦ congr($h (1 : G)))
    (Submodule.Quotient.mk_surjective _) fun f ↦ ?_
  rw [steinbergMk_apply, Submodule.Quotient.mk_eq_zero, steinbergRelations_compl_singleton]
  rfl

end TauCeti.TitsSystem

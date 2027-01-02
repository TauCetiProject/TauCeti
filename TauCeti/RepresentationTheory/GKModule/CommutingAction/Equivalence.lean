/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Twist

/-!
# Equivalence of `(𝔤, K)`-modules with a commuting action

Two `(𝔤, K)`-modules with commuting actions of a monoid `G` are equivalent if there is a bijective
linear map between them that intertwines the actions of `𝔤`, `K` and `G`. For automorphic
representations, with `G` the finite adelic group, this is the usual notion of isomorphism.
Equivalence is an equivalence relation, it preserves irreducibility and admissibility, and it is
compatible with twisting by characters. Twisting is an action of the group of characters up to
equivalence. If a module is equivalent to its own twist by a character that is smooth on `G`, as the
space of automorphic forms is by multiplication by an automorphic character, then its irreducible
admissible subquotients are stable under this twist.

## Main definitions

* `TauCeti.GKModule.CommutingAction.IsEquivalent A B`: the joint actions `A` and `B` are equivalent.

## Main results

* `TauCeti.GKModule.CommutingAction.IsEquivalent.isIrreducible_iff`,
  `TauCeti.GKModule.CommutingAction.IsEquivalent.isAdmissible_iff`: invariance of irreducibility and
  admissibility.
* `isSubquotientOf_iff`, `isSubquotientOf_right_iff`, `isIrreducibleAdmissibleSubquotientOf_iff` and
  `isIrreducibleAdmissibleSubquotientOf_right_iff`, in the namespace
  `TauCeti.GKModule.CommutingAction.IsEquivalent`: invariance of the relation of being an
  (irreducible admissible) subquotient, in both modules.
* `TauCeti.GKModule.CommutingAction.IsEquivalent.isIrreducibleAdmissibleSubquotientOf_twist_iff`:
  stability of the irreducible admissible subquotients of a module equivalent to its twist.
* `TauCeti.GKModule.CommutingAction.IsSubquotientOf.exists_isEquivalent_quotient`: every joint
  subquotient is equivalent to a quotient of stable submodules.
* `TauCeti.GKModule.CommutingAction.isEquivalent_twist_twist_iff`: two modules are equivalent
  exactly when their twists by the same characters are.
* `TauCeti.GKModule.CommutingAction.isEquivalent_twist_one`,
  `TauCeti.GKModule.CommutingAction.isEquivalent_twist_mul`: the laws of an action.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module k D] [LieRingModule 𝔤 D] [LieModule k 𝔤 D]
  {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad D} {G : Type*}

section Monoid

variable [Monoid G] {A : CommutingAction M G} {B : CommutingAction N G} {C : CommutingAction P G}

/-- **Equivalence of joint actions**: there is a bijective morphism of `(𝔤, K)`-modules that
intertwines the actions of `G`. -/
def IsEquivalent (A : CommutingAction M G) (B : CommutingAction N G) : Prop :=
  ∃ q : M.Hom N, A.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap ∧ Function.Bijective q

theorem isEquivalent_iff : A.IsEquivalent B ↔
    ∃ q : M.Hom N, A.ρ.IsIntertwiningMap B.ρ q.toLieModuleHom.toLinearMap ∧
      Function.Bijective q :=
  Iff.rfl

namespace IsEquivalent

variable (A) in
@[refl, simp]
theorem refl : A.IsEquivalent A :=
  ⟨Hom.id M, A.isIntertwiningMap_id, by rw [Hom.coe_id]; exact Function.bijective_id⟩

@[symm]
theorem symm (h : A.IsEquivalent B) : B.IsEquivalent A := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q.inverse hb, isIntertwiningMap_inverse q hq hb, q.inverse_bijective hb⟩

@[trans]
theorem trans (h : A.IsEquivalent B) (h' : B.IsEquivalent C) : A.IsEquivalent C := by
  obtain ⟨q, hq, hb⟩ := h
  obtain ⟨q', hq', hb'⟩ := h'
  exact ⟨q'.comp q, hq'.comp_gkModuleHom hq, by rw [Hom.coe_comp]; exact hb'.comp hb⟩

/-- Equivalent modules have isomorphic representations of `G`. -/
theorem nonempty_equiv (h : A.IsEquivalent B) : Nonempty (A.ρ.Equiv B.ρ) := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨(q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    hq.isIntertwining).ofBijective hb⟩

/-- A module occurs as a subquotient of every module equivalent to it. -/
theorem isSubquotientOf (h : A.IsEquivalent B) : A.IsSubquotientOf B := by
  obtain ⟨q, hq, hb⟩ := h
  exact isSubquotientOf_of_injective q hq hb.1

/-- Equivalent modules occur as subquotients of the same modules. -/
theorem isSubquotientOf_iff (h : A.IsEquivalent B) : A.IsSubquotientOf C ↔ B.IsSubquotientOf C :=
  ⟨h.symm.isSubquotientOf.trans, h.isSubquotientOf.trans⟩

/-- Equivalent modules have the same subquotients. -/
theorem isSubquotientOf_right_iff (h : A.IsEquivalent B) :
    C.IsSubquotientOf A ↔ C.IsSubquotientOf B :=
  ⟨fun hC ↦ hC.trans h.isSubquotientOf, fun hC ↦ hC.trans h.symm.isSubquotientOf⟩

/-- A module equivalent to an irreducible one is irreducible. -/
theorem isIrreducible (h : A.IsEquivalent B) (hA : A.IsIrreducible) : B.IsIrreducible := by
  obtain ⟨q, hq, hb⟩ := h
  have := hA.nontrivial
  have := hb.injective.nontrivial
  exact hA.of_surjective q hq hb.surjective

/-- Irreducibility is invariant under equivalence. -/
theorem isIrreducible_iff (h : A.IsEquivalent B) : A.IsIrreducible ↔ B.IsIrreducible :=
  ⟨h.isIrreducible, h.symm.isIrreducible⟩

/-- Twists of equivalent modules by the same characters are equivalent. -/
theorem twist (h : A.IsEquivalent B) (χ : PairCharacter Ad) (ω : G →* kˣ) :
    (A.twist χ ω).IsEquivalent (B.twist χ ω) := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q.twist χ, hq.twist_gkModuleHom χ ω, q.twist_injective χ hb.1, q.twist_surjective χ hb.2⟩

end IsEquivalent

variable (A) in
/-- The twist by trivial characters is equivalent to the original module. -/
@[simp]
theorem isEquivalent_twist_one : (A.twist 1 1).IsEquivalent A :=
  ⟨_, A.isIntertwiningMap_twistOne rfl rfl, M.twistOne_bijective rfl⟩

/-- **Every joint subquotient is a quotient of a stable submodule by a stable submodule**, up to
equivalence. -/
theorem IsSubquotientOf.exists_isEquivalent_quotient (h : B.IsSubquotientOf A) :
    ∃ (U : GKSubmodule M) (hU : A.IsStable U) (T : GKSubmodule (M.submodule U))
      (hT : (A.submodule U hU).IsStable T), ((A.submodule U hU).quotient T hT).IsEquivalent B := by
  obtain ⟨U, hU, f, hf, hs⟩ := (isSubquotientOf_iff A B).1 h
  have hker : f.ker.mkQ.ker ≤ f.ker := (GKSubmodule.ker_mkQ _).le
  refine ⟨U, hU, f.ker, hf.isStable_ker, f.ker.mkQ.liftOfSurjective f.ker.mkQ_surjective f hker,
    (isIntertwiningMap_mkQ _ _ _).liftOfSurjective_gkModuleHom hf f.ker.mkQ_surjective hker,
    Hom.ker_eq_bot_iff.1 (GKSubmodule.eq_bot_iff.2 fun x hx ↦ ?_), fun w ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := f.ker.mkQ_surjective x
    rw [Hom.mem_ker, Hom.liftOfSurjective_apply, ← Hom.mem_ker] at hx
    rwa [← Hom.mem_ker, GKSubmodule.ker_mkQ]
  · obtain ⟨u, rfl⟩ := hs w
    exact ⟨f.ker.mkQ u, Hom.liftOfSurjective_apply ..⟩

variable (A) in
/-- Twisting by `(χ, ω)` and then by `(ψ, η)` is twisting by the product. -/
theorem isEquivalent_twist_mul (χ ψ : PairCharacter Ad) (ω η : G →* kˣ) :
    ((A.twist χ ω).twist ψ η).IsEquivalent (A.twist (ψ * χ) (η * ω)) :=
  ⟨_, A.isIntertwiningMap_twistTwist χ ψ ω η, M.twistTwist_bijective χ ψ⟩

variable (A) in
/-- Twisting by `(χ, ω)` and then by `(χ⁻¹, ω⁻¹)` gives back the original module. -/
theorem isEquivalent_untwist (χ : PairCharacter Ad) (ω : G →* kˣ) :
    ((A.twist χ ω).twist χ⁻¹ ω⁻¹).IsEquivalent A :=
  ⟨_, A.isIntertwiningMap_untwist χ ω, M.untwist_bijective χ⟩

/-- **Twists by the same characters are equivalent exactly when the modules are.** -/
@[simp]
theorem isEquivalent_twist_twist_iff {χ : PairCharacter Ad} {ω : G →* kˣ} :
    (A.twist χ ω).IsEquivalent (B.twist χ ω) ↔ A.IsEquivalent B :=
  ⟨fun h ↦ (A.isEquivalent_untwist χ ω).symm.trans
    ((h.twist χ⁻¹ ω⁻¹).trans (B.isEquivalent_untwist χ ω)), fun h ↦ h.twist χ ω⟩

end Monoid

namespace IsEquivalent

variable [Group G] [TopologicalSpace G] {A : CommutingAction M G} {B : CommutingAction N G}
  {C : CommutingAction P G}

/-- Admissibility is invariant under equivalence. -/
theorem isAdmissible_iff (h : A.IsEquivalent B) : A.IsAdmissible ↔ B.IsAdmissible := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨fun hA ↦ hA.of_injective _ (isIntertwiningMap_inverse q hq hb) (q.inverse_bijective hb).1,
    fun hB ↦ hB.of_injective q hq hb.1⟩

/-- Equivalent modules occur as irreducible admissible subquotients of the same modules. -/
theorem isIrreducibleAdmissibleSubquotientOf_iff (h : A.IsEquivalent B) :
    A.IsIrreducibleAdmissibleSubquotientOf C ↔ B.IsIrreducibleAdmissibleSubquotientOf C :=
  ⟨fun hA ↦ ⟨h.isIrreducible_iff.1 hA.isIrreducible, h.isAdmissible_iff.1 hA.isAdmissible,
      h.isSubquotientOf_iff.1 hA.isSubquotientOf⟩,
    fun hB ↦ ⟨h.isIrreducible_iff.2 hB.isIrreducible, h.isAdmissible_iff.2 hB.isAdmissible,
      h.isSubquotientOf_iff.2 hB.isSubquotientOf⟩⟩

/-- Equivalent modules have the same irreducible admissible subquotients. -/
theorem isIrreducibleAdmissibleSubquotientOf_right_iff (h : A.IsEquivalent B) :
    C.IsIrreducibleAdmissibleSubquotientOf A ↔ C.IsIrreducibleAdmissibleSubquotientOf B :=
  ⟨fun hC ↦ ⟨hC.isIrreducible, hC.isAdmissible,
      h.isSubquotientOf_right_iff.1 hC.isSubquotientOf⟩,
    fun hC ↦ ⟨hC.isIrreducible, hC.isAdmissible,
      h.isSubquotientOf_right_iff.2 hC.isSubquotientOf⟩⟩

/-- **Stability of irreducible admissible subquotients under twisting.** Let `ω` be smooth and
suppose that the ambient module `A` is equivalent to its twist by `(χ, ω)`. Then a twist by `(χ, ω)`
is an irreducible admissible subquotient of `A` exactly when the original module is. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_iff [SeparatelyContinuousMul G]
    {χ : PairCharacter Ad} {ω : G →* kˣ} (h : (A.twist χ ω).IsEquivalent A)
    (hω : IsSmoothCharacter ω) :
    (B.twist χ ω).IsIrreducibleAdmissibleSubquotientOf A ↔
      B.IsIrreducibleAdmissibleSubquotientOf A :=
  h.isIrreducibleAdmissibleSubquotientOf_right_iff.symm.trans
    (CommutingAction.isIrreducibleAdmissibleSubquotientOf_twist_iff hω)

end IsEquivalent

end TauCeti.GKModule.CommutingAction

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.Topology.CompactOpen

/-!
# The compact-open topology on continuous homomorphisms

Mathlib's `ContinuousMonoidHom.compLeft E f` and `ContinuousMonoidHom.compRight A f` bundle
precomposition `g ↦ g.comp f` and postcomposition `g ↦ f.comp g` as continuous homomorphisms
between spaces of continuous homomorphisms, but carry no evaluation lemmas. This file records
them, together with their additive versions.

It also records that the continuous homomorphisms from a compact monoid to a discrete one form a
discrete space (`ContinuousMonoidHom.discreteTopology`), since their topology is induced from the
discrete space `C(A, B)` (`ContinuousMap.discreteTopology`). The continuous dual of a profinite
abelian group with coefficients in a discrete group is therefore discrete.

Finally, a continuous homomorphism `u : G →ₜ* C(X, A)` evaluated at a point `x` of `X` is the
continuous homomorphism `ContinuousMonoidHom.evalCharacter u x : G →ₜ* A`, `g ↦ u g x`. For a
group of gauge transformations `u : G →ₜ* C(X, U(1))` these are its evaluation characters. Over a
locally compact space they are jointly continuous in the point and the group element
(`ContinuousMonoidHom.continuous_evalCharacter`).
-/

public section

namespace ContinuousMonoidHom

variable {A B E : Type*} [Monoid A] [Monoid B] [CommGroup E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [IsTopologicalGroup E]

/-- `ContinuousMonoidHom.compLeft E f` sends `g` to `g.comp f`. -/
@[to_additive (attr := simp)
/-- `ContinuousAddMonoidHom.compLeft E f` sends `g` to `g.comp f`. -/]
theorem compLeft_apply (f : A →ₜ* B) (g : B →ₜ* E) : compLeft E f g = g.comp f :=
  rfl

/-- `ContinuousMonoidHom.compRight A f` sends `g` to `f.comp g`. -/
@[to_additive (attr := simp)
/-- `ContinuousAddMonoidHom.compRight A f` sends `g` to `f.comp g`. -/]
theorem compRight_apply {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    (f : C →ₜ* E) (g : A →ₜ* C) : compRight A f g = f.comp g :=
  rfl

/-- The compact-open topology on the continuous homomorphisms from a compact monoid to a discrete
monoid is discrete: it is induced from the discrete space `C(A, B)`. -/
@[to_additive
/-- The compact-open topology on the continuous additive homomorphisms from a compact additive
monoid to a discrete additive monoid is discrete: it is induced from the discrete space
`C(A, B)`. -/]
instance discreteTopology [CompactSpace A] [DiscreteTopology B] : DiscreteTopology (A →ₜ* B) :=
  (isEmbedding_toContinuousMap A B).discreteTopology

section Evaluation

variable {G X M : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X] [Monoid M]
  [TopologicalSpace M] [ContinuousMul M]

/-- The **evaluation** at a point `x` of a continuous homomorphism `u : G →ₜ* C(X, M)`: the
continuous homomorphism `g ↦ u g x`, the composite of `u` with the evaluation homomorphism
`FunLike.evalMonoidHom` at `x`. For a group of gauge transformations `u : G →ₜ* C(X, U(1))` these
are the evaluation characters of `G`. -/
def evalCharacter (u : G →ₜ* C(X, M)) (x : X) : G →ₜ* M :=
  (⟨FunLike.evalMonoidHom C(X, M) x, continuous_eval_const x⟩ : C(X, M) →ₜ* M).comp u

/-- The evaluation of `u` at `x` sends `g` to the value of `u g` at `x`. -/
@[simp]
theorem evalCharacter_apply (u : G →ₜ* C(X, M)) (x : X) (g : G) : u.evalCharacter x g = u g x :=
  (rfl)

/-- Over a locally compact space, the evaluations of `u` are jointly continuous in the point and
the group element. -/
theorem continuous_evalCharacter [LocallyCompactPair X M] (u : G →ₜ* C(X, M)) :
    Continuous fun q : X × G ↦ u.evalCharacter q.1 q.2 :=
  ContinuousEval.continuous_eval.comp
    (((map_continuous u).comp continuous_snd).prodMk continuous_fst)

end Evaluation

end ContinuousMonoidHom

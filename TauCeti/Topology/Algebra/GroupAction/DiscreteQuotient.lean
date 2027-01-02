/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.DiscreteQuotient
import TauCeti.Topology.DiscreteQuotient
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Discrete quotients stable under a compact semigroup

A continuous action of a compact semigroup on a topological space `X` has enough stable discrete
quotients: every discrete quotient of `X` is refined by one to which the action descends. For a
continuous open equivariant map, such quotients of the source and of the target can be chosen
compatibly, so that classes map onto classes.

## Main results

* `DiscreteQuotient.exists_le_forall_smul`: for a continuous action of a compact semigroup, every
  discrete quotient has a stable refinement.
* `DiscreteQuotient.exists_le_exists_le_of_isOpenMap`: for a continuous open equivariant map from a
  compact space to a Hausdorff space, both with a continuous action of a compact semigroup, discrete
  quotients of source and target have stable refinements such that classes map onto classes.

## References

* P. Scholze, *p-adic Hodge theory for rigid-analytic varieties*, §3, Lemma 3.6 and its proof.
-/

public section

open Topology

namespace DiscreteQuotient

/-- If a compact semigroup `M` acts continuously on `X`, then every discrete quotient of `X` has a
refinement whose equivalence relation is preserved by the action of `M`. -/
theorem exists_le_forall_smul (M : Type*) {X : Type*} [Semigroup M] [TopologicalSpace M]
    [CompactSpace M] [TopologicalSpace X] [SemigroupAction M X] [ContinuousSMul M X]
    (A : DiscreteQuotient X) :
    ∃ B ≤ A, ∀ (m : M) (x y : X), B.toSetoid x y → B.toSetoid (m • x) (m • y) := by
  let F : LocallyConstant X (M → A) :=
    ⟨fun x m ↦ A.proj (m • x), .of_uncurry <|
      A.proj_isLocallyConstant.comp_continuous (f := fun p : X × M ↦ p.2 • p.1) (by fun_prop)⟩
  refine ⟨A ⊓ F.discreteQuotient, inf_le_left, fun m x y h ↦ ?_⟩
  have hF (m : M) : A.proj (m • x) = A.proj (m • y) := congrFun h.2 m
  have hF' (m' : M) : A.proj (m' • m • x) = A.proj (m' • m • y) := by
    simpa only [mul_smul] using hF (m' * m)
  exact ⟨Quotient.exact (hF m), funext hF'⟩

/-- Let a compact semigroup `G` act continuously on a compact space `X` and on a Hausdorff space
`Y`, and let `f : X → Y` be a continuous open equivariant map. Any discrete quotients `A` of `X`
and `B` of `Y` have refinements `A'` and `B'` which are preserved by `G`, such that `f` maps each
class of `A'` into a class of `B'`, and onto that class. -/
theorem exists_le_exists_le_of_isOpenMap {G X Y : Type*} [Semigroup G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [SemigroupAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [SemigroupAction G Y]
    [ContinuousSMul G Y] (A : DiscreteQuotient X) (B : DiscreteQuotient Y) (f : C(X, Y))
    (hf : IsOpenMap f) (hfG : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ A' ≤ A, ∃ B' ≤ B, (∀ (g : G) x y, A'.toSetoid x y → A'.toSetoid (g • x) (g • y)) ∧
      (∀ (g : G) x y, B'.toSetoid x y → B'.toSetoid (g • x) (g • y)) ∧
      LEComap f A' B' ∧
      ∀ x y, B'.toSetoid (f x) y → ∃ x', A'.toSetoid x x' ∧ f x' = y := by
  obtain ⟨A₁, hA₁, hA₁G⟩ := A.exists_le_forall_smul G
  obtain ⟨B₁, hB₁, hB₁G⟩ := (B ⊓ A₁.imageQuotient f hf).exists_le_forall_smul G
  refine ⟨A₁ ⊓ B₁.comap f, inf_le_left.trans hA₁, B₁, hB₁.trans inf_le_left,
    fun g x y h ↦ ⟨hA₁G g x y h.1, ?_⟩, hB₁G, fun x y h ↦ h.2, fun x y h ↦ ?_⟩
  · have h2 := hB₁G g _ _ h.2
    rwa [← hfG, ← hfG] at h2
  · obtain ⟨x', hx', rfl⟩ := le_imageQuotient_iff.1 (hB₁.trans inf_le_right) x y h
    exact ⟨x', ⟨hx', h⟩, rfl⟩

end DiscreteQuotient

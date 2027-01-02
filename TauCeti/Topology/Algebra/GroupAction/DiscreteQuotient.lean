/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.DiscreteQuotient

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
  have hopen (x : X) : IsOpen {y | ∀ m : M, A.proj (m • x) = A.proj (m • y)} := by
    refine isOpen_iff_eventually.2 fun y hy ↦ ?_
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := y)
      (P := fun z (m : M) ↦ A.proj (m • x) = A.proj (m • z)) fun m _ ↦ by
        have hc : Continuous fun p : X × M ↦ (A.proj (p.2 • x), A.proj (p.2 • p.1)) :=
          (A.proj_continuous.comp (by fun_prop)).prodMk (A.proj_continuous.comp (by fun_prop))
        exact ((isOpen_discrete (Set.diagonal A)).preimage hc).mem_nhds (hy m)
    exact h.mono fun z hz m ↦ hz m (Set.mem_univ m)
  let B : DiscreteQuotient X :=
    { r x y := A.toSetoid x y ∧ ∀ m : M, A.proj (m • x) = A.proj (m • y)
      iseqv := ⟨fun x ↦ ⟨A.refl x, fun _ ↦ rfl⟩, fun h ↦ ⟨A.symm _ _ h.1, fun m ↦ (h.2 m).symm⟩,
        fun h h' ↦ ⟨A.trans _ _ _ h.1 h'.1, fun m ↦ (h.2 m).trans (h'.2 m)⟩⟩
      isOpen_setOfPred_rel x := (A.isOpen_setOfPred_rel x).inter (hopen x) }
  refine ⟨B, fun x y h ↦ h.1, fun m x y h ↦ ⟨Quotient.exact (h.2 m), fun m' ↦ ?_⟩⟩
  simpa only [mul_smul] using h.2 (m' * m)

/-- The discrete quotient of the target of an open map that separates the images of the classes
of a discrete quotient of the source. -/
private def imageQuotient {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X, Y)) (hf : IsOpenMap f) (A : DiscreteQuotient X) :
    DiscreteQuotient Y where
  r y y' := ∀ a : A, y ∈ f '' (A.proj ⁻¹' {a}) ↔ y' ∈ f '' (A.proj ⁻¹' {a})
  iseqv := ⟨fun _ _ ↦ Iff.rfl, fun h a ↦ (h a).symm, fun h h' a ↦ (h a).trans (h' a)⟩
  isOpen_setOfPred_rel y := by
    have h (a : A) : IsClopen (f '' (A.proj ⁻¹' {a})) :=
      ⟨((A.isClosed_preimage {a}).isCompact.image f.continuous).isClosed,
        hf _ (A.isOpen_preimage {a})⟩
    have h' (a : A) : IsOpen {y' | y ∈ f '' (A.proj ⁻¹' {a}) ↔ y' ∈ f '' (A.proj ⁻¹' {a})} := by
      by_cases hy : y ∈ f '' (A.proj ⁻¹' {a})
      · convert (h a).isOpen using 1
        ext y'
        exact iff_true_left hy
      · convert (h a).compl.isOpen using 1
        ext y'
        exact iff_false_left hy
    convert isOpen_iInter_of_finite h' using 1
    ext y'
    simp only [Set.mem_iInter]
    rfl

/-- Let a compact semigroup `G` act continuously on a compact space `X` and on a Hausdorff space
`Y`, and let `f : X → Y` be a continuous open equivariant map. Any discrete quotients `A` of `X`
and `B` of `Y` have refinements `A'` and `B'` which are preserved by `G`, such that `f` maps each
class of `A'` into a class of `B'`, and onto that class. -/
theorem exists_le_exists_le_of_isOpenMap {G X Y : Type*} [Semigroup G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [CompactSpace X] [SemigroupAction G X]
    [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [SemigroupAction G Y]
    [ContinuousSMul G Y] (f : C(X, Y)) (hf : IsOpenMap f)
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) (A : DiscreteQuotient X) (B : DiscreteQuotient Y) :
    ∃ A' ≤ A, ∃ B' ≤ B, (∀ (g : G) x y, A'.toSetoid x y → A'.toSetoid (g • x) (g • y)) ∧
      (∀ (g : G) x y, B'.toSetoid x y → B'.toSetoid (g • x) (g • y)) ∧
      LEComap f A' B' ∧
      ∀ x y, B'.toSetoid (f x) y → ∃ x', A'.toSetoid x x' ∧ f x' = y := by
  obtain ⟨A₁, hA₁, hA₁G⟩ := A.exists_le_forall_smul G
  obtain ⟨B₁, hB₁, hB₁G⟩ := (B ⊓ imageQuotient f hf A₁).exists_le_forall_smul G
  refine ⟨A₁ ⊓ B₁.comap f, inf_le_left.trans hA₁, B₁, hB₁.trans inf_le_left,
    fun g x y h ↦ ⟨hA₁G g x y h.1, ?_⟩, hB₁G, fun x y h ↦ h.2, fun x y h ↦ ?_⟩
  · have h2 := hB₁G g _ _ h.2
    rwa [← hfG, ← hfG] at h2
  · obtain ⟨x', hx', rfl⟩ := ((hB₁ h).2 (A₁.proj x)).1 ⟨x, rfl, rfl⟩
    exact ⟨x', ⟨A₁.symm _ _ (Quotient.exact hx'), h⟩, rfl⟩

end DiscreteQuotient

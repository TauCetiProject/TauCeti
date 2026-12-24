/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Restriction of first cohomology classes with trivial action

Let a topological group `G` act trivially on a discrete module `A`. Then `H¹(G, A)` is the group of
continuous homomorphisms `G → A`, and pullback along a continuous homomorphism `φ : H → G` is
composition with `φ` (`TauCeti.ContCohomology.H1EquivOfSmulEqSelf_explicitMap1`). So a family of
homomorphisms `φ v : H v → G` detects classes in `H¹(G, A)` if it detects continuous homomorphisms
`G → A`. This file states the result for Mathlib's `continuousCohomology` and
`ContinuousCohomology.resMap`.

## Main results

* `TopRep.H1_eq_zero_of_forall_resMap_eq_zero`: for a trivial action, a class in
  `H¹(G, A)` that restricts to zero along each `φ v` is zero, if a continuous homomorphism `G → A`
  that is trivial on the image of each `φ v` is trivial.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2.
-/

public section

open CategoryTheory

namespace TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {k : Type*} [Ring k] [TopologicalSpace k] (A : TopRep.{u} k G) [DiscreteTopology A.V]
  {V : Type*} {H : V → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)

attribute [local instance] TopRep.distribMulAction

/-- **Restriction to a family of groups detects `H¹` with trivial action** if it detects
homomorphisms. Let `G` act trivially on a discrete module `A`, and let `φ v : H v → G` be
continuous homomorphisms such that every continuous homomorphism `G → A` that is trivial on the
image of each `φ v` is trivial. Then a class in `H¹(G, A)` that restricts to zero along each `φ v`
is zero. -/
theorem _root_.TopRep.H1_eq_zero_of_forall_resMap_eq_zero
    (hφ : ∀ χ : G →ₜ* Multiplicative A.V, (∀ v, ∀ h : H v, χ (φ v h) = 1) → χ = 1)
    (htriv : ∀ (g : G) (a : A.V), A.ρ g a = a) (x : continuousCohomology 1 A)
    (hx : ∀ v, (_root_.ContinuousCohomology.resMap (φ v)
      (𝟙 (TopRep.res (φ v : H v →* G) A)) 1).hom x = 0) : x = 0 := by
  have hsmul (g : G) (a : A.V) : g • a = a := (TopRep.distribMulAction_smul A g a).trans (htriv g a)
  have : ContinuousSMul G A.V :=
    TauCeti.continuousSMul_of_forall_smul_eq_self hsmul
  obtain ⟨c, rfl⟩ := A.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective x
  -- It is enough that the character of `c` is trivial on the image of each `φ v`.
  suffices hone : Additive.toMul (H1EquivOfSmulEqSelf hsmul c) = 1 by
    have hc : H1EquivOfSmulEqSelf hsmul c = 0 := Additive.toMul.injective hone
    rw [(AddEquiv.map_eq_zero_iff _).1 hc, map_zero]
  refine hφ _ fun v h ↦ ?_
  -- `Y` is `A` as a representation of `H v`.
  let Y : TopRep k (H v) := TopRep.res (φ v : H v →* G) A
  have : DiscreteTopology Y.V := inferInstanceAs (DiscreteTopology A.V)
  have hsmulY (h : H v) (a : Y.V) : h • a = a := hsmul (φ v h) a
  have : ContinuousSMul (H v) Y.V :=
    TauCeti.continuousSMul_of_forall_smul_eq_self hsmulY
  let i : A.V →+ Y.V := AddMonoidHom.id A.V
  -- The explicit pullback of `c` along `φ v` is zero, and its character is that of `c` after `φ v`.
  have hc := Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.injective <|
    (A.explicitH1AddEquivContinuousCohomologyOfDiscrete_map Y (φ v) (𝟙 _) i
      (fun _ ↦ rfl) c).symm.trans <| (hx v).trans (map_zero _).symm
  have hval := H1EquivOfSmulEqSelf_explicitMap1 hsmul hsmulY (φ v) i continuous_of_discreteTopology
    (fun h m ↦ (hsmul (φ v h) m).trans (hsmulY h m).symm) c h
  rw [hc, map_zero] at hval
  exact Multiplicative.toAdd.injective hval.symm

end TauCeti.ContCohomology

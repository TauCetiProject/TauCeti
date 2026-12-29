/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.TypeStar

/-!
# Periods of conjugated group homomorphisms

For a homomorphism `φ : M →+ Additive G`, `Subgroup.conjPeriods Γ p φ` is the additive subgroup
of `M` whose images under `φ` land in `Γ` after conjugation by `p`. If ambient multiplication is
separately continuous and `Γ` is discrete, the periods form a discrete subgroup of `M` when `φ` is
continuous and injective (`Subgroup.discreteTopology_conjPeriods`).

For one-parameter subgroups of `PSL(2, ℝ)`, this construction gives the translation periods at a
cusp and the signed dilation periods along a hyperbolic axis. If a positive period exists,
discreteness gives a least positive period.

## References

* The period construction generalizes David Loeffler's `Subgroup.strictPeriods`, and the
  discreteness argument follows his `Subgroup.instDiscreteTopStrictPeriods`. Both are in
  `Mathlib/NumberTheory/ModularForms/Cusps.lean` at Mathlib commit
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] {M : Type*} [AddGroup M]

/-- The parameters whose images under `φ`, conjugated by `p`, belong to `Γ`. -/
def conjPeriods (Γ : Subgroup G) (p : G) (φ : M →+ Additive G) : AddSubgroup M :=
  (Γ.comap (MulAut.conj p).toMonoidHom).toAddSubgroup.comap φ

/-- A parameter is a period if its image under `φ`, conjugated by `p`, belongs to `Γ`. -/
@[simp]
theorem mem_conjPeriods {Γ : Subgroup G} {p : G} {φ : M →+ Additive G} {u : M} :
    u ∈ Γ.conjPeriods p φ ↔ p * (φ u).toMul * p⁻¹ ∈ Γ := by
  simp [conjPeriods, MulAut.conj_apply]

/-- A continuous injective homomorphism gives discrete periods in a discrete `Γ`. -/
theorem discreteTopology_conjPeriods [TopologicalSpace M] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (Γ : Subgroup G) [DiscreteTopology Γ] (p : G)
    (φ : M →+ Additive G) (hφ : Continuous φ) (hφinj : Function.Injective φ) :
    DiscreteTopology (Γ.conjPeriods p φ) := by
  have hset : (Γ.conjPeriods p φ : Set M) =
      (fun u : M ↦ p * (φ u).toMul * p⁻¹) ⁻¹' (Γ : Set G) :=
    Set.ext fun _ ↦ mem_conjPeriods
  rw [← SetLike.isDiscrete_iff_discreteTopology, hset, isDiscrete_iff_discreteTopology]
  exact DiscreteTopology.preimage_of_continuous_injective (Γ : Set G)
    ((IsTopologicalGroup.continuous_conj p).comp (continuous_toMul.comp hφ))
    ((conj_injective (x := p)).comp (Additive.toMul.injective.comp hφinj))

end Subgroup

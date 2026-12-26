/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic

/-!
# Continuous periodic functions read on representatives

A continuous function `g` on a topological group `G` that is invariant under right multiplication
by a subgroup `s` gives a continuous function `q ↦ g q.out` on `G ⧸ s`, where `q.out` is the chosen
representative of `q`: it agrees with `g` on the cosets (`QuotientGroup.apply_out_mk`), and `G ⧸ s`
carries the quotient topology. For the same reason the function `QuotientGroup.liftPeriodic s g hg`
that `g` induces on `G ⧸ s` is continuous.

## Main results

* `QuotientGroup.continuous_apply_out`, `QuotientAddGroup.continuous_apply_out`: continuity of
  `q ↦ g q.out`.
* `QuotientGroup.continuous_liftPeriodic`, `QuotientAddGroup.continuous_liftPeriodic`: continuity
  of the induced function.
* `QuotientGroup.continuous_uncurry_apply_out`, `QuotientAddGroup.continuous_uncurry_apply_out`:
  continuity of `(x, q) ↦ F x q.out` on `X × G ⧸ s` for a continuous family of periodic functions.
-/

public section

namespace QuotientGroup

variable {G α : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace α] {s : Subgroup G}

/-- A continuous function invariant under right multiplication by `s` is continuous on
representatives of `G ⧸ s`. -/
@[to_additive /-- A continuous `s`-periodic function is continuous on representatives of
`G ⧸ s`. -/]
theorem continuous_apply_out {g : G → α} (hg_cont : Continuous g)
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) :
    Continuous fun q : G ⧸ s ↦ g (Quotient.out q) :=
  (isQuotientMap_mk s).continuous_iff.2 <| by
    simpa only [Function.comp_def, apply_out_mk hg] using hg_cont

/-- The function induced on `G ⧸ s` by a continuous function invariant under right multiplication
by `s` is continuous. -/
@[to_additive /-- The function induced on `G ⧸ s` by a continuous `s`-periodic function is
continuous. -/]
theorem continuous_liftPeriodic {g : G → α} (hg_cont : Continuous g)
    (hg : ∀ a, ∀ v ∈ s, g (a * v) = g a) : Continuous (liftPeriodic s g hg) :=
  (isQuotientMap_mk s).continuous_iff.2 <| by rwa [liftPeriodic_comp_mk]

/-- **Representatives with a parameter.** If `F` is continuous on `X × G` and each `F x` is
invariant under right multiplication by `s`, then `(x, q) ↦ F x q.out` is continuous on
`X × G ⧸ s`. -/
@[to_additive /-- **Representatives with a parameter.** If `F` is continuous on `X × G` and each
`F x` is invariant under addition of elements of `s`, then `(x, q) ↦ F x q.out` is continuous on
`X × G ⧸ s`. -/]
theorem continuous_uncurry_apply_out [SeparatelyContinuousMul G] {X : Type*} [TopologicalSpace X]
    {F : X → G → α} (hF : ∀ x g, ∀ h ∈ s, F x (g * h) = F x g)
    (hc : Continuous (Function.uncurry F)) :
    Continuous fun p : X × G ⧸ s ↦ F p.1 p.2.out := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff]
  refine hc.congr fun ⟨x, g⟩ ↦ ?_
  simp only [Function.comp_apply, Prod.map_apply, id_eq, Function.uncurry_apply_pair,
    apply_out_mk (hF x)]

end QuotientGroup

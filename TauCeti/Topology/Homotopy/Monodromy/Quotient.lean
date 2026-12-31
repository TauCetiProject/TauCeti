/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting

/-!
# Loops traced by paths to translates in a quotient covering

Let `p : E → X` be a quotient covering map for an action of a group `G` on `E`
(`IsQuotientCoveringMap`). Since `p (g • x) = p x`, a path `Γ` of `E` from `x` to `g • x`
projects to a loop of `X` at `p x`, whose class is `IsQuotientCoveringMap.projLoop`. Lifting
this loop from `x` gives back `Γ`, which ends at `g • x`. When `G` is commutative the same holds
from every point `y = h • x` of the fibre: the translate `h • Γ` lifts the loop from `y` and ends
at `h • g • x = g • y`. So the monodromy of the loop on the whole fibre is the action of `g`
(`IsQuotientCoveringMap.monodromy_projLoop`).

## Main declarations

* `IsQuotientCoveringMap.projLoop`, `IsAddQuotientCoveringMap.projLoop`: the loop of the base
  traced by a path of the cover from `x` to a translate of `x`.
* `IsQuotientCoveringMap.monodromy_projLoop`, `IsAddQuotientCoveringMap.monodromy_projLoop`: for a
  commutative group, the monodromy of that loop is the translation.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.3 (deck transformations
  and the lifting of loops).
-/

public section

noncomputable section

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

section Group

variable [Group G] [MulAction G E]

/-- The loop of the base traced by a path `Γ` of the cover from `x` to `g • x`: its projection,
which is closed since `p (g • x) = p x`. -/
@[to_additive /-- The loop of the base traced by a path `Γ` of the cover from `x` to `g +ᵥ x`: its
projection, which is closed since `p (g +ᵥ x) = p x`. -/]
def projLoop (hp : IsQuotientCoveringMap p G) {x : E} {g : G} (Γ : Path x (g • x)) :
    FundamentalGroup X (p x) :=
  FundamentalGroup.fromPath (.mk ((Γ.map hp.continuous).cast rfl (hp.map_smul g).symm))

/-- The class of the loop traced by a path of the cover is the class of its projection. -/
@[to_additive /-- The class of the loop traced by a path of the cover is the class of its
projection. -/]
theorem projLoop_toPath (hp : IsQuotientCoveringMap p G) {x : E} {g : G} (Γ : Path x (g • x)) :
    (hp.projLoop Γ).toPath = .mk ((Γ.map hp.continuous).cast rfl (hp.map_smul g).symm) :=
  (rfl)

end Group

/-- **The monodromy of a projected path is its translation.** For a commutative group `G`, the
loop of the base traced by a path of the cover from `x` to `g • x` lifts, from any point `y` of
the fibre through `x`, to a path ending at `g • y`. -/
@[to_additive (attr := simp) /-- **The monodromy of a projected path is its translation.** For a
commutative additive group `G`, the loop of the base traced by a path of the cover from `x` to
`g +ᵥ x` lifts, from any point `y` of the fibre through `x`, to a path ending at `g +ᵥ y`. -/]
theorem monodromy_projLoop [CommGroup G] [MulAction G E] (hp : IsQuotientCoveringMap p G)
    {x : E} {g : G} (Γ : Path x (g • x)) (y : p ⁻¹' {p x}) :
    (hp.isCoveringMap.monodromy (hp.projLoop Γ).toPath y : E) = g • (y : E) := by
  -- `y = h • x`, and the lift from `y` is the translate of `Γ` by `h`, ending at `h • g • x`.
  obtain ⟨h, hh⟩ := hp.apply_eq_iff_mem_orbit.1 y.property
  rw [projLoop_toPath, hp.isCoveringMap.monodromy_eq_apply_one
      (Γ := ⟨fun t ↦ h • Γ t, (hp.continuous_const_smul h).comp Γ.continuous⟩)
      (funext fun t ↦ by simp [hp.map_smul]) (by simpa using hh)]
  simp only [ContinuousMap.coe_mk, Path.target, ← hh, smul_smul, mul_comm]

end IsQuotientCoveringMap

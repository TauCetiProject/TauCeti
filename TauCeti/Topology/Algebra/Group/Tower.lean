/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The topology of the limit of a tower of groups

For a tower of groups `G₀ ← G₁ ← G₂ ← ⋯` whose groups are topological spaces, the limit
`TauCeti.GroupTower.lim` is a subgroup of the product `∏ₙ Gₙ`, and carries the subspace topology of
the product topology. This file records the basic topological properties of this limit: the
coordinate projections are continuous, a map into the limit is continuous exactly when its
coordinates are, so the lift of continuous homomorphisms is continuous, and for Hausdorff groups
and continuous transition maps the limit is closed in the product, hence compact when every group
is compact.

## Main statements

* `TauCeti.GroupTower.continuous_iff`: a map into the limit is continuous exactly when each of its
  coordinates is.
* `TauCeti.GroupTower.continuous_lift`: the lift of continuous homomorphisms is continuous.
* `TauCeti.GroupTower.isClosed_lim`: for Hausdorff groups and continuous transitions, the limit is
  closed in the product.
* `TauCeti.GroupTower.compactSpace_lim`: for compact Hausdorff groups and continuous transitions,
  the limit is compact.
-/

public section

namespace TauCeti.GroupTower

variable {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)] (r : GroupTower G)

/-- A map into the limit is continuous exactly when each of its coordinates is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → r.lim} :
    Continuous f ↔ ∀ n, Continuous fun x ↦ r.proj n (f x) := by
  simp only [continuous_induced_rng, continuous_pi_iff, proj_apply, Function.comp_apply]

/-- The coordinate projections of the limit are continuous. -/
@[continuity, fun_prop]
theorem continuous_proj (n : ℕ) : Continuous (r.proj n) :=
  r.continuous_iff.mp continuous_id n

/-- The lift of continuous homomorphisms into the limit is continuous. -/
theorem continuous_lift {M : Type*} [MulOneClass M] [TopologicalSpace M] (f : ∀ n, M →* G n)
    (hf : ∀ n x, r n (f (n + 1) x) = f n x) (hc : ∀ n, Continuous (f n)) :
    Continuous (r.lift f hf) :=
  (r.continuous_iff).mpr fun n ↦ by simpa using hc n

/-- For Hausdorff groups and continuous transition maps, the compatible families form a closed
subset of the product. -/
theorem isClosed_lim [∀ n, T2Space (G n)] (hr : ∀ n, Continuous (r n)) :
    IsClosed (r.lim : Set (∀ n, G n)) := by
  convert isClosed_iInter fun n ↦
    isClosed_eq ((hr n).comp (continuous_apply (n + 1))) (continuous_apply (A := G) n) using 1
  ext g
  simp

/-- For compact Hausdorff groups and continuous transition maps, the limit is compact. -/
theorem compactSpace_lim [∀ n, T2Space (G n)] [∀ n, CompactSpace (G n)]
    (hr : ∀ n, Continuous (r n)) : CompactSpace r.lim :=
  isCompact_iff_compactSpace.mp (r.isClosed_lim hr).isCompact

end TauCeti.GroupTower

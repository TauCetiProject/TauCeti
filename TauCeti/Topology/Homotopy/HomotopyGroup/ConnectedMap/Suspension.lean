/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Suspension
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# The connectivity of the map of meridians

For a pointed space `(X, x₀)`, the suspension homomorphism `E : πₙ₊₁(X, x₀) → πₙ₊₂(ΣX)`
(`HomotopyGroup.suspension`) is the map induced by the meridians `X → Ω(ΣX)`, `x ↦ (s ↦ [x, s])`
(`TauCeti.ReducedSuspension.meridian`), followed by the loop-space shift
`πₙ₊₁(Ω(ΣX)) ≅ πₙ₊₂(ΣX)`. So if the map of meridians is an `N`-connected map, then `E` is injective
for `n + 1 < N` and surjective for `n + 1 ≤ N` (`HomotopyGroup.injective_suspension`,
`HomotopyGroup.surjective_suspension`). The Freudenthal suspension theorem supplies such an `N`.
In particular `πₙ₊₁(ΣX)` is trivial when `πₙ(X, x₀)` is and the map of meridians is `n`-connected
(`TauCeti.ReducedSuspension.subsingleton_homotopyGroup_succ`).

The connectivity of the map of meridians does not change along a based weak homotopy equivalence
whose suspension is a weak homotopy equivalence, such as a based homeomorphism
(`ContinuousMap.isNConnected_meridian_iff`, `Homeomorph.isNConnected_meridian_iff`).

## Main results

* `ContinuousMap.isNConnected_meridian_iff`, `Homeomorph.isNConnected_meridian_iff`: invariance of
  the connectivity of the map of meridians.
* `HomotopyGroup.injective_suspension`, `HomotopyGroup.surjective_suspension`: the suspension
  homomorphism of a pointed space whose map of meridians is `N`-connected.
* `TauCeti.ReducedSuspension.subsingleton_homotopyGroup_succ`: the vanishing of `πₙ₊₁(ΣX)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.2 (the suspension homomorphism) and Section 4.J.
-/

public section

noncomputable section

open scoped Topology Topology.Homotopy

section Invariance

open TauCeti TauCeti.ReducedSuspension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y} {n : ℕ}

/-- **The connectivity of the map of meridians is preserved by based weak homotopy equivalences
whose suspension is a weak homotopy equivalence.** If a based map `f : X → Y` and its suspension
`Σf` are weak homotopy equivalences, then the map of meridians `X → Ω(ΣX)` is `n`-connected exactly
when `Y → Ω(ΣY)` is. -/
theorem ContinuousMap.isNConnected_meridian_iff (f : C(X, Y)) (hf : f x₀ = y₀)
    (hfw : f.IsWeakHomotopyEquivalence) (hsusp : (map f hf).IsWeakHomotopyEquivalence) :
    (meridian : C(X, Path (basepoint : ReducedSuspension X x₀) basepoint)).IsNConnected n ↔
      (meridian : C(Y, Path (basepoint : ReducedSuspension Y y₀) basepoint)).IsNConnected n :=
  (hfw.isNConnected_iff_of_comp_eq (hsusp.loopMap (map_basepoint f hf))
    (ContinuousMap.ext fun x ↦ Path.ext <| funext fun s ↦ by simp)).symm

/-- A based homeomorphism preserves the connectivity of the map of meridians. -/
theorem Homeomorph.isNConnected_meridian_iff (e : X ≃ₜ Y) (he : e x₀ = y₀) :
    (meridian : C(X, Path (basepoint : ReducedSuspension X x₀) basepoint)).IsNConnected n ↔
      (meridian : C(Y, Path (basepoint : ReducedSuspension Y y₀) basepoint)).IsNConnected n :=
  have h : (congr e he).toContinuousMap = map e.toContinuousMap he :=
    continuousMap_ext fun p ↦ (congr_mk e he p).trans (map_mk e.toContinuousMap he p).symm
  e.toContinuousMap.isNConnected_meridian_iff he e.isWeakHomotopyEquivalence
    (h ▸ (congr e he).isWeakHomotopyEquivalence)

end Invariance

/-- **Suspension raises the vanishing of a homotopy group by one degree**: if the map of meridians
`X → Ω(ΣX)` is `n`-connected and `πₙ(X, x₀)` is trivial, then `πₙ₊₁(ΣX)` is trivial. -/
theorem TauCeti.ReducedSuspension.subsingleton_homotopyGroup_succ {X : Type*} [TopologicalSpace X]
    {x₀ : X} {n : ℕ}
    (h : (meridian : C(X, Path (basepoint : ReducedSuspension X x₀) basepoint)).IsNConnected n)
    (hX : Subsingleton (π_ n X x₀)) :
    Subsingleton (π_ (n + 1) (ReducedSuspension X x₀) basepoint) := by
  rw [← subsingleton_homotopyGroup_loopSpace_iff, ← meridian_basepoint (x₀ := x₀)]
  exact (h.surjective n le_rfl x₀).subsingleton

namespace HomotopyGroup

open TauCeti

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {N n : ℕ}

/-- If the map of meridians `X → Ω(ΣX)` is `N`-connected, the suspension homomorphism
`π_{n+1}(X, x₀) → π_{n+2}(ΣX)` is injective for `n + 1 < N`. -/
theorem injective_suspension
    (h : (ReducedSuspension.meridian :
      C(X, Path (ReducedSuspension.basepoint : ReducedSuspension X x₀) _)).IsNConnected N)
    (hn : n + 1 < N) : Function.Injective (suspension X x₀ n) := by
  rw [suspension_eq_pathLoopSpaceMulEquiv_comp_mapHom]
  exact (pathLoopSpaceMulEquiv n).injective.comp <|
    (injective_map_congr rfl rfl ReducedSuspension.meridian_basepoint).1 (h.injective _ hn x₀)

/-- If the map of meridians `X → Ω(ΣX)` is `N`-connected, the suspension homomorphism
`π_{n+1}(X, x₀) → π_{n+2}(ΣX)` is surjective for `n + 1 ≤ N`. -/
theorem surjective_suspension
    (h : (ReducedSuspension.meridian :
      C(X, Path (ReducedSuspension.basepoint : ReducedSuspension X x₀) _)).IsNConnected N)
    (hn : n + 1 ≤ N) : Function.Surjective (suspension X x₀ n) := by
  rw [suspension_eq_pathLoopSpaceMulEquiv_comp_mapHom]
  exact (pathLoopSpaceMulEquiv n).surjective.comp <|
    (surjective_map_congr rfl rfl ReducedSuspension.meridian_basepoint).1 (h.surjective _ hn x₀)

end HomotopyGroup

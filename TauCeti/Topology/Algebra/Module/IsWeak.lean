/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.IsWeak

/-!
# The weak topology of a pairing as a term

For a pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, `LinearMap.weakTopology B` is the weak topology `σ(E, F)` as
a term of type `TopologicalSpace E`: the topology induced by `x ↦ (y ↦ B x y)` from the product
topology on `F → 𝕜`. Mathlib puts this topology on the type synonym `WeakBilin B`; the unbundled
form lets it be compared with other topologies on `E`. A topology on `E` satisfies Mathlib's class
`LinearMap.IsWeak` exactly when it is `weakTopology B` (`LinearMap.isWeak_iff_eq_weakTopology`), and
it is finer than `weakTopology B` exactly when every `x ↦ B x y` is continuous
(`LinearMap.le_weakTopology_iff`).
-/

public section

open Topology

namespace LinearMap

variable {𝕜 E F : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- The weak topology `σ(E, F)` of a pairing `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`: the coarsest topology on `E`
for which every `x ↦ B x y` is continuous. This is the topology of `WeakBilin B`, as a term. -/
@[instance_reducible]
def weakTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : TopologicalSpace E :=
  .induced (fun x y ↦ B x y) Pi.topologicalSpace

variable (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)

/-- The defining property of `LinearMap.weakTopology`. -/
theorem weakTopology_eq_induced :
    weakTopology B = .induced (fun x y ↦ B x y) Pi.topologicalSpace :=
  (rfl)

/-- The topology `LinearMap.weakTopology B` is the weak topology of `B`. -/
theorem isWeak_weakTopology : B.IsWeak (t := weakTopology B) :=
  let _ := weakTopology B
  ⟨rfl⟩

/-- A topology is the weak topology of `B` in the sense of `LinearMap.IsWeak` if and only if it is
equal to `LinearMap.weakTopology B`. -/
theorem isWeak_iff_eq_weakTopology [t : TopologicalSpace E] :
    B.IsWeak ↔ t = weakTopology B :=
  isWeak_iff B

/-- A topology on `E` is finer than the weak topology `σ(E, F)` if and only if every functional
`x ↦ B x y` is continuous for it. -/
theorem le_weakTopology_iff {t : TopologicalSpace E} :
    t ≤ weakTopology B ↔ ∀ y, Continuous[t, _] fun x ↦ B x y := by
  rw [weakTopology_eq_induced, ← continuous_iff_le_induced, continuous_pi_iff]

end LinearMap

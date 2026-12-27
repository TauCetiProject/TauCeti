/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Products of `n`-connected maps

The homotopy groups of an indexed product are the products of the homotopy groups of the factors
(`HomotopyGroup.piEquiv`), and this identification is natural: the map induced by a product of
maps `∏ᵢ fᵢ : ∏ᵢ Xᵢ → ∏ᵢ Yᵢ` is the product of the maps induced by the `fᵢ`
(`HomotopyGroup.map_piMap`). Path components of a product are also computed coordinatewise.
Hence a product of `n`-connected maps is `n`-connected (`ContinuousMap.IsNConnected.piMap`), for an
index type of any cardinality.

For instance, the coordinatewise inclusion `(CPⁿ)^ι → (CPⁿ⁺¹)^ι` is `(2n + 1)`-connected, since
each factor `CPⁿ → CPⁿ⁺¹` is.

## Main results

* `ContinuousMap.IsNConnected.piMap`: a product of `n`-connected maps is `n`-connected.
-/

public section

namespace ContinuousMap.IsNConnected

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] {f : ∀ i, C(X i, Y i)} {n : ℕ}

/-- **A product of `n`-connected maps is `n`-connected.** If every `fᵢ : Xᵢ → Yᵢ` is `n`-connected,
then so is `∏ᵢ fᵢ : ∏ᵢ Xᵢ → ∏ᵢ Yᵢ`, for an index type of any cardinality: homotopy groups and path
components of products are computed coordinatewise. -/
theorem piMap (hf : ∀ i, (f i).IsNConnected n) : (ContinuousMap.piMap f).IsNConnected n where
  exists_joined y := by
    choose x hx using fun i ↦ (hf i).exists_joined (y i)
    exact ⟨x, Joined.pi hx⟩
  injective k hk x := by
    rw [HomotopyGroup.map_piMap, Equiv.comp_injective, Equiv.injective_comp]
    exact Function.Injective.piMap fun i ↦ (hf i).injective k hk (x i)
  surjective k hk x := by
    rw [HomotopyGroup.map_piMap, Equiv.comp_surjective, Equiv.surjective_comp]
    exact Function.Surjective.piMap fun i ↦ (hf i).surjective k hk (x i)

end ContinuousMap.IsNConnected

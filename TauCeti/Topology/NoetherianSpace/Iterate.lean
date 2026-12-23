/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.NoetherianSpace
import Mathlib.Order.OrderIsoNat

/-!
# Closed self-maps of Noetherian spaces

In a Noetherian space, an injective closed map `f : X → X` that carries a closed set `Z` into
itself carries it onto itself. The images `fⁿ(Z)` form a decreasing sequence of closed sets,
which is eventually constant; from `fⁿ⁺¹(Z) = fⁿ(Z)` injectivity of `fⁿ` gives `f(Z) = Z`.
In particular a translation of a scheme of finite type over a field that moves a closed subset
into itself stabilizes it.

## Main declarations

* `IsClosedMap.image_eq_of_mapsTo_of_noetherianSpace`: `f(Z) = Z`.
* `IsClosedMap.preimage_eq_of_mapsTo_of_noetherianSpace`: `f⁻¹(Z) = Z`.
-/

public section

open Set TopologicalSpace

namespace IsClosedMap

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {f : X → X}

/-- In a Noetherian space, an injective closed self-map carrying a closed set into itself
carries it onto itself. -/
theorem image_eq_of_mapsTo_of_noetherianSpace (hf : IsClosedMap f) (hinj : f.Injective)
    {Z : Set X} (hZ : IsClosed Z) (h : MapsTo f Z Z) : f '' Z = Z := by
  have hcl : ∀ n, IsClosed (f^[n] '' Z) := fun n ↦ by
    induction n with
    | zero => simpa using hZ
    | succ n ih =>
      rw [Function.iterate_succ', image_comp]
      exact hf _ ih
  let c : ℕ → Closeds X := fun n ↦ ⟨f^[n] '' Z, hcl n⟩
  have hc : Antitone c := antitone_nat_of_succ_le fun n ↦ by
    change f^[n + 1] '' Z ⊆ f^[n] '' Z
    rw [Function.iterate_succ, image_comp]
    exact image_mono h.image_subset
  obtain ⟨n, hn⟩ := WellFoundedLT.antitone_chain_condition hc
  have hn' : f^[n] '' (f '' Z) = f^[n] '' Z := by
    rw [← image_comp, ← Function.iterate_succ]
    exact (congrArg SetLike.coe (hn (n + 1) n.le_succ)).symm
  exact image_injective.mpr (hinj.iterate n) hn'

/-- In a Noetherian space, an injective closed self-map carrying a closed set into itself has
that set as its preimage. -/
theorem preimage_eq_of_mapsTo_of_noetherianSpace (hf : IsClosedMap f) (hinj : f.Injective)
    {Z : Set X} (hZ : IsClosed Z) (h : MapsTo f Z Z) : f ⁻¹' Z = Z := by
  conv_lhs => rw [← hf.image_eq_of_mapsTo_of_noetherianSpace hinj hZ h]
  exact hinj.preimage_image Z

end IsClosedMap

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
itself carries it onto itself. Taking images under `f` is a strictly monotone self-map of the
closed sets, so a strict inclusion `f(Z) ⊂ Z` would make the images `fⁿ(Z)` a strictly decreasing
sequence of closed sets, which a Noetherian space does not have.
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
  -- Taking images is a strictly monotone self-map of the closed sets.
  let F : Closeds X → Closeds X := fun C ↦ ⟨f '' C, hf _ C.isClosed⟩
  have hmono : Monotone F := fun _ _ hCD ↦ image_mono hCD
  have hF : StrictMono F := hmono.strictMono_of_injective fun C D hCD ↦
    Closeds.ext (image_injective.mpr hinj (congrArg SetLike.coe hCD))
  -- A strict inclusion `f(Z) ⊂ Z` would give a strictly decreasing sequence of closed sets.
  by_contra hne
  have hlt : F ⟨Z, hZ⟩ < ⟨Z, hZ⟩ :=
    lt_of_le_of_ne (SetLike.coe_subset_coe.mp h.image_subset) fun he ↦ hne (congrArg SetLike.coe he)
  exact not_strictAnti_of_wellFoundedLT _ (hF.strictAnti_iterate_of_map_lt hlt)

/-- In a Noetherian space, an injective closed self-map carrying a closed set into itself has
that set as its preimage. -/
theorem preimage_eq_of_mapsTo_of_noetherianSpace (hf : IsClosedMap f) (hinj : f.Injective)
    {Z : Set X} (hZ : IsClosed Z) (h : MapsTo f Z Z) : f ⁻¹' Z = Z := by
  conv_lhs => rw [← hf.image_eq_of_mapsTo_of_noetherianSpace hinj hZ h]
  exact hinj.preimage_image Z

end IsClosedMap

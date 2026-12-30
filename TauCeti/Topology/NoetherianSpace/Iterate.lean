/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.NoetherianSpace
import Mathlib.Order.OrderIsoNat

/-!
# Closed self-maps of Noetherian spaces

In a Noetherian space, an injective closed map `f : X → X` that carries a closed set `Z` into
itself carries it onto itself. Taking images under `f` is a strictly monotone self-map of the
closed sets, so a strict inclusion `f(Z) ⊂ Z` would make the images `fⁿ(Z)` a strictly decreasing
sequence of closed sets, which a Noetherian space does not have.
In particular, for a group acting by homeomorphisms on a Noetherian space, an element that moves a
closed subset into itself stabilizes it. This applies to the translations of a scheme of finite type
over a field.

## Main declarations

* `IsClosedMap.image_eq_of_mapsTo_of_noetherianSpace`: `f(Z) = Z`.
* `IsClosedMap.preimage_eq_of_mapsTo_of_noetherianSpace`: `f⁻¹(Z) = Z`.
* `IsClosed.mem_stabilizer_iff_mapsTo_of_noetherianSpace`: the stabilizer of a closed set consists
  of the elements that carry it into itself.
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
  have hF : StrictMono F := fun _ _ hCD ↦
    SetLike.coe_ssubset_coe.mp (hinj.image_strictMono (SetLike.coe_ssubset_coe.mpr hCD))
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

open scoped Pointwise in
/-- For a group acting by homeomorphisms on a Noetherian space, an element stabilizes a closed set
as soon as it carries the set into itself. -/
theorem IsClosed.mem_stabilizer_iff_mapsTo_of_noetherianSpace {G X : Type*} [Group G]
    [TopologicalSpace X] [NoetherianSpace X] [MulAction G X] [ContinuousConstSMul G X] {Z : Set X}
    (hZ : IsClosed Z) {g : G} : g ∈ MulAction.stabilizer G Z ↔ MapsTo (g • ·) Z Z := by
  rw [MulAction.mem_stabilizer_set]
  exact ⟨fun h _ hz ↦ (h _).2 hz, fun h ↦ Set.ext_iff.1
    ((isClosedMap_smul g).preimage_eq_of_mapsTo_of_noetherianSpace (MulAction.injective g) hZ h)⟩

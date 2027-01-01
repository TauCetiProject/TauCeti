/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.Opens

/-!
# The maps `x ↦ c x + b` as continuous maps

The dilations and translations of a topological module combine to the maps `x ↦ c x + b`. This file
records them as continuous maps, along which open sets pull back by
`TopologicalSpace.Opens.comap`. The map `x ↦ c x + b` is the dilation `x ↦ c x` followed by the
translation `x ↦ x + b`, which is `TauCeti.smulAddMap 1 b`; the lemmas on `Set.MapsTo` below split a
pullback along `x ↦ c x + b` into these two steps.

## Main declarations

* `TauCeti.smulAddMap`: the continuous map `x ↦ c x + b`.
* `TauCeti.mapsTo_add_right_comap_smulAddMap_one`, `TauCeti.mapsTo_smul_comap_smulAddMap_one`: the
  translation maps `{x | x + b ∈ Ω}` into `Ω`, and the dilation maps into `{x | x + b ∈ Ω}` every
  set which `x ↦ c x + b` maps into `Ω`.
* `TauCeti.coe_comap_smulAddMap`: the preimage of `Ω` under `x ↦ c x + b` as an iterated preimage.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable {R E : Type*} [TopologicalSpace E]

/-- The continuous map `x ↦ c x + b`. -/
def smulAddMap [Add E] [ContinuousAdd E] [SMul R E] [ContinuousConstSMul R E] (c : R) (b : E) :
    C(E, E) :=
  c • ContinuousMap.id E + ContinuousMap.const E b

@[simp]
theorem smulAddMap_apply [Add E] [ContinuousAdd E] [SMul R E] [ContinuousConstSMul R E] (c : R)
    (b x : E) : smulAddMap c b x = c • x + b :=
  (rfl)

/-- The preimage of `Ω` under `x ↦ c x + b` is the preimage under the dilation `x ↦ c x` of the
preimage under the translation `x ↦ x + b`. -/
theorem coe_comap_smulAddMap [Add E] [ContinuousAdd E] [SMul R E] [ContinuousConstSMul R E]
    (Ω : Opens E) (c : R) (b : E) :
    (Opens.comap (smulAddMap c b) Ω : Set E) = (c • ·) ⁻¹' ((· + b) ⁻¹' Ω) := by
  ext x
  simp

variable (R) [Monoid R] [Add E] [ContinuousAdd E] [MulAction R E] [ContinuousConstSMul R E]

/-- The translation `x ↦ x + b` maps `{x | x + b ∈ Ω}` into `Ω`. -/
theorem mapsTo_add_right_comap_smulAddMap_one (Ω : Opens E) (b : E) :
    MapsTo (· + b) (Opens.comap (smulAddMap (1 : R) b) Ω : Set E) Ω :=
  fun x hx => by simpa using hx

variable {R} in
/-- If `x ↦ c x + b` maps `s` into `Ω`, then the dilation `x ↦ c x` maps `s` into
`{x | x + b ∈ Ω}`. -/
theorem mapsTo_smul_comap_smulAddMap_one {Ω : Opens E} {s : Set E} {c : R} {b : E}
    (h : MapsTo (fun x => c • x + b) s Ω) :
    MapsTo (c • ·) s (Opens.comap (smulAddMap (1 : R) b) Ω) :=
  fun x hx => by simpa using h hx

end TauCeti

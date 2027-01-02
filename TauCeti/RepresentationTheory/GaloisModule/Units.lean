/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# The units of a Galois extension as a discrete Galois module

For an integral extension `K` of `k`, the group `Gal(K/k)` with the Krull topology acts smoothly on
the units of `K`: the stabilizer of each unit is open.

## Main results

* `Representation.instIsSmoothOfMulDistribMulActionGalUnits`: the representation of the Galois
  group on the units of an integral extension is smooth.
-/

public section

namespace Representation

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]

/-- The Galois group of an integral extension `K / k` acts smoothly on the units of `K`. -/
instance instIsSmoothOfMulDistribMulActionGalUnits :
    IsSmooth (ofMulDistribMulAction (K ≃ₐ[k] K) Kˣ) := by
  refine ⟨fun a ↦ ?_⟩
  convert a.toMul.stabilizer_isOpen_of_isIntegral (K := k)
    (Algebra.IsIntegral.isIntegral _) using 2
  ext g
  rw [mem_stabilizer, ofMulDistribMulAction_apply_apply, MulAction.mem_stabilizer_iff]
  exact ⟨fun h ↦ congrArg Additive.toMul h, fun h ↦ congrArg Additive.ofMul h⟩

end Representation

end

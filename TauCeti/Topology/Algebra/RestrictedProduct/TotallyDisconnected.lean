/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Restricted products of totally disconnected spaces

A restricted product `Πʳ i, [R i, A i]_[𝓕]` along any filter maps continuously and injectively to
the full product `Π i, R i`, so it is totally disconnected as soon as every factor is.

## Main declarations

* `RestrictedProduct.instTotallyDisconnectedSpace`: a restricted product of totally disconnected
  spaces is totally disconnected.
-/

public section

open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : ∀ i, Set (R i)} {𝓕 : Filter ι}

/-- A restricted product of totally disconnected spaces is totally disconnected. -/
instance instTotallyDisconnectedSpace [∀ i, TopologicalSpace (R i)]
    [∀ i, TotallyDisconnectedSpace (R i)] :
    TotallyDisconnectedSpace (Πʳ i, [R i, A i]_[𝓕]) where
  isTotallyDisconnected_univ := (isTotallyDisconnected_of_image continuous_coe.continuousOn
    DFunLike.coe_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _))

end RestrictedProduct

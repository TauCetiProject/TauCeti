/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean

/-!
# The finite adele ring is totally disconnected

Let `R` be a Dedekind domain with fraction field `K`. The ring of finite adeles `𝔸_K^f` maps
continuously and injectively into the product of the completions `K_v`, each of which is totally
disconnected, so it is totally disconnected. With the instances for matrices, units and subtypes
this applies to groups of finite adelic points such as `GL_n(𝔸_K^f)` and its subgroups.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.instTotallyDisconnectedSpace`: the finite adele ring is totally
  disconnected.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

/-- The finite adele ring is totally disconnected. -/
instance instTotallyDisconnectedSpace {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] : TotallyDisconnectedSpace (FiniteAdeleRing R K) :=
  ⟨isTotallyDisconnected_of_image (f := fun x v ↦ x v)
    RestrictedProduct.continuous_coe.continuousOn DFunLike.coe_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

end IsDedekindDomain.FiniteAdeleRing

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp

/-!
# Finite support on a compact domain

On a compact set local finiteness of the support implies finiteness, without any separation
axiom. Pointwise transformations that preserve zero therefore also have finite support.
-/

public section

namespace Function.locallyFinsuppWithin

variable {X Y : Type*} [TopologicalSpace X] [Zero Y] {U : Set X}

/-- Local finiteness on a compact domain implies finite support, without a separation axiom. -/
theorem finiteSupport_of_isCompact (D : locallyFinsuppWithin U Y) (hU : IsCompact U) :
    D.support.Finite := by
  choose V hV hfin using D.supportLocallyFiniteWithinDomain
  obtain ⟨s, hs⟩ := hU.elim_nhds_subcover' V hV
  refine (s.finite_toSet.biUnion fun x _ ↦ hfin x x.property).subset ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (D.supportWithinDomain hx))
  exact Set.mem_iUnion₂.mpr ⟨y, hy, hxy, hx⟩

/-- A pointwise zero-preserving transformation of a locally finitely supported function
on a compact domain has finite support. -/
theorem hasFiniteSupport_comp_of_isCompact {Z : Type*} [Zero Z] (D : locallyFinsuppWithin U Y)
    (hU : IsCompact U) {f : X → Y → Z} (hf : ∀ x, f x 0 = 0) :
    (fun x ↦ f x (D x)).HasFiniteSupport :=
  (D.finiteSupport_of_isCompact hU).subset <|
    Function.support_subset_iff.mpr fun x hx h₀ ↦ hx (by rw [h₀, hf])

end Function.locallyFinsuppWithin

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Slices of products with a contractible space

For every subset of the first factor, a slice over that subset is homotopy equivalent to its
preimage under the first projection. We record the resulting weak equivalence for restricted maps
(`ContinuousMap.isWeakHomotopyEquivalence_restrict_prodMk`). We also record that a slice
`y ↦ (x, y)` of a product whose first factor is contractible is a weak homotopy equivalence
(`ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id`).
-/

public section

namespace ContinuousMap

/-- A slice of a product with a contractible space is a weak homotopy equivalence over every
subset of the first factor. -/
theorem isWeakHomotopyEquivalence_restrict_prodMk {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] (S : Set X) (y : Y) :
    (⟨fun x ↦ ⟨(x.val, y), x.property⟩, by fun_prop⟩ :
      C(S, (Prod.fst ⁻¹' S : Set (X × Y)))).IsWeakHomotopyEquivalence := by
  let e : S × Y ≃ₜ (Prod.fst ⁻¹' S : Set (X × Y)) :=
    (Homeomorph.Set.preimageFst S).symm
  have he : (⟨fun x ↦ ⟨(x.val, y), x.property⟩, by fun_prop⟩ :
      C(S, (Prod.fst ⁻¹' S : Set (X × Y)))) =
        e.toContinuousMap.comp (HomotopyEquiv.prodContractibleAt S y).toFun :=
    ContinuousMap.ext fun x ↦ (congrArg e (HomotopyEquiv.prodContractibleAt_apply y x)).symm
  rw [he]
  exact e.isWeakHomotopyEquivalence.comp
    (HomotopyEquiv.prodContractibleAt S y).isWeakHomotopyEquivalence

/-- If `X` is contractible, the slice `y ↦ (x, y) : Y → X × Y` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_const_prodMk_id {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] (x : X) :
    ((const Y x).prodMk (.id Y)).IsWeakHomotopyEquivalence := by
  convert ((HomotopyEquiv.prodContractibleAt Y x).trans
    (Homeomorph.prodComm Y X).toHomotopyEquiv).isWeakHomotopyEquivalence using 1
  ext : 1
  simp

end ContinuousMap

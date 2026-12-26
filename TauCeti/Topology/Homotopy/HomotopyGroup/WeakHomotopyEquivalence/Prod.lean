/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic

/-!
# Slices of products with a contractible space

For every subset of the first factor, a slice over that subset is homotopy equivalent to its
preimage under the first projection. We record the resulting weak equivalence for restricted maps.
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
    { toFun := fun z ↦ ⟨(z.1.val, z.2), z.1.property⟩
      invFun := fun z ↦ (⟨z.val.1, z.property⟩, z.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have he : (⟨fun x ↦ ⟨(x.val, y), x.property⟩, by fun_prop⟩ :
      C(S, (Prod.fst ⁻¹' S : Set (X × Y)))) =
        e.toContinuousMap.comp (HomotopyEquiv.prodContractibleAt S y).toFun :=
    ContinuousMap.ext fun x ↦ (congrArg e (HomotopyEquiv.prodContractibleAt_apply y x)).symm
  rw [he]
  exact e.isWeakHomotopyEquivalence.comp
    (HomotopyEquiv.prodContractibleAt S y).isWeakHomotopyEquivalence

end ContinuousMap

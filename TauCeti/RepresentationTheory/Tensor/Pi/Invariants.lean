/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Tensor.Pi.External
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Map
import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic

/-!
# Invariants of external tensor products

For a finite family of representations `ρ i` of groups `G i` on vector spaces `V i`, the invariants
of `∏ i, G i` in the external tensor product `⨂ i, V i` are the tensor product of the invariants of
the factors (`Representation.invariants_piExternalTensor`). The vector spaces may be
infinite-dimensional, and nothing is assumed about the groups or the characteristic.

The proof contracts an invariant tensor with linear functionals in all slots but one. The result is
an invariant vector of the remaining factor, so the tensor is not changed by applying in that slot
a linear projection of `V i` onto its invariants.

## Main results

* `Representation.invariants_piExternalTensor`: the invariants of an external tensor product.
* `Representation.piTensorProductInvariantsEquiv`: the same as a linear equivalence.
-/

public section

noncomputable section

open scoped TensorProduct

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

namespace TauCeti.PiTensorProduct

open _root_.PiTensorProduct

/-- A tensor fixed by a group acting in the slot `i` is fixed by every endomorphism of `V i` that is
the identity on the invariants. -/
private theorem map_update_eq_self [DecidableEq ι] {x : ⨂[k] i, V i} {i : ι} {G : Type*} [Group G]
    (ρ : Representation k G (V i))
    (hx : ∀ g, PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (ρ g)) x = x)
    {p : Module.End k (V i)} (hp : ∀ v ∈ ρ.invariants, p v = v) :
    PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i p) x = x := by
  refine eq_of_forall_dualDistrib_eq fun φ ↦ ?_
  have := Fintype.ofFinite ι
  have hv : contractExcept φ i x ∈ ρ.invariants := fun g ↦ by
    rw [← contractExcept_map_update, hx]
  rw [← Function.update_eq_self i φ, ← apply_contractExcept, ← apply_contractExcept,
    contractExcept_map_update, hp _ hv]

end TauCeti.PiTensorProduct

namespace Representation

open PiTensorProduct TauCeti.PiTensorProduct

variable {G : ι → Type*} [∀ i, Group (G i)] (ρ : ∀ i, Representation k (G i) (V i))

/-- **The invariants of an external tensor product** of a finite family of representations over a
field are the tensor product of the invariants of the factors. -/
theorem invariants_piExternalTensor : (piExternalTensor ρ).invariants =
    LinearMap.range (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · choose q hq using fun i ↦ (ρ i).invariants.subtype.exists_leftInverse_of_injective
      (ρ i).invariants.ker_subtype
    let p (i : ι) : Module.End k (V i) := (ρ i).invariants.subtype ∘ₗ q i
    have hp (i : ι) (v : V i) (hv : v ∈ (ρ i).invariants) : p i v = v :=
      congrArg Subtype.val (LinearMap.congr_fun (hq i) ⟨v, hv⟩)
    -- Applying the projections `p i` in all the slots does not change `x`.
    have key : PiTensorProduct.map p x = x :=
      mapsTo_map_of_mapsTo_map_update (P := {x}) (fun i ↦ Set.mapsTo_singleton.2 <|
        map_update_eq_self (ρ i) (fun g ↦ by
          rw [← piExternalTensor_mulSingle]
          exact hx (Pi.mulSingle i g)) (hp i)) rfl
    refine ⟨PiTensorProduct.map q x, ?_⟩
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    exact key
  · rintro _ ⟨y, rfl⟩ g
    rw [piExternalTensor_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    congr 2
    funext i
    ext v
    exact v.property (g i)

/-- **The invariants of an external tensor product**, as a linear equivalence from the tensor
product of the invariants of the factors. -/
def piTensorProductInvariantsEquiv :
    (⨂[k] i, (ρ i).invariants) ≃ₗ[k] (piExternalTensor ρ).invariants :=
  (LinearEquiv.ofInjective (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) (by
    choose q hq using fun i ↦ (ρ i).invariants.subtype.exists_leftInverse_of_injective
      (ρ i).invariants.ker_subtype
    exact Function.LeftInverse.injective <|
      TauCeti.PiTensorProduct.map_map_of_leftInverse fun i ↦ LinearMap.congr_fun (hq i))).trans
    (LinearEquiv.ofEq _ _ (invariants_piExternalTensor ρ).symm)

/-- The equivalence is the tensor product of the inclusions of the invariants. -/
@[simp]
theorem coe_piTensorProductInvariantsEquiv (x : ⨂[k] i, (ρ i).invariants) :
    (piTensorProductInvariantsEquiv ρ x : ⨂[k] i, V i) =
      PiTensorProduct.map (fun i ↦ (ρ i).invariants.subtype) x :=
  (rfl)

end Representation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.Dynamics.WanderingSet

/-!
# The translates of an open by the powers of a homeomorphism

For a homeomorphism `e` of a topological space and an open `V`, this file defines the translates
`e⁻ᵏ V` as opens, for integers `k`. They are pairwise disjoint if `V` is a wandering open.

## Main definitions

* `Homeomorph.opensTranslate`: the translate `e⁻ᵏ V` of an open `V`.

## Main results

* `TauCeti.IsWanderingOpen.disjoint_opensTranslate`: the translates of a wandering open are
  disjoint.
-/

public section

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {e : X ≃ₜ X} {V W : Opens X}

namespace Homeomorph

/-- The translate `e⁻ᵏ V` of an open `V` by a power of a homeomorphism `e`. -/
def opensTranslate (e : X ≃ₜ X) (V : Opens X) (k : ℤ) : Opens X :=
  ⟨⇑(e ^ k) ⁻¹' V, V.isOpen.preimage (e ^ k).continuous⟩

@[simp]
theorem coe_opensTranslate (k : ℤ) : (e.opensTranslate V k : Set X) = ⇑(e ^ k) ⁻¹' V :=
  (rfl)

@[simp]
theorem mem_opensTranslate {k : ℤ} {x : X} : x ∈ e.opensTranslate V k ↔ (e ^ k) x ∈ V :=
  Iff.rfl

@[simp]
theorem opensTranslate_zero : e.opensTranslate V 0 = V := by
  ext x
  simp

/-- The translates of `V` lie in their union `W`. -/
theorem opensTranslate_le (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ) :
    e.opensTranslate V k ≤ W :=
  (Set.subset_iUnion (fun k : ℤ ↦ ⇑(e ^ k) ⁻¹' (V : Set X)) k).trans hW.ge

/-- The union `W` of the translates of `V` is their supremum. -/
theorem iSup_opensTranslate_eq (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    ⨆ k, e.opensTranslate V k = W :=
  Opens.ext (by simp [hW])

end Homeomorph

/-- The translates of a wandering open are pairwise disjoint. -/
theorem TauCeti.IsWanderingOpen.disjoint_opensTranslate (hV : TauCeti.IsWanderingOpen e V) {i j : ℤ}
    (hij : i ≠ j) : Disjoint (e.opensTranslate V i) (e.opensTranslate V j) := by
  rw [← Opens.coe_disjoint]
  simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using
    (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)

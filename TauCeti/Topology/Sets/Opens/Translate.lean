/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Dynamics.WanderingSet

import TauCeti.CategoryTheory.Sites.IsSheafForTrans

/-!
# The translates of an open by the powers of a homeomorphism

For a homeomorphism `e` of a topological space and an open `V`, this file defines the translates
`e⁻ᵏ V` as opens, for integers `k`. The homeomorphism permutes them, they cover their union, and
they are pairwise disjoint if `V` is a wandering open.

## Main definitions

* `Homeomorph.opensTranslate`: the translate `e⁻ᵏ V` of an open `V`.

## Main results

* `TauCeti.IsWanderingOpen.disjoint_opensTranslate`: the translates of a wandering open are
  disjoint.
* `Homeomorph.ofArrows_opensTranslate_mem`: the translates of an open cover their union.
* `TopCat.opensMap_obj_opensTranslate`: the preimage of a translate under `e` is the next one.
-/

public section

open CategoryTheory TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X] {e : X ≃ₜ X} {V W : Opens X}

namespace Homeomorph

/-- The translate `e⁻ᵏ V` of an open `V` by a power of a homeomorphism `e`. -/
abbrev opensTranslate (e : X ≃ₜ X) (V : Opens X) (k : ℤ) : Opens X :=
  Opens.comap (e ^ k).toContinuousMap V

@[simp]
theorem opensTranslate_zero : e.opensTranslate V 0 = V :=
  Opens.ext (by simp)

/-- The translates of `V` lie in their union `W`. -/
theorem opensTranslate_le (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) (k : ℤ) :
    e.opensTranslate V k ≤ W :=
  (Set.subset_iUnion (fun k : ℤ ↦ ⇑(e ^ k) ⁻¹' (V : Set X)) k).trans hW.ge

/-- The union `W` of the translates of `V` is their supremum. -/
theorem iSup_opensTranslate_eq (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    ⨆ k, e.opensTranslate V k = W :=
  Opens.ext (by simp [hW])

/-- The translates of `V` cover their union `W`. -/
theorem ofArrows_opensTranslate_mem (hW : (W : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V) :
    Sieve.ofArrows _ (fun k ↦ homOfLE (opensTranslate_le hW k)) ∈
      Opens.grothendieckTopology _ W :=
  (TauCeti.TopologicalSpace.Opens.ofArrows_mem_grothendieckTopology_iff _).mpr fun _ hx ↦
    Opens.mem_iSup.mp ((iSup_opensTranslate_eq hW).ge hx)

end Homeomorph

/-- The translates of a wandering open are pairwise disjoint. -/
theorem TauCeti.IsWanderingOpen.disjoint_opensTranslate (hV : TauCeti.IsWanderingOpen e V) {i j : ℤ}
    (hij : i ≠ j) : Disjoint (e.opensTranslate V i) (e.opensTranslate V j) := by
  rw [← Opens.coe_disjoint]
  simpa [Function.onFun, zpow_neg, ← Homeomorph.inv_def, Homeomorph.image_symm] using
    (e.isWanderingOpen_iff_pairwise_disjoint_zpow.mp hV).2 (neg_injective.ne hij)

/-- The preimage of `e⁻ᵏ V` under `e` is `e⁻⁽ᵏ⁺¹⁾ V`. -/
theorem TopCat.opensMap_obj_opensTranslate {X : TopCat.{u}} {φ : X ⟶ X} {e : X ≃ₜ X} {V : Opens X}
    (he : ⇑φ = e) (k : ℤ) :
    (Opens.map φ).obj (e.opensTranslate V k) = e.opensTranslate V (k + 1) := by
  ext x
  simp [he, zpow_add_one]

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Weak homotopy equivalences and products

The product of two weak homotopy equivalences is a weak homotopy equivalence
(`ContinuousMap.IsWeakHomotopyEquivalence.prodMap`), because the homotopy groups of a product are
the products of the homotopy groups.

The rest of the file is about slices of products with a contractible space. For every subset of the
first factor, a slice over that subset is homotopy equivalent to its preimage under the first
projection. We record the resulting weak equivalence for restricted maps
(`ContinuousMap.isWeakHomotopyEquivalence_restrict_prodMk`). We also record that a slice
`y ↦ (x, y)` of a product whose first factor is contractible is a weak homotopy equivalence
(`ContinuousMap.isWeakHomotopyEquivalence_const_prodMk_id`).
-/

public section

namespace ContinuousMap

/-- **The product of two weak homotopy equivalences is a weak homotopy equivalence.** -/
theorem IsWeakHomotopyEquivalence.prodMap {X Y X' Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {f : C(X, Y)} {g : C(X', Y')}
    (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence) :
    (f.prodMap g).IsWeakHomotopyEquivalence where
  exists_joined y := by
    obtain ⟨x, hx⟩ := hf.exists_joined y.1
    obtain ⟨x', hx'⟩ := hg.exists_joined y.2
    exact ⟨(x, x'), hx.prod hx'⟩
  bijective n x := by
    have h : HomotopyGroup.map (N := Fin n) (f.prodMap g) (rfl : f.prodMap g x = f.prodMap g x) =
        (HomotopyGroup.prodEquiv (f x.1) (g x.2)).symm ∘
          Prod.map (HomotopyGroup.map f rfl) (HomotopyGroup.map g rfl) ∘
            HomotopyGroup.prodEquiv x.1 x.2 := by
      funext a
      have ha := (congrArg (fun b ↦ (HomotopyGroup.prodEquiv (f x.1) (g x.2)).symm
        (Prod.map (HomotopyGroup.map f rfl) (HomotopyGroup.map g rfl) b))
          (HomotopyGroup.prodEquiv_apply x.1 x.2 a)).trans
            (HomotopyGroup.prodEquiv_symm_apply (f x.1) (g x.2) _)
      exact ((HomotopyGroup.map_prodMk (f.comp .fst) (g.comp .snd) rfl rfl a).trans
        (congrArg₂ HomotopyGroup.prod (HomotopyGroup.map_comp_apply f rfl .fst rfl a).symm
          (HomotopyGroup.map_comp_apply g rfl .snd rfl a).symm)).trans ha.symm
    rw [h]
    exact (Equiv.bijective _).comp (((hf.bijective n x.1).prodMap (hg.bijective n x.2)).comp
      (Equiv.bijective _))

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

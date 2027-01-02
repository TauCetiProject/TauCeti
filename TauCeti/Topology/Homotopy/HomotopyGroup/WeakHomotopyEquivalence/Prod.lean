/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.Homeomorph.Prod
import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

/-!
# Weak homotopy equivalences and products

The product of two weak homotopy equivalences is a weak homotopy equivalence
(`ContinuousMap.IsWeakHomotopyEquivalence.prodMap`), because the homotopy groups of a product are
the products of the homotopy groups. In particular, if `f` restricts to a weak homotopy equivalence
`A → B`, then `f × id` restricts to a weak homotopy equivalence `A × Z → B × Z`
(`ContinuousMap.IsWeakHomotopyEquivalence.mapsToRestrict_prod_univ`).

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
    have h : HomotopyGroup.prodEquiv (f x.1) (g x.2) ∘
          HomotopyGroup.map (N := Fin n) (f.prodMap g) (rfl : f.prodMap g x = f.prodMap g x) =
        Prod.map (HomotopyGroup.map f rfl) (HomotopyGroup.map g rfl) ∘
          HomotopyGroup.prodEquiv x.1 x.2 := by
      funext a
      rw [Function.comp_apply, Function.comp_apply, HomotopyGroup.prodEquiv_apply,
        HomotopyGroup.prodEquiv_apply]
      refine Prod.ext ?_ ?_
      · exact (HomotopyGroup.map_comp_apply .fst rfl (f.prodMap g) rfl a).trans
          (HomotopyGroup.map_comp_apply f rfl .fst rfl a).symm
      · exact (HomotopyGroup.map_comp_apply .snd rfl (f.prodMap g) rfl a).trans
          (HomotopyGroup.map_comp_apply g rfl .snd rfl a).symm
    have hb := ((hf.bijective n x.1).prodMap (hg.bijective n x.2)).comp
      (HomotopyGroup.prodEquiv x.1 x.2).bijective
    exact (Equiv.comp_bijective _ (HomotopyGroup.prodEquiv (f x.1) (g x.2))).1 (h ▸ hb)

/-- The subspace `A × Z` of `X × Z` is the product of `A` and `Z`. -/
private def prodUnivHomeomorph {X : Type*} [TopologicalSpace X] (A : Set X) (Z : Type*)
    [TopologicalSpace Z] : ↥(A ×ˢ (Set.univ : Set Z)) ≃ₜ A × Z :=
  (Homeomorph.Set.prod A .univ).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ Z))

/-- If `f` restricts to a weak homotopy equivalence `A → B`, then `f × id` restricts to a weak
homotopy equivalence `A × Z → B × Z`. -/
theorem IsWeakHomotopyEquivalence.mapsToRestrict_prod_univ {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {A : Set X} {B : Set Y} {hf : Set.MapsTo f A B}
    (wf : (f.mapsToRestrict hf).IsWeakHomotopyEquivalence) (Z : Type*) [TopologicalSpace Z]
    (h : Set.MapsTo (f.prodMap (.id Z)) (A ×ˢ (Set.univ : Set Z)) (B ×ˢ (Set.univ : Set Z))) :
    ((f.prodMap (.id Z)).mapsToRestrict h).IsWeakHomotopyEquivalence := by
  refine (Homeomorph.isWeakHomotopyEquivalence_comp_comp_iff (prodUnivHomeomorph A Z).symm
    (prodUnivHomeomorph B Z) _).1 ?_
  convert wf.prodMap (.id (X := Z)) using 1
  ext1 p
  have hp := (f.prodMap (.id Z)).coe_mapsToRestrict_apply h ((prodUnivHomeomorph A Z).symm p)
  exact Prod.ext (Subtype.ext ((congrArg Prod.fst hp).trans
    (f.coe_mapsToRestrict_apply hf p.1).symm)) (congrArg Prod.snd hp :)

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

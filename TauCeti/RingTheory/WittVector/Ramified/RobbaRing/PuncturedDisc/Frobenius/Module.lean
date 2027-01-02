/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.IterateColimit
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Reversal
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.FrobeniusModule

/-!
# Frobenius modules over the Robba ring and over punctured discs

Let `ℛ` be the relative Robba ring, the union of the rings `B_(0,r]` of functions on the punctured
relative period discs with exponents in `(0, r]`, for `r > 0`. The Frobenius `φ` of `ℛ` is an
automorphism that maps `B_(0,q r]` onto `B_(0,r]`. So `φ` need not preserve `B_(0,r]`, but
its inverse does: `φ⁻¹` maps `B_(0,r]` into `B_(0,q r] ⊆ B_(0,r]`.

This file shows that a finite projective Frobenius module over `ℛ` is the same as a finite
projective module `M` over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M`, for each `r > 0`. Since
`φ⁻¹ : B_(0,r] → B_(0,r]` is restriction to `B_(0,r/q]` followed by the isomorphism
`φ⁻¹ : B_(0,r/q] ≅ B_(0,r]`, this is an isomorphism over `B_(0,r/q]` between the Frobenius pullback
of `M` and the restriction of `M`. Thus every Frobenius module over `ℛ` extends, uniquely and
compatibly with morphisms, tensor products and exact sequences, to the punctured disc of each
radius.

The reason is that the powers of `φ⁻¹` multiply exponents by powers of `q`, so they carry each
element of `ℛ` into `B_(0,r]`. Hence `B_(0,r]` and `ℛ` have the same colimit along `φ⁻¹`
(`TauCeti.RamifiedWittVector.ExtendedRobbaRing.iterateColimitMap_bijective`), and
`TauCeti.FrobeniusModuleCat.isEquivalence_extendScalarsFiniteProjective_of_bijective` applies.

## Main definitions

* `TauCeti.RamifiedWittVector.PuncturedDiscFrobeniusModule`: the category of finite projective
  modules over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M`.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleFunctor`: base change to `ℛ`, a braided
  monoidal functor to the category of finite projective Frobenius modules over `ℛ`.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleEquivalence`: this functor as an
  equivalence.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleFunctorRestrictIso`: the monoidal
  compatibility of these functors for different radii.

## Main results

* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusModuleFunctor_obj_frobenius_oneTmul_frobenius`:
  the Frobenius over `ℛ` sends `1 ⊗ F m` to `1 ⊗ m`, where `F` is the operator over `φ⁻¹`.
* `TauCeti.RamifiedWittVector.isEquivalence_extendScalarsFiniteProjective_extendedRobbaRingOf`,
  `TauCeti.RamifiedWittVector.isEquivalence_extendScalarsFiniteProjective_puncturedDiscRestrict`:
  base change from `B_(0,r]` to `ℛ`, and to a smaller punctured disc, is an equivalence.
* `shortExact_map_extendScalarsFiniteProjective_extendedRobbaRingOf_map_ι_forget_iff`,
  `shortExact_map_puncturedDiscFrobeniusModuleFunctor_map_ι_forget_iff`: base change from `B_(0,r]`
  to `ℛ`, and the equivalence above, preserve and reflect short exact sequences of underlying
  modules.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1 for the rings, and Theorem 6.3.12 for the comparison of Frobenius modules over
  the Robba ring with those over the rings of annuli.
-/

public section

namespace TauCeti.RamifiedWittVector

open CategoryTheory IsLocalRing FrobeniusModuleCat

universe u

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type u}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) {r r' : ℝ}

/-! ### Frobenius modules over a punctured disc -/

/-- The category of finite projective modules `M` over `B_(0,r]` with an isomorphism
`(φ⁻¹)^* M ≅ M`. Equivalently, over `B_(0,r/q]` the Frobenius pullback of `M` is identified with the
restriction of `M`. -/
abbrev PuncturedDiscFrobeniusModule (hr : 0 < r) :=
  (isFiniteProjective
    (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr))).FullSubcategory

/-- **Base change from `B_(0,r]` to `ℛ` is an equivalence** on finite projective modules with an
isomorphism `(φ⁻¹)^* M ≅ M`, for every `r > 0`. -/
theorem isEquivalence_extendScalarsFiniteProjective_extendedRobbaRingOf (hr : 0 < r) :
    (extendScalarsFiniteProjective _
      (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr)).IsEquivalence :=
  isEquivalence_extendScalarsFiniteProjective_of_bijective _
    (ExtendedRobbaRing.iterateColimitMap_bijective hpow hπ hc hr)

/-- **From Frobenius modules over `B_(0,r]` to Frobenius modules over `ℛ`**: a module `M` over
`B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M` goes to its base change to `ℛ`, with the Frobenius
inverse to the one induced by `φ⁻¹`. It is a braided monoidal functor. -/
noncomputable abbrev puncturedDiscFrobeniusModuleFunctor (hr : 0 < r) :
    PuncturedDiscFrobeniusModule hpow hπ hc hr ⥤ ExtendedRobbaFrobeniusModule hpow hπ hc :=
  extendScalarsFiniteProjective _
      (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr) ⋙
    reverseFiniteProjectiveInverse (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv

-- In the next two instances, the ring homomorphism underlying the ring equivalence `φ` is the one
-- underlying the algebra equivalence `φ` only after unfolding, so that instance search needs help.
instance (hr : 0 < r) : (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr).IsEquivalence :=
  have := isEquivalence_extendScalarsFiniteProjective_extendedRobbaRingOf hpow hπ hc hr
  have : (reverseFiniteProjectiveInverse
    (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).IsEquivalence := inferInstance
  Functor.isEquivalence_trans (extendScalarsFiniteProjective _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))
      (reverseFiniteProjectiveInverse (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv)

/-- Passage from Frobenius modules over `B_(0,r]` to Frobenius modules over `ℛ` is braided
monoidal. -/
noncomputable instance (hr : 0 < r) :
    (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr).Braided :=
  inferInstanceAs (extendScalarsFiniteProjective _
      (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr) ⋙
    reverseFiniteProjectiveInverse
      (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv).Braided

-- `simp↓`: `reverseFiniteProjectiveInverse_obj_frobenius_apply` would otherwise rewrite first.
/-- The Frobenius of the base change of `M` to `ℛ` inverts the operator `F` of `M` that lies over
`φ⁻¹`: it sends `1 ⊗ F m` to `1 ⊗ m`. -/
@[simp↓]
theorem puncturedDiscFrobeniusModuleFunctor_obj_frobenius_oneTmul_frobenius (hr : 0 < r)
    (M : PuncturedDiscFrobeniusModule hpow hπ hc hr) (m : M.obj.carrier) :
    ((puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr).obj M).obj.frobenius
        (ModuleCat.ExtendScalars.oneTmul
          (RingHomClass.toRingHom (ExtendedRobbaRing.of hpow hπ hc hr)) M.obj.carrier
            (M.obj.frobenius m)) =
      ModuleCat.ExtendScalars.oneTmul
        (RingHomClass.toRingHom (ExtendedRobbaRing.of hpow hπ hc hr)) M.obj.carrier m := by
  -- The base change `N.obj` is `(extendScalars _ _).obj M.obj` by definition, and the ring
  -- homomorphisms underlying `φ` as an algebra and as a ring equivalence agree only after
  -- unfolding. So the steps are chained with `Eq.trans`.
  let N := (extendScalarsFiniteProjective _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr)).obj M
  refine (reverseFiniteProjectiveInverse_obj_frobenius_apply
    (σ := (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv) N _).trans ?_
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact ((FrobeniusModuleCat.frobeniusEquiv_apply _ _).trans
    (extendScalars_frobenius_oneTmul _ _ M.obj m)).symm

/-- **Frobenius modules over `ℛ` are Frobenius modules over the punctured disc of any radius.** The
equivalence sends a module `M` over `B_(0,r]` with an isomorphism `(φ⁻¹)^* M ≅ M` to its base change
to `ℛ`, with the Frobenius inverse to the one induced by `φ⁻¹`. -/
noncomputable def puncturedDiscFrobeniusModuleEquivalence (hr : 0 < r) :
    PuncturedDiscFrobeniusModule hpow hπ hc hr ≌ ExtendedRobbaFrobeniusModule hpow hπ hc :=
  (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr).asEquivalence

/-- The functor of `puncturedDiscFrobeniusModuleEquivalence` is base change to `ℛ` followed by
passage to the inverse Frobenius. -/
@[simp]
theorem puncturedDiscFrobeniusModuleEquivalence_functor (hr : 0 < r) :
    (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr).functor =
      puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr := (rfl)

/-- The equivalence between Frobenius modules over `B_(0,r]` and over `ℛ` is braided monoidal. -/
noncomputable instance (hr : 0 < r) :
    (puncturedDiscFrobeniusModuleEquivalence hpow hπ hc hr).functor.Braided :=
  -- The functor is this one by `puncturedDiscFrobeniusModuleEquivalence_functor`.
  inferInstanceAs (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr).Braided

/-- Base change from `B_(0,r]` to `ℛ` preserves and reflects the short exact sequences of finite
projective Frobenius modules. -/
theorem shortExact_map_extendScalarsFiniteProjective_extendedRobbaRingOf_map_ι_forget_iff
    (hr : 0 < r) (T : ShortComplex (PuncturedDiscFrobeniusModule hpow hπ hc hr)) :
    ((T.map (extendScalarsFiniteProjective _
      (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))).map
        (ObjectProperty.ι _ ⋙ forget _)).ShortExact ↔
      (T.map (ObjectProperty.ι _ ⋙ forget _)).ShortExact :=
  shortExact_map_extendScalarsFiniteProjective_map_ι_forget_iff _
    (ExtendedRobbaRing.iterateColimitMap_bijective hpow hπ hc hr) T

/-- **Passage from Frobenius modules over `B_(0,r]` to Frobenius modules over `ℛ` is exact in both
directions**: this equivalence preserves and reflects short exact sequences of underlying
modules. -/
theorem shortExact_map_puncturedDiscFrobeniusModuleFunctor_map_ι_forget_iff (hr : 0 < r)
    (T : ShortComplex (PuncturedDiscFrobeniusModule hpow hπ hc hr)) :
    ((T.map (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr)).map
        (ObjectProperty.ι _ ⋙ forget _)).ShortExact ↔
      (T.map (ObjectProperty.ι _ ⋙ forget _)).ShortExact :=
  -- Passage to the inverse Frobenius does not change the underlying modules.
  (ShortComplex.shortExact_iff_of_iso ((T.map (extendScalarsFiniteProjective _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr))).mapNatIso
      (reverseFiniteProjectiveInverseCompForgetIso
        (σ := (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv)))).trans
    (shortExact_map_extendScalarsFiniteProjective_extendedRobbaRingOf_map_ι_forget_iff
      hpow hπ hc hr T)

/-! ### Change of the radius -/

section Restrict

variable (hr' : 0 < r') (h : r' ≤ r)

/-- The functors `puncturedDiscFrobeniusModuleFunctor`, and so the equivalences
`puncturedDiscFrobeniusModuleEquivalence`, for different radii are compatible with restriction to a
smaller punctured disc. -/
noncomputable def puncturedDiscFrobeniusModuleFunctorRestrictIso :
    extendScalarsFiniteProjective _
        (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h) ⋙
      puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr' ≅
        puncturedDiscFrobeniusModuleFunctor hpow hπ hc (hr'.trans_le h) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendScalarsFiniteProjectiveComp' _ _ _ _ _
      (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm).symm
      (reverseFiniteProjectiveInverse (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv)

/-- On underlying modules, `puncturedDiscFrobeniusModuleFunctorRestrictIso` is the canonical
isomorphism `ℛ ⊗ (B_(0,r'] ⊗ M) ≅ ℛ ⊗ M`. -/
@[simp]
theorem puncturedDiscFrobeniusModuleFunctorRestrictIso_hom_app_hom_hom_f
    (M : PuncturedDiscFrobeniusModule hpow hπ hc (hr'.trans_le h)) :
    ((puncturedDiscFrobeniusModuleFunctorRestrictIso hpow hπ hc hr' h).hom.app M).hom.hom.f =
      (ModuleCat.extendScalarsComp' _ _ _
        (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm).inv.app
          M.obj.carrier := by
  -- The component is the associator, an identity, composed with the reversal of a component of
  -- `extendScalarsFiniteProjectiveComp'`. Reversal keeps the underlying module maps by definition.
  refine (Category.id_comp _).trans ?_
  exact (congrArg (fun k ↦ k.hom.f) (extendScalarsFiniteProjectiveComp'_inv_app_hom _
    (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h) _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr') _
    (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm M)).trans
      (extendScalarsComp'_inv_app_hom_f ..)

/-- On underlying modules, the inverse of `puncturedDiscFrobeniusModuleFunctorRestrictIso` is the
canonical isomorphism `ℛ ⊗ M ≅ ℛ ⊗ (B_(0,r'] ⊗ M)`. -/
@[simp]
theorem puncturedDiscFrobeniusModuleFunctorRestrictIso_inv_app_hom_hom_f
    (M : PuncturedDiscFrobeniusModule hpow hπ hc (hr'.trans_le h)) :
    ((puncturedDiscFrobeniusModuleFunctorRestrictIso hpow hπ hc hr' h).inv.app M).hom.hom.f =
      (ModuleCat.extendScalarsComp' _ _ _
        (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm).hom.app
          M.obj.carrier := by
  -- The component is the associator, an identity, composed with the reversal of a component of
  -- `extendScalarsFiniteProjectiveComp'`. Reversal keeps the underlying module maps by definition.
  refine (Category.comp_id _).trans ?_
  exact (congrArg (fun k ↦ k.hom.f) (extendScalarsFiniteProjectiveComp'_hom_app_hom _
    (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h) _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr') _
    (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm M)).trans
      (extendScalarsComp'_hom_app_hom_f ..)

/-- The compatibility of `puncturedDiscFrobeniusModuleFunctor` with restriction to a smaller
punctured disc is monoidal. -/
instance isMonoidal_puncturedDiscFrobeniusModuleFunctorRestrictIso :
    NatTrans.IsMonoidal
      (puncturedDiscFrobeniusModuleFunctorRestrictIso hpow hπ hc hr' h).hom := by
  let c := extendScalarsFiniteProjectiveComp' _
    (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h) _
    (ExtendedRobbaRing.of_comp_puncturedDiscFrobeniusInv hpow hπ hc hr') _
    (ExtendedRobbaRing.of_comp_puncturedDiscRestrict hpow hπ hc hr' h).symm
  let ρ := reverseFiniteProjectiveInverse (ExtendedRobbaRing.frobeniusEquiv hpow hπ hc).toRingEquiv
  have : NatTrans.IsMonoidal (Functor.isoWhiskerRight c.symm ρ).hom :=
    NatTrans.IsMonoidal.whiskerRight c.symm.hom
  -- By definition, `puncturedDiscFrobeniusModuleFunctorRestrictIso` is the inverse associator
  -- followed by the whiskering of `c.symm` with `ρ`. Unfolding it does not suffice for instance
  -- search: there the functor between the two factors is written in two ways, which agree only
  -- after unfolding the ring homomorphism underlying `φ`. So the composite is restated.
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ _ ρ).symm ≪≫ Functor.isoWhiskerRight c.symm ρ).hom)

/-- **Restriction to a smaller punctured disc is an equivalence** on finite projective modules with
an isomorphism `(φ⁻¹)^* M ≅ M`. -/
theorem isEquivalence_extendScalarsFiniteProjective_puncturedDiscRestrict :
    (extendScalarsFiniteProjective _
      (puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv hpow hπ hc hr' h)).IsEquivalence :=
  have := Functor.isEquivalence_of_iso
    (puncturedDiscFrobeniusModuleFunctorRestrictIso hpow hπ hc hr' h).symm
  Functor.isEquivalence_of_comp_right _ (puncturedDiscFrobeniusModuleFunctor hpow hπ hc hr')

end Restrict

end TauCeti.RamifiedWittVector

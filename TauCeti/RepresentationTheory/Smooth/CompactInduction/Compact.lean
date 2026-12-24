/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Compact
import TauCeti.RepresentationTheory.Homological.TateCohomology.Projective.Basic
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Compactness of the compact induction of the trivial representation

Let `G` be a topological group and `A` a commutative ring, such that the compact open subgroups of
`G` of invertible pro-order in `A` form a neighbourhood basis of `1`. An example is a locally
pro-`p` group and a ring in which `p` is a unit. Let `K` be a compact open subgroup of `G`. This
file shows that, if `c-Ind_K^G A` is a compact object of the unbounded derived category of smooth
representations, then `K` has invertible pro-order in `A`. So the order of every finite quotient
of `K` by an open normal subgroup is a unit in `A`.

## The proof

Let `N` be an open normal subgroup of `K` of invertible pro-order, and let `Q = K ⧸ N`.

* Inflation from `Q` to `K` is left adjoint to `N`-invariants, and compact induction from `K` to `G`
  is left adjoint to restriction. The four functors are exact, and the units of the two adjunctions
  have natural retractions. So the composite of inflation and compact induction reflects compactness
  in derived categories, and the trivial representation of the finite group `Q` is compact
  (`CategoryTheory.Adjunction.isCompactForCoproducts_of_mapDerivedCategory_obj`).
* A compact module has finite projective dimension
  (`ModuleCat.exists_hasProjectiveDimensionLT_of_isCompactForCoproducts`), here over `A[Q]`.
* A representation of finite projective dimension has no Tate cohomology. Since
  `H-hat^0(Q, A) = A / |Q| A`, the order of `Q` is a unit in `A`
  (`Rep.isUnit_natCard_of_hasProjectiveDimensionLT_trivial`).

## Main results

* `TauCeti.SmoothRep.hasUnitProOrder_of_isCompactForCoproducts_cIndFunctor_trivial`: if
  `c-Ind_K^G A`, placed in some degree, is compact, then `K` has invertible pro-order in `A`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor DerivedCategory Representation

universe t u

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type u} [Group G] [TopologicalSpace G]

section Quotient

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  [HasDerivedCategory.{t} (SmoothRep.{u} A G)] [UnivLE.{u, t}] {K : Subgroup G}
  {Q : Type u} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

/-- If `c-Ind_K^G A` is compact, then every finite quotient `Q` of the open subgroup `K` by a
compact kernel of invertible pro-order has invertible order. -/
private theorem isUnit_natCard_of_isCompactForCoproducts (hK : IsOpen (K : Set G)) (φ : K →ₜ* Q)
    (hφ : IsOpenQuotientMap φ) [CompactSpace (φ : K →* Q).ker]
    (hU : HasUnitProOrder A (φ : K →* Q).ker) {n : ℤ}
    (h : IsCompactForCoproducts ((singleFunctor (SmoothRep.{u} A G) n).obj
      ((cIndFunctor A K).obj (of (trivial A K A))))) : IsUnit (Nat.card Q : A) := by
  -- The three left adjoints, from modules over the group algebra to representations of `G`.
  let E : ModuleCat.{u} (MonoidAlgebra A Q) ≌ SmoothRep.{u} A Q :=
    Rep.equivalenceModuleMonoidAlgebra.symm.trans (ι A Q).asEquivalence.symm
  let L := cIndFunctor.{u, u, u} A K
  let R : SmoothRep.{u} A G ⥤ SmoothRep.{u} A K :=
    resFunctor A (⟨K.subtype, continuous_subtypeVal⟩ : K →ₜ* G)
  let I := resFunctor.{u} A φ
  let J := kerInvariantsFunctor.{u} A φ hφ
  have := preservesFiniteColimits_kerInvariantsFunctor.{u} hφ hU
  have := L.preservesFiniteLimits_of_preservesHomology
  have := L.preservesFiniteColimits_of_preservesHomology
  have := E.functor.additive_of_preserves_binary_products
  let adj : E.functor ⋙ I ⋙ L ⊣ (R ⋙ J) ⋙ E.inverse :=
    E.toAdjunction.comp ((resKerInvariantsAdjunction A φ hφ).comp (cIndResAdjunction hK))
  -- The retractions of the three units give one for the composite.
  let r₁ : Retract (𝟭 _) (I ⋙ J) := Retract.ofIso (asIso (resKerInvariantsAdjunction A φ hφ).unit)
  let r₂ : Retract (𝟭 _) (L ⋙ R) := retractCIndFunctorCompResFunctor hK
  let r : Retract (𝟭 _) ((E.functor ⋙ I ⋙ L) ⋙ (R ⋙ J) ⋙ E.inverse) :=
    (Retract.ofIso E.unitIso).trans
      (((r₁.trans ((r₂.map ((whiskeringLeft _ _ _).obj I)).map ((whiskeringRight _ _ _).obj J))).map
        ((whiskeringLeft _ _ _).obj E.functor)).map ((whiskeringRight _ _ _).obj E.inverse))
  -- The group algebra module of the trivial representation of `Q` goes to `c-Ind_K^G A`.
  let M : ModuleCat.{u} (MonoidAlgebra A Q) :=
    Rep.equivalenceModuleMonoidAlgebra.functor.obj (Rep.trivial A Q A)
  let e : (E.functor ⋙ I ⋙ L).obj M ≅ L.obj (of (trivial A K A)) :=
    (I ⋙ L).mapIso (E.counitIso.app (of (trivial A Q A)))
  have hM : IsCompactForCoproducts ((singleFunctor (ModuleCat.{u} (MonoidAlgebra A Q)) n).obj M) :=
    adj.isCompactForCoproducts_of_mapDerivedCategory_obj r <| h.of_iso <|
      (((E.functor ⋙ I ⋙ L).mapDerivedCategorySingleFunctor n).app M ≪≫
        (singleFunctor _ n).mapIso e).symm
  obtain ⟨d, hd⟩ := ModuleCat.exists_hasProjectiveDimensionLT_of_isCompactForCoproducts hM
  have := (Rep.equivalenceModuleMonoidAlgebra.hasProjectiveDimensionLT_functor_obj_iff
    (Rep.trivial A Q A) d).1 hd
  exact Rep.isUnit_natCard_of_hasProjectiveDimensionLT_trivial d

end Quotient

/-- **Compactness of `c-Ind_K^G A` forces `K` to have invertible pro-order.** Let `G` be a
topological group whose compact open subgroups of invertible pro-order in `A` form a neighbourhood
basis of `1`, for instance a locally pro-`p` group with `p` a unit in `A`. Let `K` be a compact open
subgroup. If the compact induction of the trivial representation of `K` on `A`, placed in some
degree, is a compact object of the derived category of smooth representations of `G`, then `K` has
invertible pro-order in `A`.

The derived category can have its morphisms in any universe that contains the universe of `A` and
`G` up to equivalence. -/
theorem hasUnitProOrder_of_isCompactForCoproducts_cIndFunctor_trivial [IsTopologicalGroup G]
    [HasDerivedCategory.{t} (SmoothRep.{u} A G)] [UnivLE.{u, t}] (hG : HasCofinalUnitProOrder A G)
    {K : Subgroup G} (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) {n : ℤ}
    (h : IsCompactForCoproducts ((singleFunctor (SmoothRep.{u} A G) n).obj
      ((cIndFunctor A K).obj (of (trivial A K A))))) : HasUnitProOrder A K := by
  have := hG.nonarchimedeanGroup
  have := hG.locallyCompactSpace
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  -- Choose an open normal subgroup `N` of `K` of invertible pro-order.
  obtain ⟨V, -, hV, hVK⟩ := hG.exists_openSubgroup_subset (hK.mem_nhds K.one_mem)
  let V' : OpenSubgroup K := ⟨V.toSubgroup.subgroupOf K, V.isOpen.preimage continuous_subtypeVal⟩
  have hV' : HasUnitProOrder A V' := (Subgroup.hasUnitProOrder_subgroupOf_iff hVK).2 hV
  have : Finite (K ⧸ V'.toSubgroup) := V'.toSubgroup.quotient_finite_of_isOpen V'.isOpen
  have : V'.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨N, hNV, -⟩ := V'.exists_openNormalSubgroup_le
  have hN : HasUnitProOrder A N.toSubgroup :=
    hV'.mono_openSubgroup (H := N.toOpenSubgroup) V'.isClosed.isCompact hNV
  -- The quotient `K ⧸ N` is finite and discrete, so its order is a unit.
  have : Finite (K ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology (K ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hker : (QuotientTopGroup.mk N.toSubgroup : K →* K ⧸ N.toSubgroup).ker = N.toSubgroup :=
    QuotientGroup.ker_mk' _
  have : CompactSpace (QuotientTopGroup.mk N.toSubgroup : K →* K ⧸ N.toSubgroup).ker := by
    rw [hker]
    exact isCompact_iff_compactSpace.1 N.toOpenSubgroup.isClosed.isCompact
  have hcard := isUnit_natCard_of_isCompactForCoproducts hK (QuotientTopGroup.mk N.toSubgroup)
    QuotientGroup.isOpenQuotientMap_mk (by rwa [hker]) h
  exact hN.of_subgroup_of_isUnit_index (by rwa [Subgroup.index_eq_card])

end TauCeti.SmoothRep

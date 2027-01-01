/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom.Diagram
public import TauCeti.RepresentationTheory.Smooth.Invariants.Perfect
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Exact
public import TauCeti.RepresentationTheory.Smooth.LevelSystem.Transfer
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

/-!
# Derived Hom out of a tower, and admissibility at infinite level

Let `C` be an `A`-linear abelian category and let `F_K` be a tower of complexes of objects of `C`: a
covariant functor of the coset space `G ⧸ K`, for `K` a compact open subgroup of `G`. For an object
`M` of the derived category of `C`, the complexes `RHom(F_K, M)` are contravariant in `K`, and
`G` acts on their colimit

`X(M) = colim_K RHom(F_K, M)`.

This is an object of the derived category of smooth representations of `G`. The motivating example
is `F_K = RΓ_c(ℳ_K)` for the tower of local shtuka spaces of a group `G`, with the action of another
group `J`. There `C` is the category of smooth representations of `J`, and by the results of Fargues
and Scholze `X` is a Hecke operator between two strata.

Suppose that the tower has a transfer in the derived category, such as the pullback maps of
compactly supported cohomology. Then `RHom(F_K, M) ≅ X(M)^K` for every level `K` of pro-order
invertible in `A`, for example for open pro-`p` subgroups if `p` is invertible in `A`. Under these
isomorphisms the transition maps of the tower become the inclusions `X(M)^L ⟶ X(M)^K`. If the `F_K`
are compact objects of the derived category of smooth representations of `J`, every open subgroup
of `J` contains a compact open subgroup of pro-order invertible in `A`, and `ρ` has perfect
invariants, it follows that `X(ρ)` has perfect invariants.

## Main definitions

* `TauCeti.LevelSystem.derivedHomColimit A F`: the functor `M ↦ X(M)`.
* `TauCeti.LevelSystem.derivedHomToInvariants F K hK`: the natural map `RHom(F_K, M) ⟶ X(M)^K`.
* `TauCeti.LevelSystem.derivedHomInvariantsIso S K hK`: the isomorphism `RHom(F_K, M) ≅ X(M)^K` for
  a tower with a transfer `S`.
* `TauCeti.LevelSystem.homologyDerivedHomColimitIso F M n`: the cohomology of `X(M)` in degree `n`
  is `colim_K Hom(F_K, M⟦n⟧)`.

## Main results

* `TauCeti.LevelSystem.derivedHomToInvariants_comp_derivedInvariantsOfLE`: the transition maps of
  the tower induce the inclusions of invariants.
* `TauCeti.LevelSystem.isIso_derivedHomToInvariants`: descent from infinite level.
* `TauCeti.LevelSystem.hasPerfectInvariants_derivedHomColimit_obj_iff`: `X(M)` has perfect
  invariants exactly when `RHom(F_K, M)` is perfect for all `K` of invertible pro-order.
* `TauCeti.LevelSystem.hasPerfectInvariants_derivedHomColimit_obj`: if the tower consists of compact
  objects of the derived category of smooth representations of `J`, and every open subgroup of `J`
  contains a compact open subgroup of pro-order invertible in `A`, then `X` preserves complexes with
  perfect invariants.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  Proposition IX.3.2 and its proof, pp. 324–326.
-/

public section

open CategoryTheory Limits Opposite DerivedCategory

universe t w' w₁ w₂ w u v u'

namespace TauCeti.LevelSystem

section Basic

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {C : Type u'} [Category.{max v w} C] [Abelian C] [Linear A C] [HasKInjectiveResolutions C]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{w'} (ModuleCat.{max v w} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max v w} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max v w} A G)]
  (F : CosetSpaceCat G ⥤ CochainComplex C ℤ)

/-- **Derived Hom out of a tower, at infinite level.** For a tower `F_K` of complexes of objects
of `C`, the functor `M ↦ colim_K RHom(F_K, M)` from the derived category of `C` to that of smooth
representations of `G`. -/
noncomputable def derivedHomColimit :
    DerivedCategory C ⥤ DerivedCategory (SmoothRep.{max v w} A G) :=
  derivedHomDiagram A F ⋙ (colimitFunctor.{max v w} A G).mapDerivedCategory

variable {A}

/-- The canonical map `RHom(F_K, M) ⟶ X(M)^K`, for `X(M) = colim_K RHom(F_K, M)` and a level `K` of
invertible pro-order, natural in `M`. -/
noncomputable def derivedHomToInvariants (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩))) ⟶
      derivedHomColimit A F ⋙ SmoothRep.derivedInvariants K.toSubgroup hK :=
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv ≫
    Functor.whiskerLeft (derivedHomDiagram A F)
      (NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K) ≫
        (Functor.mapDerivedCategoryCompIso _ _).inv)

private theorem derivedHomToInvariants_app (K : CompactOpenSubgroup G)
    (hK : HasUnitProOrder A K.toSubgroup) (M : DerivedCategory C) :
    have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
    (derivedHomToInvariants F K hK).app M =
      (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv.app M ≫
        (NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app
            ((derivedHomDiagram A F).obj M) ≫
          (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
            (SmoothRep.invariantsFunctor A K.toSubgroup)).inv.app ((derivedHomDiagram A F).obj M) :=
  (rfl)

/-- **The transition maps of the tower are inclusions of invariants.** For `K ≤ L`, the map
`RHom(F_L, M) ⟶ RHom(F_K, M)` given by `F_K ⟶ F_L` corresponds to the map `X(M)^L ⟶ X(M)^K`. -/
@[reassoc]
theorem derivedHomToInvariants_comp_derivedInvariantsOfLE {K L : CompactOpenSubgroup G}
    (hK : HasUnitProOrder A K.toSubgroup) (hL : HasUnitProOrder A L.toSubgroup) (h : K ≤ L) :
    derivedHomToInvariants F L hL ≫ Functor.whiskerLeft (derivedHomColimit A F)
        (SmoothRep.derivedInvariantsOfLE (K := K.toSubgroup) (L := L.toSubgroup) hK hL h) =
      (derivedHom A C).map (Q.map (F.map (CosetSpaceCat.homMk (K := ⟨K⟩) (L := ⟨L⟩) 1
          fun k hk ↦ by simpa using h hk))).op ≫ derivedHomToInvariants F K hK := by
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} L.toSubgroup hL
  let p : (⟨K⟩ : CosetSpaceCat G) ⟶ ⟨L⟩ := CosetSpaceCat.homMk 1 fun k hk ↦ by simpa using h hk
  -- The comparison of derived functors of composites is natural.
  have h₁ : (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
          (SmoothRep.invariantsFunctor A L.toSubgroup)).inv ≫
        Functor.whiskerLeft (colimitFunctor A G).mapDerivedCategory
          (NatTrans.mapDerivedCategory
            (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h)) =
      NatTrans.mapDerivedCategory (Functor.whiskerLeft (colimitFunctor A G)
          (SmoothRep.invariantsInclusion A (U := L.toSubgroup) (U' := K.toSubgroup) h)) ≫
        (Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
          (SmoothRep.invariantsFunctor A K.toSubgroup)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (Functor.mapDerivedCategoryCompIso_hom_naturality_right _ _).symm
  -- The statement for level systems.
  have h₂ := congrArg NatTrans.mapDerivedCategory
    (toColimitInvariantsNatTrans_comp_invariantsInclusion.{w} (A := A) h)
  rw [NatTrans.mapDerivedCategory_comp, NatTrans.mapDerivedCategory_comp] at h₂
  ext M
  have h₁' := NatTrans.congr_app h₁ ((derivedHomDiagram A F).obj M)
  have h₂' := NatTrans.congr_app h₂ ((derivedHomDiagram A F).obj M)
  have h₃ : (derivedHomDiagramCompEvaluationIso A F ⟨L⟩).inv.app M ≫
        (NatTrans.mapDerivedCategory ((evaluation _ (ModuleCat.{max v w} A)).map p.op)).app
          ((derivedHomDiagram A F).obj M) =
      ((derivedHom A C).map (Q.map (F.map p)).op).app M ≫
        (derivedHomDiagramCompEvaluationIso A F ⟨K⟩).inv.app M := by
    rw [← Iso.app_inv, ← Iso.app_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact derivedHomDiagramCompEvaluationIso_hom_app_naturality A F p M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁' h₂'
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, derivedHomToInvariants_app]
  -- By definition, `derivedHomColimit` and `derivedInvariantsOfLE` are the functor and the
  -- transformation in `h₁'`.
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁')))).trans ?_
  rw [reassoc_of% h₂', reassoc_of% h₃]
  rfl

end Basic

section Transfer

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {C : Type u'} [Category.{max v w} C] [Abelian C] [Linear A C] [HasKInjectiveResolutions C]
  [HasDerivedCategory.{max v w} C] [HasDerivedCategory.{w'} (ModuleCat.{max v w} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max v w} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max v w} A G)]
  {F : CosetSpaceCat G ⥤ CochainComplex C ℤ}

variable (F) in
/-- The cohomology in degree `n` of `X(M) = colim_K RHom(F_K, M)` is the smooth representation
`colim_K Hom(F_K, M⟦n⟧)`, without any shift. -/
noncomputable def homologyDerivedHomColimitIso (M : DerivedCategory C) (n : ℤ) :
    (homologyFunctor _ n).obj ((derivedHomColimit A F).obj M) ≅
      (colimitFunctor A G).obj (ofHom A (F ⋙ Q) (M⟦n⟧)) :=
  ((colimitFunctor.{max v w} A G).mapDerivedCategoryCompHomologyFunctorIso n).app _ ≪≫
    (colimitFunctor A G).mapIso (homologyDerivedHomDiagramIso A F M n)

/-- **Descent from infinite level.** If the tower `F_K` has a transfer in the derived category and
the pro-order of `K` is invertible in `A`, then `RHom(F_K, M) ⟶ X(M)^K` is an isomorphism. -/
theorem isIso_derivedHomToInvariants (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    IsIso (derivedHomToInvariants F K hK) := by
  have := SmoothRep.preservesFiniteColimits_invariantsFunctor.{max v w} K.toSubgroup hK
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M ↦ ?_
  -- On cohomology, this is descent for the level system `K ↦ Hom(F_K, M⟦n⟧)`.
  have : IsIso ((NatTrans.mapDerivedCategory (toColimitInvariantsNatTrans.{w} A K)).app
      ((derivedHomDiagram A F).obj M)) := by
    refine (NatTrans.isIso_mapDerivedCategory_app_iff _ _).2 fun n ↦ ?_
    rw [NatTrans.isIso_app_iff_of_iso _ (homologyDerivedHomDiagramIso A F M n)]
    exact (S.homTrace A (M⟦n⟧)).isIso_toColimitInvariantsNatTrans_app hK
  have : IsIso ((Functor.mapDerivedCategoryCompIso (colimitFunctor.{max v w} A G)
      (SmoothRep.invariantsFunctor A K.toSubgroup)).inv.app ((derivedHomDiagram A F).obj M)) :=
    NatIso.inv_app_isIso _ _
  rw [derivedHomToInvariants_app]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ‹_› this)

/-- For a tower `F_K` with a transfer in the derived category and a level `K` of pro-order
invertible in `A`, the isomorphism `RHom(F_K, M) ≅ X(M)^K`, natural in `M`. -/
noncomputable def derivedHomInvariantsIso (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩))) ≅
      derivedHomColimit A F ⋙ SmoothRep.derivedInvariants K.toSubgroup hK :=
  have := isIso_derivedHomToInvariants S K hK
  asIso (derivedHomToInvariants F K hK)

/-- The descent isomorphism is the canonical map `RHom(F_K, M) ⟶ X(M)^K`. -/
@[simp]
theorem derivedHomInvariantsIso_hom (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (K : CompactOpenSubgroup G) (hK : HasUnitProOrder A K.toSubgroup) :
    (derivedHomInvariantsIso S K hK).hom = derivedHomToInvariants F K hK :=
  (rfl)

open DerivedDeRham in
/-- For a tower `F_K` with a transfer in the derived category, `X(M)` has perfect invariants exactly
when `RHom(F_K, M)` is perfect for every level `K` of pro-order invertible in `A`. -/
theorem hasPerfectInvariants_derivedHomColimit_obj_iff (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (M : DerivedCategory C) :
    SmoothRep.HasPerfectInvariants.{max v w, w'} A G ((derivedHomColimit A F).obj M) ↔
      ∀ K : CompactOpenSubgroup G, HasUnitProOrder A K.toSubgroup →
        IsPerfect A (((derivedHom A C).obj (op (Q.obj (F.obj ⟨K⟩)))).obj M) :=
  (SmoothRep.hasPerfectInvariants_iff _).trans <| forall_congr' fun K ↦ forall_congr' fun hK ↦
    ObjectProperty.prop_iff_of_iso (IsPerfect A) ((derivedHomInvariantsIso S K hK).app M).symm

end Transfer

section SmoothRep

variable {A : Type u} [CommRing A] {G J : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [Group J] [TopologicalSpace J] [SeparatelyContinuousMul J]
  [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A J)]
  [HasDerivedCategory.{w'} (ModuleCat.{max u v} A)]
  [HasDerivedCategory.{w₁} (LevelSystem.{max u v} A G)]
  [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A G)]
  {F : CosetSpaceCat G ⥤ CochainComplex (SmoothRep.{max u v} A J) ℤ}

/-- **Admissibility at infinite level.** Let `F_K` be a tower of complexes of smooth representations
of `J` with a transfer in the derived category, such that `F_K` is a compact object for every `K` of
pro-order invertible in `A`. Suppose that every open subgroup of `J` contains a compact open
subgroup of pro-order invertible in `A`, which holds if `TauCeti.HasCofinalUnitProOrder A J`. If `ρ`
has perfect invariants, then so does the complex `X(ρ) = colim_K RHom(F_K, ρ)` of smooth
representations of `G`. -/
theorem hasPerfectInvariants_derivedHomColimit_obj (S : CosetSpaceCat.Transfer (F ⋙ Q))
    (hJ : ∀ U : OpenSubgroup J, ∃ K : OpenSubgroup J,
      IsCompact (K : Set J) ∧ HasUnitProOrder A K ∧ K ≤ U)
    (hF : ∀ K : CompactOpenSubgroup G, HasUnitProOrder A K.toSubgroup →
      IsCompactForCoproducts (Q.obj (F.obj ⟨K⟩)))
    {ρ : DerivedCategory (SmoothRep.{max u v} A J)}
    (hρ : SmoothRep.HasPerfectInvariants.{max u v, w'} A J ρ) :
    SmoothRep.HasPerfectInvariants.{max u v, w'} A G ((derivedHomColimit A F).obj ρ) :=
  (hasPerfectInvariants_derivedHomColimit_obj_iff S ρ).2 fun K hK ↦
    (SmoothRep.hasPerfectInvariants_iff_forall_isCompactForCoproducts hJ ρ).1 hρ _ (hF K hK)

end SmoothRep

end TauCeti.LevelSystem

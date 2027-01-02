/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.CategoryTheory.Abelian.AcyclicResolution
public import TauCeti.Topology.Sheaves.Flasque.Locality
public import TauCeti.Topology.Sheaves.Flasque.Module
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

/-!
# Flasque resolutions compute the derived functors of global sections

Let `R` be a commutative ring and `X` a topological space. Flasque sheaves of `R`-modules form a
class adapted to the global sections functor `Γ`, in the sense of
`TauCeti/CategoryTheory/Abelian/AcyclicResolution.lean`: injective sheaves are flasque, the
cokernel of a monomorphism between flasque sheaves is flasque, and `Γ` keeps a short exact sequence
`0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` with `F₁` flasque exact
(`CategoryTheory.ShortComplex.ShortExact.map_Γ_of_isFlasque`). Hence a
flasque resolution `0 ⟶ F ⟶ K⁰ ⟶ K¹ ⟶ ⋯` computes the right derived functors of `Γ`:
`RⁿΓ(F) ≅ Hⁿ(Γ(K))`. More generally, a bounded below complex `K` of flasque sheaves computes the
bounded below right derived functor of `Γ`: the natural map `Γ(K) ⟶ RΓ(K)` is an isomorphism in
the bounded below derived category of `R`-modules, and likewise for sheaves of abelian groups.
As a result, global sections take
quasi-isomorphisms of bounded below complexes of flasque sheaves to quasi-isomorphisms, for both
sheaves of modules over any ring and sheaves of abelian groups. No hypothesis is made on `X`.

The right derived functors of `Γ` are Mathlib's `CategoryTheory.Functor.rightDerived`, defined
through injective resolutions, and its bounded below right derived functor is Mathlib's
`CategoryTheory.Functor.rightDerivedFunctorPlus`. Additivity of `Γ`, which they require, and the
existence of the derived categories are kept as instance arguments.

## Main definitions and results

* `CategoryTheory.Sheaf.quasiIso_map_Γ_of_isFlasque`: for a flasque resolution `K` and a
  comparison map `φ : K ⟶ I` to an injective resolution, `Γ(φ)` is a quasi-isomorphism.
* `CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque`: `RⁿΓ(F) ≅ Hⁿ(Γ(K))` for a flasque
  resolution `K` of `F`, characterized through any injective resolution and comparison map by
  `CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap`, and in degree `0`
  by `CategoryTheory.Sheaf.toRightDerivedZero_app_comp_rightDerivedΓObjIsoOfIsFlasque_hom`.
* `CategoryTheory.Sheaf.rightDerivedΓIsoOfIsFlasque`: the natural isomorphism for a functorial
  flasque resolution.
* `CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque`: for a bounded below
  complex `K` of flasque sheaves, `Γ(K) ⟶ RΓ(K)` is an isomorphism in `D⁺(R)`.
* `CategoryTheory.ShortComplex.ShortExact.map_Γ_addCommGrpCat_of_isFlasque`: global sections keep
  a short exact sequence of abelian sheaves with flasque first term short exact.
* `CategoryTheory.Sheaf.isIso_rightDerivedFunctorPlusUnit_app_Γ_addCommGrpCat_of_isFlasque`:
  a bounded below complex of flasque abelian sheaves computes derived global sections.
* `CategoryTheory.Sheaf.isRightAcyclic_Γ_addCommGrpCat_of_isFlasque`: flasque abelian sheaves are
  right acyclic for global sections.
* `CategoryTheory.Sheaf.quasiIso_map_Γ_addCommGrpCat_of_boundedBelow_isFlasque`:
  global sections preserve quasi-isomorphisms between bounded below flasque abelian complexes.
* `CategoryTheory.Sheaf.quasiIso_map_Γ_of_boundedBelow_isFlasque`: the corresponding
  preservation result for sheaves of modules over any ring.

## References

* The bounded below flasque quasi-isomorphism result was developed in HodgeConjecture, PR 184,
  commit `8e2c6e031559b77a70734c30de60f6df95fc7eba`, file
  `HodgeConjecture/Lemmas/AlgebraicTopology/Sheaf/FlasqueQuasiIso.lean` in
  <https://github.com/Paul-Lez/HodgeConjecture>.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.1.2A and
  Lemma III.2.4.
* The Stacks Project, Cohomology of Sheaves, Lemma 20.12.3 (tag 09SY), and Derived Categories,
  Lemma 13.15.6 (tag 05T8) and Lemma 13.16.7 (tag 015E).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace CochainComplex

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  [(Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).Additive]

variable {F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)}
  {K : CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ}
  (ι : (single₀ _).obj F ⟶ K) [QuasiIso ι] (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.X n).obj)

private lemma shortExact_map_Γ_of_isFlasque
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) (hS : S.ShortExact)
    (h₁ : isFlasque X _ S.X₁) (_ : isFlasque X _ S.X₂) :
    (S.map (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))).ShortExact :=
  have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
  hS.map_Γ_of_isFlasque

include hK in
/-- **Flasque resolutions compute the derived functors of global sections.** For a flasque
resolution `ι : F[0] ⟶ K` of a sheaf of `R`-modules `F` and a morphism `φ : K ⟶ I` compatible
with `ι` and an injective resolution `I` of `F`, the map of global sections `Γ(K) ⟶ Γ(I)` is a
quasi-isomorphism. -/
theorem quasiIso_map_Γ_of_isFlasque (I : InjectiveResolution F) (φ : K ⟶ I.cocomplex)
    (hφ : ι ≫ φ = I.ι) :
    QuasiIso (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).map
      φ) :=
  InjectiveResolution.quasiIso_map_of_comp_eq (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) I φ hφ

include hK in
/-- **`RⁿΓ(F) ≅ Hⁿ(Γ(K))` for a flasque resolution `K` of `F`.** The isomorphism is induced by
global sections of any comparison map from `K` to an injective resolution of `F`
(`CategoryTheory.Sheaf.rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap`). -/
noncomputable def rightDerivedΓObjIsoOfIsFlasque (n : ℕ) :
    ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n).obj F ≅
      (HomologicalComplex.homologyFunctor _ _ n).obj
        (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj K) :=
  Functor.rightDerivedObjIsoOfResolution (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n

/-- The isomorphism `rightDerivedΓObjIsoOfIsFlasque` is compatible with the identification of
`RⁿΓ(F)` through any injective resolution `I` of `F` and any comparison map `φ : K ⟶ I`. -/
@[reassoc]
lemma rightDerivedΓObjIsoOfIsFlasque_hom_comp_homologyMap (n : ℕ) (I : InjectiveResolution F)
    (φ : K ⟶ I.cocomplex) (hφ : ι ≫ φ = I.ι) :
    (rightDerivedΓObjIsoOfIsFlasque ι hK n).hom ≫
      (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _) ⋙
        HomologicalComplex.homologyFunctor _ _ n).map φ =
          (I.isoRightDerivedObj (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)) n).hom :=
  Functor.rightDerivedObjIsoOfResolution_hom_comp_homologyMap _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n)) n I φ hφ

/-- In degree `0`, the comparison `rightDerivedΓObjIsoOfIsFlasque` sends a global section of `F`,
viewed in `R⁰Γ(F)`, to the cohomology class of its image in `Γ(K⁰)`. -/
@[reassoc]
lemma toRightDerivedZero_app_comp_rightDerivedΓObjIsoOfIsFlasque_hom :
    (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).toRightDerivedZero.app F ≫
        (rightDerivedΓObjIsoOfIsFlasque ι hK 0).hom =
      (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
        K).liftCycles ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).map
          (fromSingle₀Equiv K F ι).val) 1 (by simp)
          (CochainComplex.map_augmentation_comp_d
            (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
            (fromSingle₀Equiv K F ι).property) ≫
        (((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _).obj
          K).homologyπ 0 :=
  Functor.toRightDerivedZero_app_comp_rightDerivedObjIsoOfResolution_hom _ _ _ _ _ ι
    (fun n ↦ isFlasque_iff.mpr (hK n))

/-- A functorial flasque resolution computes the native right derived functors of global
sections, naturally in the sheaf. No injectivity of the terms of the resolution is assumed. -/
noncomputable def rightDerivedΓIsoOfIsFlasque
    (K : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤
      CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ)
    (ι : single₀ _ ⟶ K) [∀ F, QuasiIso (ι.app F)]
    (hK : ∀ F n, TopCat.Presheaf.IsFlasque ((K.obj F).X n).obj) (n : ℕ) :
    (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerived n ≅
      K ⋙ (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ n :=
  Functor.rightDerivedIsoOfResolution (Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R))
    (isFlasque X _) isFlasque_of_injective
    isFlasque_X₃_of_shortExact shortExact_map_Γ_of_isFlasque K ι
    (fun F n ↦ isFlasque_iff.mpr (hK F n)) n

/-- Each component of the functorial flasque comparison is the comparison for that resolution.
-/
@[simp]
lemma rightDerivedΓIsoOfIsFlasque_app
    (K : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) ⥤
      CochainComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) ℕ)
    (ι : single₀ _ ⟶ K) [∀ F, QuasiIso (ι.app F)]
    (hK : ∀ F n, TopCat.Presheaf.IsFlasque ((K.obj F).X n).obj) (n : ℕ)
    (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) :
    (rightDerivedΓIsoOfIsFlasque K ι hK n).app F =
      rightDerivedΓObjIsoOfIsFlasque (ι.app F) (hK F) n := by
  simp [rightDerivedΓIsoOfIsFlasque, rightDerivedΓObjIsoOfIsFlasque]

variable [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))]
  [HasDerivedCategory (ModuleCat.{u} R)]

/-- **Bounded below flasque complexes compute the derived functor of global sections.** For a
bounded below complex `L` of flasque sheaves of `R`-modules, the natural map `Γ(L) ⟶ RΓ(L)` to
the bounded below right derived functor of global sections is an isomorphism in the bounded below
derived category of `R`-modules. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_Γ_of_isFlasque
    (L : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hL : ∀ n, TopCat.Presheaf.IsFlasque (L.obj.X n).obj) :
    IsIso ((Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)).rightDerivedFunctorPlusUnit.app
      L) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app _ (isFlasque X _) isFlasque_X₃_of_shortExact
    shortExact_map_Γ_of_isFlasque
    isFlasque_of_injective L
    (fun n ↦ isFlasque_iff.mpr (hL n))

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}}
  [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasDerivedCategory AddCommGrpCat.{u}]

omit [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasDerivedCategory AddCommGrpCat.{u}] in
/-- Global sections keep a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` of sheaves of abelian groups
with `F₁` flasque short exact. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.map_Γ_addCommGrpCat_of_isFlasque
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [TopCat.Presheaf.IsFlasque S.X₁.obj] :
    (S.map (Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).ShortExact :=
  have : TopCat.Sheaf.IsFlasque S.X₁ := ‹_›
  have : Epi (((sheafSections _ _).obj (Opposite.op ⊤)).map S.g) :=
    TopCat.Sheaf.IsFlasque.epi_of_shortExact hS
  hS.map_Γ_of_epi_sections isTerminalTop

omit [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasDerivedCategory AddCommGrpCat.{u}] in
private lemma shortExact_map_Γ_addCommGrpCat_of_isFlasque
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hS : S.ShortExact)
    (h₁ : isFlasque X _ S.X₁) (_ : isFlasque X _ S.X₂) :
    (S.map (Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).ShortExact :=
  have : TopCat.Presheaf.IsFlasque S.X₁.obj := isFlasque_iff.mp h₁
  hS.map_Γ_addCommGrpCat_of_isFlasque

/-- A bounded below complex of flasque sheaves of abelian groups computes the bounded below
right derived global sections. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_Γ_addCommGrpCat_of_isFlasque
    (K : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj) :
    IsIso ((Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      K) :=
  Functor.isIso_rightDerivedFunctorPlusUnit_app _ (isFlasque X _)
    isFlasque_X₃_of_shortExact_addCommGrpCat shortExact_map_Γ_addCommGrpCat_of_isFlasque
    (fun A _ ↦ isFlasque_iff.mpr (TauCeti.Topology.isFlasque_of_injective A)) K
    fun n ↦ isFlasque_iff.mpr (hK n)

/-- A flasque sheaf of abelian groups is right acyclic for global sections. -/
theorem isRightAcyclic_Γ_addCommGrpCat_of_isFlasque
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Presheaf.IsFlasque F.obj] :
    (Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).IsRightAcyclic F :=
  Functor.isRightAcyclic_of_prop _ (isFlasque X _)
    isFlasque_X₃_of_shortExact_addCommGrpCat shortExact_map_Γ_addCommGrpCat_of_isFlasque
    (fun A _ ↦ isFlasque_iff.mpr (TauCeti.Topology.isFlasque_of_injective A))
    (isFlasque_iff.mpr inferInstance)

omit [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasDerivedCategory AddCommGrpCat.{u}] in
/-- Global sections preserve quasi-isomorphisms between bounded below complexes of flasque
sheaves of abelian groups. -/
theorem quasiIso_map_Γ_addCommGrpCat_of_boundedBelow_isFlasque
    {K L : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (f : K ⟶ L) [QuasiIso f.hom]
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj)
    (hL : ∀ n, TopCat.Presheaf.IsFlasque (L.obj.X n).obj) :
    QuasiIso ((Γ (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).mapCochainComplexPlus.map f).hom := by
  let := HasDerivedCategory.standard (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  let := HasDerivedCategory.standard AddCommGrpCat.{u}
  have := isIso_rightDerivedFunctorPlusUnit_app_Γ_addCommGrpCat_of_isFlasque K hK
  have := isIso_rightDerivedFunctorPlusUnit_app_Γ_addCommGrpCat_of_isFlasque L hL
  exact Functor.quasiIso_mapCochainComplexPlus_of_isIso_rightDerivedFunctorPlusUnit_app _ f

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [Ring R]

/-- Global sections preserve quasi-isomorphisms between bounded below complexes of flasque
sheaves of modules over any ring. -/
theorem quasiIso_map_Γ_of_boundedBelow_isFlasque
    {K L : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}
    (f : K ⟶ L) [QuasiIso f.hom]
    (hK : ∀ n, TopCat.Presheaf.IsFlasque (K.obj.X n).obj)
    (hL : ∀ n, TopCat.Presheaf.IsFlasque (L.obj.X n).obj) :
    QuasiIso ((Γ (Opens.grothendieckTopology X)
      (ModuleCat.{u} R)).mapCochainComplexPlus.map f).hom := by
  let U := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let H := sheafCompose (Opens.grothendieckTopology X) U
  let g := H.mapCochainComplexPlus.map f
  -- The bounded below lift has the underlying map of the ordinary complex functor.
  have : QuasiIso g.hom := inferInstanceAs
    (QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map f.hom))
  have hFlasque (K' : CochainComplex.Plus (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
      (hK' : ∀ n, TopCat.Presheaf.IsFlasque (K'.obj.X n).obj) (n : ℤ) :
      TopCat.Presheaf.IsFlasque ((H.mapCochainComplexPlus.obj K').obj.X n).obj := by
    have := hK' n
    exact TopCat.Presheaf.isFlasque_comp (K'.obj.X n).obj U
  have hg := quasiIso_map_Γ_addCommGrpCat_of_boundedBelow_isFlasque g
    (hFlasque K hK) (hFlasque L hL)
  let M := Γ (Opens.grothendieckTopology X) (ModuleCat.{u} R)
  let A := Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let e : M.mapHomologicalComplex (.up ℤ) ⋙ U.mapHomologicalComplex (.up ℤ) ≅
      H.mapHomologicalComplex (.up ℤ) ⋙ A.mapHomologicalComplex (.up ℤ) :=
    Functor.mapHomologicalComplexCompIso
      (ΓCompIsoSheafComposeCompΓ (Opens.grothendieckTopology X) U isTerminalTop) _ ≪≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ A)) _).symm
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    ((M.mapCochainComplexPlus.map f).hom) U).1
  -- Unfolding the bounded below lifts in g and hg identifies their underlying maps
  -- with the composite of the two ordinary complex functors compared by e.
  exact (NatIso.quasiIso_map_iff e f.hom).2 hg

end CategoryTheory.Sheaf

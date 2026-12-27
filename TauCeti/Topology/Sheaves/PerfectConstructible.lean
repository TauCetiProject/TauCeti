/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Spectral.SpectralMap
public import TauCeti.Topology.Sheaves.Stalks.OnePoint
public import TauCeti.Topology.Sheaves.Stalks.Pullback

/-!
# Perfect-constructible complexes of sheaves

Let `Λ` be a ring and `X` a topological space. An object `K` of the derived category of sheaves of
`Λ`-modules on `X` is *perfect-constant* (`TopCat.Sheaf.IsPerfectConstant`) when it is isomorphic to
the constant complex associated with a perfect complex of `Λ`-modules, and *perfect-constant on* a
subset `Z` (`TopCat.Sheaf.IsPerfectConstantOn`) when its restriction to `Z` is perfect-constant. It
is *perfect-constructible* (`TopCat.Sheaf.IsPerfectConstructible`) when `X` is the disjoint union of
finitely many constructible locally closed subsets on each of which `K` is perfect-constant.

Inverse images, constant sheaves and stalks are exact functors, and they act on the derived
categories termwise, by `CategoryTheory.Functor.mapDerivedCategory`.

This is the notion for sheaves on a spectral space that defines perfect-constructible complexes on
diamonds, where the étale sheaves on a strictly totally disconnected perfectoid space are the
sheaves on its underlying spectral space. The definitions make sense on every topological space;
spectrality enters only through the preimages of constructible subsets.

## Main declarations

* `TopCat.Sheaf.derivedPullback`: the inverse image functor on derived categories.
* `TopCat.Sheaf.IsPerfectConstant`, `TopCat.Sheaf.IsPerfectConstantOn`,
  `TopCat.Sheaf.IsPerfectConstructible`: the definitions.
* `TopCat.Sheaf.IsPerfectConstantOn.mono`: perfect-constancy passes to smaller subsets, so a
  stratification can be refined.
* `TopCat.Sheaf.IsPerfectConstructible.exists_common_partition`: two perfect-constructible complexes
  are perfect-constant on the members of one stratification.
* `TopCat.Sheaf.IsPerfectConstructible.pullback`: the inverse image along a spectral map from a
  quasi-separated space to a quasi-compact space is perfect-constructible.
* `TopCat.Sheaf.IsPerfectConstructible.isPerfect_stalk`: the stalks are perfect complexes.
* `TopCat.Sheaf.isPerfectConstructible_constantSheaf_iff`: on a nonempty space, a constant complex
  is perfect-constructible exactly when its value is perfect.
* `TopCat.Sheaf.isPerfectConstructible_iff_isPerfect_stalk`: on a one-point space,
  perfect-constructibility is perfectness of the stalk.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Definition 20.11.

The definitions follow those of constructible sheaves of modules in
`TauCeti.Topology.Sheaves.Constructible`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Function TauCeti.DerivedDeRham

universe w w' u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] [HasDerivedCategory.{w'} (ModuleCat.{u} Λ)]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} Λ))] {X Y : TopCat.{u}}

instance (f : Y ⟶ X) : (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).Additive :=
  Functor.additive_of_preserves_binary_products _

instance : (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).IsLeftAdjoint :=
  (constantSheafAdj _ _ isTerminalTop).isLeftAdjoint

/-- The inverse image functor on the derived categories of sheaves of `Λ`-modules along a continuous
map: the inverse image of sheaves is exact, so it acts termwise. -/
-- an abbreviation, so that the lemmas on `Functor.mapDerivedCategory` apply to it
abbrev derivedPullback (f : Y ⟶ X) :
    DerivedCategory (X.Sheaf (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Y.Sheaf (ModuleCat.{u} Λ)) :=
  (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f).mapDerivedCategory

omit [HasDerivedCategory.{w'} (ModuleCat.{u} Λ)] in
/-- The inverse image along a composition is the composition of the inverse images. -/
private theorem nonempty_derivedPullback_obj_iso {T : TopCat.{u}} (g : T ⟶ Y) (f : Y ⟶ X)
    {h : T ⟶ X} (hgf : g ≫ f = h) (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) :
    Nonempty ((derivedPullback g).obj ((derivedPullback f).obj K) ≅ (derivedPullback h).obj K) :=
  ⟨(Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (pullbackCompIsoOfEq (ModuleCat.{u} Λ) hgf)).app K⟩

/-- The stalk of an inverse image is perfect when the stalk at the image point is, and
conversely. -/
private theorem isPerfect_stalk_derivedPullback_iff (f : Y ⟶ X) (y : Y)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) Y ⋙ Presheaf.stalkFunctor (ModuleCat.{u} Λ)
      y).mapDerivedCategory.obj ((derivedPullback f).obj K)) ↔
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙ Presheaf.stalkFunctor (ModuleCat.{u} Λ)
      (f y)).mapDerivedCategory.obj K) :=
  let e := (Functor.mapDerivedCategoryCompIso _ _ ≪≫
    NatIso.mapDerivedCategory (pullbackCompStalkFunctorIso (ModuleCat.{u} Λ) f y)).app K
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

section PerfectConstant

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constant* when it is
isomorphic to the constant complex associated with a perfect complex of `Λ`-modules. -/
def IsPerfectConstant (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) : Prop :=
  ∃ P : DerivedCategory (ModuleCat.{u} Λ), IsPerfect Λ P ∧
    Nonempty (K ≅ (constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P)

theorem isPerfectConstant_iff {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} :
    IsPerfectConstant K ↔ ∃ P : DerivedCategory (ModuleCat.{u} Λ), IsPerfect Λ P ∧
      Nonempty (K ≅ (constantSheaf (Opens.grothendieckTopology X)
        (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) :=
  Iff.rfl

/-- The constant complex associated with a perfect complex is perfect-constant. -/
theorem isPerfectConstant_constantSheaf {P : DerivedCategory (ModuleCat.{u} Λ)}
    (hP : IsPerfect Λ P) :
    IsPerfectConstant ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) :=
  ⟨P, hP, ⟨Iso.refl _⟩⟩

/-- Perfect-constancy is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstant.of_iso {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} (e : K ≅ L)
    (hK : IsPerfectConstant K) : IsPerfectConstant L :=
  let ⟨P, hP, ⟨e'⟩⟩ := hK
  ⟨P, hP, ⟨e.symm ≪≫ e'⟩⟩

theorem isPerfectConstant_iff_of_iso {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (e : K ≅ L) : IsPerfectConstant K ↔ IsPerfectConstant L :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- A zero object is perfect-constant, with value the zero complex. -/
theorem isPerfectConstant_of_isZero {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsZero K) : IsPerfectConstant K := by
  refine .of_iso ((Functor.map_isZero _ (Functor.map_isZero (DerivedCategory.singleFunctor _ 0)
    (ModuleCat.isZero_of_subsingleton (ModuleCat.of Λ PUnit)))).iso hK)
    (isPerfectConstant_constantSheaf (ModuleCat.isPerfect_single _ 0))

/-- The inverse image of a perfect-constant complex is perfect-constant, with the same value. -/
theorem IsPerfectConstant.pullback {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsPerfectConstant K) (f : Y ⟶ X) :
    IsPerfectConstant ((derivedPullback f).obj K) :=
  let ⟨P, hP, ⟨e⟩⟩ := hK
  -- `TopCat.Sheaf.pullback _ f` is by definition the sheaf pullback along `Opens.map f`.
  let α : constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ) ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ) f ≅ constantSheaf (Opens.grothendieckTopology Y) _ :=
    (Opens.map f).constantSheafCompSheafPullbackIso (ModuleCat.{u} Λ) _ _
  ⟨P, hP, ⟨(derivedPullback f).mapIso e ≪≫
    (Functor.mapDerivedCategoryCompIso _ _ ≪≫ NatIso.mapDerivedCategory α).app P⟩⟩

/-- The stalks of a perfect-constant complex are perfect. -/
theorem IsPerfectConstant.isPerfect_stalk {K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}
    (hK : IsPerfectConstant K) (x : X) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) :=
  let ⟨P, hP, ⟨e⟩⟩ := hK
  hP.of_iso (((forget (ModuleCat.{u} Λ) X ⋙
    Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.mapIso e ≪≫
      (Functor.mapDerivedCategoryCompIso _ _ ≪≫
        NatIso.mapDerivedCategoryToId (constantSheafCompStalkFunctorIso x)).app P).symm)

end PerfectConstant

section PerfectConstantOn

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constant on* a subset
`Z` when its restriction to `Z`, with the subspace topology, is isomorphic to the constant complex
associated with a perfect complex of `Λ`-modules. -/
def IsPerfectConstantOn (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) (Z : Set X) : Prop :=
  IsPerfectConstant ((derivedPullback (Y := TopCat.of Z) (X := X)
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj K)

variable {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))} {Z Z' : Set X}

theorem isPerfectConstantOn_iff :
    IsPerfectConstantOn K Z ↔ IsPerfectConstant
      ((derivedPullback (Y := TopCat.of Z) (X := X)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).obj K) :=
  Iff.rfl

/-- Perfect-constancy on a subset is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstantOn.of_iso (e : K ≅ L) (hK : IsPerfectConstantOn K Z) :
    IsPerfectConstantOn L Z :=
  IsPerfectConstant.of_iso (Functor.mapIso _ e) hK

theorem isPerfectConstantOn_iff_of_iso (e : K ≅ L) :
    IsPerfectConstantOn K Z ↔ IsPerfectConstantOn L Z :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- If `K` is perfect-constant on `Z`, then its inverse image along any continuous map with values
in `Z` is perfect-constant. -/
theorem IsPerfectConstantOn.isPerfectConstant_pullback (hK : IsPerfectConstantOn K Z)
    {T : TopCat.{u}} (φ : T ⟶ X) (hφ : ∀ t, φ t ∈ Z) :
    IsPerfectConstant ((derivedPullback φ).obj K) :=
  -- `φ` factors through the inclusion of `Z`.
  let i : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let ψ : T ⟶ TopCat.of Z := TopCat.ofHom ⟨fun t ↦ ⟨φ t, hφ t⟩, by fun_prop⟩
  let ⟨e⟩ := nonempty_derivedPullback_obj_iso ψ i (h := φ) rfl K
  (IsPerfectConstant.pullback hK ψ).of_iso e

/-- A complex that is perfect-constant on `Z` is perfect-constant on every subset of `Z`. -/
theorem IsPerfectConstantOn.mono (hK : IsPerfectConstantOn K Z) (hZ : Z' ⊆ Z) :
    IsPerfectConstantOn K Z' :=
  hK.isPerfectConstant_pullback _ fun z ↦ hZ z.property

/-- The inverse image along `f` of a complex that is perfect-constant on `Z` is perfect-constant on
`f ⁻¹' Z`. -/
theorem IsPerfectConstantOn.pullback (hK : IsPerfectConstantOn K Z) (f : Y ⟶ X) :
    IsPerfectConstantOn ((derivedPullback f).obj K) (f ⁻¹' Z) :=
  let j : TopCat.of ↑(f ⁻¹' Z) ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let ⟨e⟩ := nonempty_derivedPullback_obj_iso j f rfl K
  (hK.isPerfectConstant_pullback (j ≫ f) fun y ↦ y.property).of_iso e.symm

/-- A perfect-constant complex is perfect-constant on every subset. -/
theorem IsPerfectConstant.isPerfectConstantOn (hK : IsPerfectConstant K) (Z : Set X) :
    IsPerfectConstantOn K Z :=
  hK.pullback _

/-- A complex is perfect-constant on the whole space exactly when it is perfect-constant. -/
@[simp]
theorem isPerfectConstantOn_univ_iff : IsPerfectConstantOn K Set.univ ↔ IsPerfectConstant K :=
  ⟨fun hK ↦ (hK.isPerfectConstant_pullback (𝟙 X) fun _ ↦ Set.mem_univ _).of_iso
    ((NatIso.mapDerivedCategoryToId (pullbackIdIso (ModuleCat.{u} Λ) X)).app K),
    fun hK ↦ hK.isPerfectConstantOn _⟩

/-- If `K` is perfect-constant on `Z`, its stalks at the points of `Z` are perfect. -/
theorem IsPerfectConstantOn.isPerfect_stalk (hK : IsPerfectConstantOn K Z) {x : X} (hx : x ∈ Z) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) := by
  let j : TopCat.of Z ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  exact (isPerfect_stalk_derivedPullback_iff j ⟨x, hx⟩ K).1
    (IsPerfectConstant.isPerfect_stalk hK ⟨x, hx⟩)

end PerfectConstantOn

section PerfectConstructible

/-- An object of the derived category of sheaves of `Λ`-modules is *perfect-constructible* when the
space is the union of finitely many pairwise disjoint constructible locally closed subsets on each
of which the object is perfect-constant. -/
def IsPerfectConstructible (K : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Set X),
    (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
    Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, IsPerfectConstantOn K (Z i)

variable {K L : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))}

theorem isPerfectConstructible_iff :
    IsPerfectConstructible K ↔ ∃ (n : ℕ) (Z : Fin n → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, IsPerfectConstantOn K (Z i) :=
  Iff.rfl

/-- Perfect-constructibility is invariant under isomorphism in the derived category. -/
theorem IsPerfectConstructible.of_iso (e : K ≅ L) (hK : IsPerfectConstructible K) :
    IsPerfectConstructible L :=
  let ⟨n, Z, hZ, hd, hU, hc⟩ := hK
  ⟨n, Z, hZ, hd, hU, fun i ↦ (hc i).of_iso e⟩

theorem isPerfectConstructible_iff_of_iso (e : K ≅ L) :
    IsPerfectConstructible K ↔ IsPerfectConstructible L :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- A perfect-constant complex is perfect-constructible, with the whole space as its only
stratum. -/
theorem IsPerfectConstant.isPerfectConstructible (hK : IsPerfectConstant K) :
    IsPerfectConstructible K :=
  ⟨1, fun _ ↦ Set.univ, fun _ ↦ ⟨.univ, isClosed_univ.isLocallyClosed⟩,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, Set.iUnion_const _,
    fun _ ↦ hK.isPerfectConstantOn _⟩

/-- A zero object is perfect-constructible. -/
theorem isPerfectConstructible_of_isZero (hK : IsZero K) : IsPerfectConstructible K :=
  (isPerfectConstant_of_isZero hK).isPerfectConstructible

/-- Two perfect-constructible complexes have a common stratification: finitely many pairwise
disjoint constructible locally closed subsets that cover the space, on each of which both complexes
are perfect-constant. -/
theorem IsPerfectConstructible.exists_common_partition (hK : IsPerfectConstructible K)
    (hL : IsPerfectConstructible L) : ∃ (n : ℕ) (Z : Fin n → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧
      ∀ i, IsPerfectConstantOn K (Z i) ∧ IsPerfectConstantOn L (Z i) := by
  obtain ⟨m, V, hV, hVd, hVU, hVc⟩ := hK
  obtain ⟨n, W, hW, hWd, hWU, hWc⟩ := hL
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  refine ⟨m * n, fun i ↦ V (e i).1 ∩ W (e i).2, fun i ↦ ⟨(hV _).1.inter (hW _).1,
    (hV _).2.inter (hW _).2⟩, fun i j hij ↦ ?_, ?_, fun i ↦
      ⟨(hVc _).mono Set.inter_subset_left, (hWc _).mono Set.inter_subset_right⟩⟩
  · by_cases h : (e i).1 = (e j).1
    · have h' : (e i).2 ≠ (e j).2 := fun h' ↦ hij (e.injective (Prod.ext h h'))
      exact (hWd h').mono Set.inter_subset_right Set.inter_subset_right
    · exact (hVd h).mono Set.inter_subset_left Set.inter_subset_left
  · rw [e.surjective.iUnion_comp fun p ↦ V p.1 ∩ W p.2, Set.iUnion_prod', ← Set.iUnion_inter_iUnion,
      hVU, hWU, Set.univ_inter]

/-- The stalks of a perfect-constructible complex are perfect. -/
theorem IsPerfectConstructible.isPerfect_stalk (hK : IsPerfectConstructible K) (x : X) :
    IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) := by
  obtain ⟨n, Z, -, -, hU, hc⟩ := hK
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU ▸ Set.mem_univ x)
  exact (hc i).isPerfect_stalk hi

/-- The inverse image of a perfect-constructible complex along a spectral map from a quasi-separated
space to a quasi-compact space, for instance a spectral map of spectral spaces, is
perfect-constructible: the preimages of the strata stratify the source. -/
theorem IsPerfectConstructible.pullback [CompactSpace X] [QuasiSeparatedSpace Y]
    (hK : IsPerfectConstructible K) (f : Y ⟶ X) (hf : IsSpectralMap f) :
    IsPerfectConstructible ((derivedPullback f).obj K) := by
  obtain ⟨n, Z, hZ, hd, hU, hc⟩ := hK
  refine ⟨n, fun i ↦ f ⁻¹' Z i, fun i ↦ ⟨hf.isConstructible_preimage (hZ i).1,
    (hZ i).2.preimage hf.continuous⟩, fun i j hij ↦ (hd hij).preimage f, ?_,
    fun i ↦ (hc i).pullback f⟩
  rw [← Set.preimage_iUnion, hU, Set.preimage_univ]

/-- On a nonempty space, the constant complex associated with a complex `P` of modules is
perfect-constructible exactly when `P` is perfect. -/
@[simp]
theorem isPerfectConstructible_constantSheaf_iff [Nonempty X]
    {P : DerivedCategory (ModuleCat.{u} Λ)} :
    IsPerfectConstructible ((constantSheaf (Opens.grothendieckTopology X)
      (ModuleCat.{u} Λ)).mapDerivedCategory.obj P) ↔ IsPerfect Λ P :=
  ⟨fun h ↦ (h.isPerfect_stalk (Classical.arbitrary X)).of_iso
    ((Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategoryToId (constantSheafCompStalkFunctorIso _)).app P),
    fun h ↦ (isPerfectConstant_constantSheaf h).isPerfectConstructible⟩

/-- On a space with only the point `x`, a complex of sheaves is perfect-constructible exactly when
its stalk at `x` is a perfect complex of modules. -/
theorem isPerfectConstructible_iff_isPerfect_stalk [Subsingleton X] (x : X) :
    IsPerfectConstructible K ↔ IsPerfect Λ ((forget (ModuleCat.{u} Λ) X ⋙
      Presheaf.stalkFunctor (ModuleCat.{u} Λ) x).mapDerivedCategory.obj K) :=
  ⟨fun h ↦ h.isPerfect_stalk x, fun h ↦ (isPerfectConstant_constantSheaf h).isPerfectConstructible
    |>.of_iso ((Functor.mapDerivedCategoryCompIso _ _ ≪≫
      NatIso.mapDerivedCategoryToId
        (stalkFunctorCompConstantSheafIso (ModuleCat.{u} Λ) x)).app K)⟩

end PerfectConstructible

end TopCat.Sheaf

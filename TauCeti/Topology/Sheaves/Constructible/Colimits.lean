/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Topology.Sheaves.Constructible.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Topology.Constructible.Partition

/-!
# Finite colimits of constructible sheaves

Let `Λ` be a ring. The constructible sheaves of `Λ`-modules on a topological space are closed under
finite direct sums. On a quasi-compact and quasi-separated space with a basis of quasi-compact open
sets, for example a spectral space, they are closed under finite colimits. The ring
need not be noetherian: a morphism between constant sheaves with finitely generated source is
locally given by a homomorphism of modules, so a morphism of
constructible sheaves on such a space is constant on the members of a finite stratification.

## Main results

* `TopCat.Sheaf.IsFiniteConstantOn.biprod`: the direct sum of two sheaves which are finite constant
  on a subset is finite constant on it.
* `TopCat.Sheaf.IsConstructible.biprod`: the direct sum of two constructible sheaves on a
  topological space is constructible.
* `TopCat.Sheaf.IsConstructible.cokernel`: on a quasi-compact and quasi-separated space with a
  basis of quasi-compact open sets, the cokernel of a morphism of constructible sheaves is
  constructible.
* `TopCat.Sheaf.isClosedUnderFiniteColimits_isConstructible`: on such a space, constructible
  sheaves are closed under finite colimits.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, Remark 20.3 and Lemma 20.4.
-/

public section

open CategoryTheory Limits TopologicalSpace Topology Opposite Function

universe u

namespace TopCat.Sheaf

variable {Λ : Type u} [Ring Λ] {X T Y : TopCat.{u}}

-- The abbreviations of this file only shorten statements; rewriting must see through them.
private noncomputable abbrev cst (T : TopCat.{u}) :
    ModuleCat.{u} Λ ⥤ T.Sheaf (ModuleCat.{u} Λ) :=
  constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)

private noncomputable abbrev cadj (T : TopCat.{u}) :
    cst (Λ := Λ) T ⊣ (sheafSections (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)).obj (op ⊤) :=
  constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)
    (isTerminalTop (α := Opens T))

/-- The constant global section of the constant sheaf given by `m`. -/
private noncomputable abbrev sec (M : ModuleCat.{u} Λ) (m : M) : ((cst T).obj M).obj.obj (op ⊤) :=
  ((cadj T).unit.app M) m

private lemma map_sec {M N : ModuleCat.{u} Λ} (φ : M ⟶ N) (m : M) :
    ((cst T).map φ).hom.app (op ⊤) (sec M m) = sec N (φ m) :=
  (ConcreteCategory.congr_hom ((cadj T).unit.naturality φ) m).symm

/-- A map of constant sheaves with finitely generated source agrees with the constant map given by
its stalk near each point. -/
private lemma exists_nhds_eq {M N : ModuleCat.{u} Λ} [Module.Finite Λ M]
    (f : (cst T).obj M ⟶ (cst T).obj N) (t : T) :
    ∃ (φ : M ⟶ N) (W : Opens T), t ∈ W ∧ ∀ m : M,
      ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
        ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (sec N (φ m)) := by
  let φ : M ⟶ N := (stalkConstantSheafIso M t).inv ≫
    (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} Λ) t).map f.hom ≫ (stalkConstantSheafIso N t).hom
  have key : ∀ m : M, ∃ W : Opens T, t ∈ W ∧
      ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
        ((cst T).obj N).obj.map (homOfLE (le_top : W ≤ ⊤)).op (sec N (φ m)) := by
    intro m
    have hg (K : ModuleCat.{u} Λ) (k : K) :
        TopCat.Presheaf.germ ((cst T).obj K).obj ⊤ t (Opens.mem_top t) (sec K k) =
          (stalkConstantSheafIso K t).inv k :=
      ConcreteCategory.congr_hom (constantSheafAdj_unit_app_germ K t) k
    have h : TopCat.Presheaf.germ ((cst T).obj N).obj ⊤ t (Opens.mem_top t)
          (f.hom.app (op ⊤) (sec M m)) =
        TopCat.Presheaf.germ ((cst T).obj N).obj ⊤ t (Opens.mem_top t) (sec N (φ m)) := by
      rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, hg, hg]
      simp [φ]
    obtain ⟨W, hW, _, _, e⟩ :=
      TopCat.Presheaf.germ_eq _ t (Opens.mem_top t) (Opens.mem_top t) _ _ h
    exact ⟨W, hW, e⟩
  choose W hW hW' using key
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Λ) (M := M)
  let V : Opens T := s.inf W
  have hV : t ∈ V := by
    rw [← SetLike.mem_coe, Opens.coe_finset_inf]
    simp [hW]
  refine ⟨φ, V, hV, fun m ↦ ?_⟩
  let res := ((cst T).obj N).obj.map (homOfLE (le_top : V ≤ ⊤)).op
  have : Set.EqOn (((cadj T).unit.app M ≫ (f.hom.app (op ⊤)) ≫ res).hom)
      ((φ ≫ (cadj T).unit.app N ≫ res).hom) (s : Set M) := by
    intro a ha
    have hle : V ≤ W a := Finset.inf_le ha
    have := congr(((cst T).obj N).obj.map (homOfLE hle).op $(hW' a))
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Category.assoc]
      at this ⊢
    exact this
  exact LinearMap.congr_fun (LinearMap.ext_on hs this) m

/-- Two maps out of a constant sheaf which agree on the constant sections over an open set `W` have
equal inverse images along any map with values in `W`. -/
private lemma pullback_map_eq {M : ModuleCat.{u} Λ} {H : T.Sheaf (ModuleCat.{u} Λ)}
    (f g : (cst T).obj M ⟶ H) (ι : Y ⟶ T) (W : Opens T) (hι : ∀ y, ι y ∈ W)
    (h : ∀ m : M, H.obj.map (homOfLE (le_top : W ≤ ⊤)).op (f.hom.app (op ⊤) (sec M m)) =
      H.obj.map (homOfLE (le_top : W ≤ ⊤)).op (g.hom.app (op ⊤) (sec M m))) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map f =
      (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map g := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} Λ) ι
  suffices f ≫ adj.unit.app H = g ≫ adj.unit.app H by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj.unit_naturality,
      adj.unit_naturality]
    exact this
  apply ((cadj T).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp]
  refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
  simp only [ConcreteCategory.comp_apply, Functor.flip_obj_map, ObjectProperty.ι_map]
  have htop : (Opens.map ι).obj ⊤ ≤ (Opens.map ι).obj W := fun y _ ↦ hι y
  have res : ∀ x : H.obj.obj (op ⊤),
      ((TopCat.Sheaf.pushforward (ModuleCat.{u} Λ) ι).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H)).obj.map
          (homOfLE (le_top : W ≤ ⊤)).op ((adj.unit.app H).hom.app (op ⊤) x) =
      (adj.unit.app H).hom.app (op W) (H.obj.map (homOfLE (le_top : W ≤ ⊤)).op x) := fun x ↦
    (ConcreteCategory.congr_hom ((adj.unit.app H).hom.naturality
      (homOfLE (le_top : W ≤ ⊤)).op) x).symm
  have inj : Function.Injective (((TopCat.Sheaf.pushforward (ModuleCat.{u} Λ) ι).obj
      ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H)).obj.map
        (homOfLE (le_top : W ≤ ⊤)).op) := by
    have : IsIso ((Opens.map ι).map (homOfLE (le_top : W ≤ ⊤))) :=
      ⟨homOfLE htop, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    -- sections of a direct image are by definition sections over the preimage
    change Function.Injective (((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj H).obj.map
      ((Opens.map ι).map (homOfLE (le_top : W ≤ ⊤))).op)
    exact (ConcreteCategory.bijective_of_isIso _).injective
  exact inj (by rw [res, res, h])

/-- The inclusion of a subset, as a morphism of topological spaces. -/
private abbrev incl (A : Set X) : TopCat.of A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- The restriction of `f` to `A` is a morphism of constant sheaves given by a homomorphism of
finitely generated modules. -/
private def IsFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    (A : Set X) : Prop :=
  ∃ (M N : ModuleCat.{u} Λ) (φ : M ⟶ N), Module.Finite Λ M ∧ Module.Finite Λ N ∧
    Nonempty (Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl A)).map f) ≅
      Arrow.mk ((cst (TopCat.of A)).map φ))

/-- The inverse image of a constant sheaf is the constant sheaf with the same value. -/
-- `TopCat.Sheaf.pullback _ ι` is by definition the sheaf pullback along `Opens.map ι`.
private noncomputable abbrev pullbackCst (ι : Y ⟶ T) (M : ModuleCat.{u} Λ) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).obj ((cst T).obj M) ≅ (cst Y).obj M :=
  (Opens.map ι).sheafPullbackConstantSheafIso (ModuleCat.{u} Λ) _ _ M

private lemma pullbackCst_naturality (ι : Y ⟶ T) {M N : ModuleCat.{u} Λ} (φ : M ⟶ N) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map ((cst T).map φ) ≫ (pullbackCst ι N).hom =
      (pullbackCst ι M).hom ≫ (cst Y).map φ :=
  (Opens.map ι).sheafPullbackConstantSheafIso_hom_naturality _ _ _ φ

private lemma preservesZeroMorphisms_pullback (ι : Y ⟶ T) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

private lemma preservesFiniteColimits_pullback (ι : Y ⟶ T) :
    PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- The direct sum of two sheaves which are finite constant on `Z` is finite constant on `Z`. -/
theorem IsFiniteConstantOn.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) :
    (F ⊞ G).IsFiniteConstantOn Z := by
  have := preservesZeroMorphisms_pullback (Λ := Λ) (incl Z)
  have := preservesFiniteColimits_pullback (Λ := Λ) (incl Z)
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := F) (Y := G)
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z))
  have := (cadj (Λ := Λ) (TopCat.of Z)).isLeftAdjoint
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := M) (Y := N)
    (cst (Λ := Λ) (TopCat.of Z))
  have : Module.Finite Λ (ModuleCat.of Λ (M × N)) := inferInstanceAs (Module.Finite Λ (M × N))
  exact isFiniteConstantOn_iff.2 ⟨M ⊞ N,
    Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm,
    ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z)).mapBiprod F G ≪≫
      biprod.mapIso eM eN ≪≫ ((cst _).mapBiprod M N).symm⟩⟩

/-- Two constructible sheaves are finite constant on the members of a common finite partition into
constructible locally closed sets. -/
private lemma IsConstructible.exists_common_partition {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) (hG : G.IsConstructible) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧
      ∀ i, F.IsFiniteConstantOn (Z i) ∧ G.IsFiniteConstantOn (Z i) := by
  obtain ⟨n, Z, hZ, hZd, hZU, hZF⟩ := isConstructible_iff.1 hF
  obtain ⟨m, W, hW, hWd, hWU, hWG⟩ := isConstructible_iff.1 hG
  refine ⟨Fin n × Fin m, inferInstance, fun p ↦ Z p.1 ∩ W p.2,
    fun p ↦ ⟨(hZ _).1.inter (hW _).1, (hZ _).2.inter (hW _).2⟩, fun p q hpq ↦ ?_, ?_,
    fun p ↦ ⟨(hZF _).mono Set.inter_subset_left, (hWG _).mono Set.inter_subset_right⟩⟩
  · by_cases h : p.1 = q.1
    · exact (hWd fun h' ↦ hpq (Prod.ext h h')).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hZd h).mono Set.inter_subset_left Set.inter_subset_left
  · rw [Set.iUnion_prod', ← Set.iUnion_inter_iUnion, hZU, hWU, Set.univ_inter]

/-- The direct sum of two constructible sheaves on a topological space is constructible. -/
theorem IsConstructible.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) : (F ⊞ G).IsConstructible :=
  let ⟨_, _, _, hZ, hd, hU, h⟩ := hF.exists_common_partition hG
  isConstructible_of_finite hZ hd hU fun i ↦ (h i).1.biprod (h i).2

/-- A morphism of sheaves which are finite constant on `Z` is finite constant near each point of
`Z`. -/
private lemma exists_isFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    {Z : Set X} (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) {z : X} (hz : z ∈ Z) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ A ⊆ Z, A ⊆ V → IsFiniteConstantMapOn f A := by
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  let g := eM.inv ≫ (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z)).map f ≫ eN.hom
  obtain ⟨φ, W, hzW, hW⟩ := exists_nhds_eq g ⟨z, hz⟩
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 W.isOpen
  refine ⟨V, hV, (hVW.symm ▸ hzW : (⟨z, hz⟩ : Z) ∈ Subtype.val ⁻¹' V), fun A hA hAV ↦ ?_⟩
  let ι : TopCat.of A ⟶ TopCat.of Z := TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩
  have hι : ∀ y, ι y ∈ W := fun y ↦ by
    rw [← SetLike.mem_coe, ← hVW]
    exact hAV y.property
  have hg := pullback_map_eq g ((cst _).map φ) ι W hι fun m ↦ by rw [map_sec]; exact hW m
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι
  let comp : TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl Z) ⋙ P ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (incl A) :=
    pullbackCompIsoOfEq (ModuleCat.{u} Λ) rfl
  have h1 : P.map g ≫ (pullbackCst ι N).hom = (pullbackCst ι M).hom ≫ (cst _).map φ := by
    rw [hg]
    exact pullbackCst_naturality ι φ
  refine ⟨M, N, φ, hM, hN, ⟨Arrow.isoMk ((comp.app F).symm ≪≫ P.mapIso eM ≪≫ pullbackCst ι M)
    ((comp.app G).symm ≪≫ P.mapIso eN ≪≫ pullbackCst ι N) ?_⟩⟩
  have h2 := comp.inv.naturality f
  simp only [g, Functor.map_comp, Category.assoc] at h1
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Category.assoc,
    Arrow.mk_hom]
  rw [reassoc_of% h2, ← h1]
  simp only [Iso.hom_inv_id_map_assoc]

section Cokernel

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- A morphism of constructible sheaves is a constant map on the members of a finite partition into
constructible locally closed sets. -/
private lemma IsConstructible.exists_partition_map {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) (hG : G.IsConstructible) (f : F ⟶ G) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, IsFiniteConstantMapOn f (Z i) := by
  obtain ⟨ι, _, Z, hZ, hZd, hZU, h⟩ := hF.exists_common_partition hG
  choose n W hW hWd hWU hWf using fun i ↦ (hZ i).1.exists_finite_partition (hZ i).2
    (hZ i).1.isCompact fun z hz ↦ exists_isFiniteConstantMapOn f (h i).1 (h i).2 hz
  refine ⟨Σ i, Fin (n i), inferInstance, fun p ↦ W p.1 p.2, fun p ↦ hW _ _, ?_, ?_,
    fun p ↦ hWf _ _⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hab
    obtain rfl | hij := eq_or_ne i j
    · have hne : a ≠ b := fun h' ↦ hab (by rw [h'])
      exact hWd i hne
    · exact (hZd hij).mono ((Set.subset_iUnion (W i) a).trans_eq (hWU i))
        ((Set.subset_iUnion (W j) b).trans_eq (hWU j))
  · simp only [Set.iUnion_sigma, hWU, hZU]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, the
cokernel of a morphism of constructible sheaves is constructible. -/
theorem IsConstructible.cokernel {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) (f : F ⟶ G) : (Limits.cokernel f).IsConstructible := by
  obtain ⟨ι, _, Z, hZ, hd, hU, h⟩ := hF.exists_partition_map hG f
  refine isConstructible_of_finite hZ hd hU fun i ↦ ?_
  have := preservesZeroMorphisms_pullback (Λ := Λ) (incl (Z i))
  have := preservesFiniteColimits_pullback (Λ := Λ) (incl (Z i))
  have := (cadj (Λ := Λ) (TopCat.of (Z i))).isLeftAdjoint
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := h i
  refine isFiniteConstantOn_iff.2 ⟨Limits.cokernel φ, Module.Finite.of_surjective
    (Limits.cokernel.π φ).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance), ⟨?_⟩⟩
  exact PreservesCokernel.iso _ f ≪≫ cokernel.mapIso _ _ (Arrow.leftFunc.mapIso e)
    (Arrow.rightFunc.mapIso e) (Arrow.w e.hom).symm ≪≫ (PreservesCokernel.iso (cst _) φ).symm

end Cokernel

section ObjectProperty

/-- Constructibility of sheaves of modules is invariant under isomorphism. -/
instance isClosedUnderIsomorphisms_isConstructible : ObjectProperty.IsClosedUnderIsomorphisms
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  ⟨fun e h ↦ h.of_iso e⟩

/-- The zero sheaf is constructible. -/
instance containsZero_isConstructible : ObjectProperty.ContainsZero
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  have h := isZero_zero (CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ))
  ⟨_, h, isConstructible_of_isZero h⟩

/-- Constructible sheaves on a topological space are closed under finite direct sums. -/
instance isClosedUnderFiniteCoproducts_isConstructible :
    ObjectProperty.IsClosedUnderFiniteCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) := by
  have : ObjectProperty.IsClosedUnderBinaryCoproducts
      (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
    ⟨fun F ⟨p⟩ ↦ ((p.prop_diag_obj ⟨.left⟩).biprod (p.prop_diag_obj ⟨.right⟩)).of_iso
      ((BinaryBiproduct.isColimit _ _).coconePointsIsoOfNatIso p.isColimit
        (diagramIsoPair p.diag).symm)⟩
  exact .mk'

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under cokernels. -/
instance isClosedUnderCokernels_isConstructible : ObjectProperty.IsClosedUnderCokernels
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) where
  cokernels_le := fun _ ⟨f, _, hk, hF, hG⟩ ↦
    (hF.cokernel hG f).of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso hk)

/-- Constructible sheaves on a quasi-compact and quasi-separated space with a basis of
quasi-compact open sets are closed under finite colimits. -/
instance isClosedUnderFiniteColimits_isConstructible : ObjectProperty.IsClosedUnderFiniteColimits
    (IsConstructible : ObjectProperty (X.Sheaf (ModuleCat.{u} Λ))) :=
  ObjectProperty.isClosedUnderFiniteColimits_of_isClosedUnderCokernels _

end ObjectProperty

end TopCat.Sheaf

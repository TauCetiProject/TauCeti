/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.Topology.Category.TopCat.SubsetInclusion
public import TauCeti.Topology.Sheaves.Constructible.Basic
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Topology.Constructible.Partition
import TauCeti.Topology.Sheaves.LocallyConstant.ConstantSheaf

/-!
# Finite colimits of constructible sheaves

Let `Λ` be a ring. The constructible sheaves of `Λ`-modules on a topological space are closed under
finite direct sums. On a quasi-compact and quasi-separated space with a basis of quasi-compact open
sets, for example a spectral space, they are closed under finite colimits. The ring
need not be noetherian: a morphism between constant sheaves with finitely generated source is
locally given by a homomorphism of modules, so a morphism of
constructible sheaves on such a space is constant on the members of a finite stratification.

## Main declarations

* `TopCat.Sheaf.IsFiniteConstantMapOn`: a morphism of sheaves is finite constant on a subset when
  its restriction is given by a homomorphism of finitely generated modules; see
  `TopCat.Sheaf.isFiniteConstantMapOn_iff`. It passes to smaller subsets and to isomorphic
  morphisms, and then the source, the target and the cokernel are finite constant on the subset.
* `TopCat.Sheaf.IsConstructible.exists_partition_map`: on a quasi-compact and quasi-separated space
  with a basis of quasi-compact open sets, a morphism of constructible sheaves is finite constant on
  the members of a finite constructible partition.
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

-- This abbreviation shortens statements. Rewriting must see through it.
private noncomputable abbrev cst (T : TopCat.{u}) :
    ModuleCat.{u} Λ ⥤ T.Sheaf (ModuleCat.{u} Λ) :=
  constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)

private lemma isLeftAdjoint_cst (T : TopCat.{u}) : (cst (Λ := Λ) T).IsLeftAdjoint :=
  (constantSheafAdj (Opens.grothendieckTopology T) (ModuleCat.{u} Λ)
    (isTerminalTop (α := Opens T))).isLeftAdjoint

/-- A morphism `f` of sheaves of `Λ`-modules is *finite constant on* a subset `A` when its
restriction to `A`, with the subspace topology, is isomorphic to the morphism of constant sheaves
given by a homomorphism of finitely generated modules. -/
def IsFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    (A : Set X) : Prop :=
  ∃ (M N : ModuleCat.{u} Λ) (φ : M ⟶ N), Module.Finite Λ M ∧ Module.Finite Λ N ∧
    Nonempty (Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A)).map f) ≅
      Arrow.mk ((cst (TopCat.of A)).map φ))

/-- The constant-value criterion: `f` is finite constant on `A` exactly when its restriction to `A`
is isomorphic, as an arrow, to the constant morphism of a homomorphism of finitely generated
modules. -/
theorem isFiniteConstantMapOn_iff {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X} :
    IsFiniteConstantMapOn f A ↔
      ∃ (M N : ModuleCat.{u} Λ) (φ : M ⟶ N), Module.Finite Λ M ∧ Module.Finite Λ N ∧
        Nonempty (Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
            (subsetInclusion A)).map f) ≅
          Arrow.mk ((constantSheaf (Opens.grothendieckTopology (TopCat.of A))
            (ModuleCat.{u} Λ)).map φ)) :=
  Iff.rfl

private lemma preservesZeroMorphisms_pullback (ι : Y ⟶ T) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

private lemma preservesFiniteColimits_pullback (ι : Y ⟶ T) :
    PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

/-- If `f` restricted to `Z` becomes the constant morphism of `φ` after inverse image along the
inclusion of `A` into `Z`, then `f` is finite constant on `A`. -/
private lemma isFiniteConstantMapOn_of_pullback_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G}
    {A Z : Set X} (hA : A ⊆ Z) {M N : ModuleCat.{u} Λ} {φ : M ⟶ N} [Module.Finite Λ M]
    [Module.Finite Λ N]
    (e : Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
        (TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩ :
          TopCat.of A ⟶ TopCat.of Z)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).map f)) ≅
      Arrow.mk ((cst (TopCat.of A)).map φ)) :
    IsFiniteConstantMapOn f A := by
  let comp : TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z) ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
        (TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩ :
          TopCat.of A ⟶ TopCat.of Z) ≅
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A) :=
    pullbackCompIsoOfEq (ModuleCat.{u} Λ) rfl
  exact ⟨M, N, φ, inferInstance, inferInstance,
    ⟨Arrow.isoOfNatIso comp.symm (Arrow.mk f) ≪≫ e⟩⟩

/-- The arrow comparison for the inverse image of a constant map of modules. -/
private noncomputable def pullbackConstantArrowIso (ι : Y ⟶ T) {M N : ModuleCat.{u} Λ}
    (φ : M ⟶ N) :
    Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).map ((cst T).map φ)) ≅
      Arrow.mk ((cst Y).map φ) :=
  -- `TopCat.Sheaf.pullback _ ι` is by definition the sheaf pullback along `Opens.map ι`.
  Arrow.isoOfNatIso ((Opens.map ι).constantSheafCompSheafPullbackIso (ModuleCat.{u} Λ)
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology Y)) (Arrow.mk φ)

/-- A constant morphism between finite modules is finite constant on every subset. -/
@[simp]
lemma isFiniteConstantMapOn_constantSheaf_map {M N : ModuleCat.{u} Λ}
    [Module.Finite Λ M] [Module.Finite Λ N] (φ : M ⟶ N) (A : Set X) :
    IsFiniteConstantMapOn
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).map φ) A :=
  ⟨M, N, φ, inferInstance, inferInstance, ⟨pullbackConstantArrowIso (subsetInclusion A) φ⟩⟩

/-- A morphism finite constant on `A` is finite constant on every subset of `A`. -/
theorem IsFiniteConstantMapOn.mono {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A A' : Set X}
    (h : IsFiniteConstantMapOn f A) (hA : A' ⊆ A) : IsFiniteConstantMapOn f A' := by
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := h
  let ι : TopCat.of A' ⟶ TopCat.of A :=
    TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩
  exact isFiniteConstantMapOn_of_pullback_iso hA (φ := φ)
    ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι).mapArrow.mapIso e ≪≫
      pullbackConstantArrowIso ι φ)

/-- Finite constancy of a morphism on a subset is invariant under isomorphism of arrows. -/
theorem IsFiniteConstantMapOn.of_iso {F G F' G' : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G}
    {g : F' ⟶ G'} {A : Set X} (e : Arrow.mk f ≅ Arrow.mk g) (h : IsFiniteConstantMapOn f A) :
    IsFiniteConstantMapOn g A := by
  obtain ⟨M, N, φ, hM, hN, ⟨e'⟩⟩ := h
  exact ⟨M, N, φ, hM, hN,
    ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion A)).mapArrow.mapIso e.symm ≪≫ e'⟩⟩

/-- The source of a morphism finite constant on `A` is finite constant on `A`. -/
theorem IsFiniteConstantMapOn.source {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X}
    (h : IsFiniteConstantMapOn f A) : F.IsFiniteConstantOn A := by
  obtain ⟨M, _, _, hM, _, ⟨e⟩⟩ := h
  exact isFiniteConstantOn_iff.2 ⟨M, hM, ⟨Arrow.leftFunc.mapIso e⟩⟩

/-- The target of a morphism finite constant on `A` is finite constant on `A`. -/
theorem IsFiniteConstantMapOn.target {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X}
    (h : IsFiniteConstantMapOn f A) : G.IsFiniteConstantOn A := by
  obtain ⟨_, N, _, _, hN, ⟨e⟩⟩ := h
  exact isFiniteConstantOn_iff.2 ⟨N, hN, ⟨Arrow.rightFunc.mapIso e⟩⟩

/-- The cokernel of a morphism finite constant on `A` is finite constant on `A`. -/
theorem IsFiniteConstantMapOn.cokernel {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G} {A : Set X}
    (h : IsFiniteConstantMapOn f A) : (Limits.cokernel f).IsFiniteConstantOn A := by
  have := preservesZeroMorphisms_pullback (Λ := Λ) (subsetInclusion A)
  have := preservesFiniteColimits_pullback (Λ := Λ) (subsetInclusion A)
  have := isLeftAdjoint_cst (Λ := Λ) (TopCat.of A)
  obtain ⟨M, N, φ, _, _, ⟨e⟩⟩ := h
  refine isFiniteConstantOn_iff.2 ⟨Limits.cokernel φ, ModuleCat.finite_cokernel φ, ⟨?_⟩⟩
  exact PreservesCokernel.iso _ f ≪≫ (Limits.coker _).mapIso e ≪≫
    (PreservesCokernel.iso (cst _) φ).symm

/-- The direct sum of two sheaves which are finite constant on `Z` is finite constant on `Z`. -/
theorem IsFiniteConstantOn.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} {Z : Set X}
    (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) :
    (F ⊞ G).IsFiniteConstantOn Z := by
  have := preservesZeroMorphisms_pullback (Λ := Λ) (subsetInclusion Z)
  have := preservesFiniteColimits_pullback (Λ := Λ) (subsetInclusion Z)
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := F) (Y := G)
    (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z))
  have := isLeftAdjoint_cst (Λ := Λ) (TopCat.of Z)
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct (X := M) (Y := N)
    (cst (Λ := Λ) (TopCat.of Z))
  exact isFiniteConstantOn_iff.2 ⟨M ⊞ N,
    (ModuleCat.isFG_iff _).mp ((ModuleCat.isFG Λ).prop_biprod_of_isClosedUnderBinaryProducts
      ((ModuleCat.isFG_iff M).mpr hM) ((ModuleCat.isFG_iff N).mpr hN)),
    ⟨(TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).mapBiprod F G ≪≫
      biprod.mapIso eM eN ≪≫ ((cst _).mapBiprod M N).symm⟩⟩

/-- The direct sum of two constructible sheaves on a topological space is constructible. -/
theorem IsConstructible.biprod {F G : X.Sheaf (ModuleCat.{u} Λ)} (hF : F.IsConstructible)
    (hG : G.IsConstructible) : (F ⊞ G).IsConstructible :=
  isConstructible_def.2 ((hF.hasConstructibleStratification_and hG).mono fun _ h ↦
    h.1.biprod h.2)

/-- A morphism of sheaves which are finite constant on `Z` is finite constant near each point of
`Z`. -/
lemma exists_isFiniteConstantMapOn {F G : X.Sheaf (ModuleCat.{u} Λ)} (f : F ⟶ G)
    {Z : Set X} (hF : F.IsFiniteConstantOn Z) (hG : G.IsFiniteConstantOn Z) {z : X} (hz : z ∈ Z) :
    ∃ V : Set X, IsOpen V ∧ z ∈ V ∧ ∀ A ⊆ Z, A ⊆ V → IsFiniteConstantMapOn f A := by
  obtain ⟨M, hM, ⟨eM⟩⟩ := isFiniteConstantOn_iff.1 hF
  obtain ⟨N, hN, ⟨eN⟩⟩ := isFiniteConstantOn_iff.1 hG
  let g := eM.inv ≫ (TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).map f ≫ eN.hom
  obtain ⟨φ, W, hzW, hW⟩ := exists_constantSheaf_map_app_eq g ⟨z, hz⟩
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 W.isOpen
  refine ⟨V, hV, (hVW.symm ▸ hzW : (⟨z, hz⟩ : Z) ∈ Subtype.val ⁻¹' V), fun A hA hAV ↦ ?_⟩
  let ι : TopCat.of A ⟶ TopCat.of Z := TopCat.ofHom ⟨Set.inclusion hA, continuous_inclusion hA⟩
  have hι : ∀ y, ι y ∈ W := fun y ↦ by
    rw [← SetLike.mem_coe, ← hVW]
    exact hAV y.property
  have hg := pullback_map_eq_of_forall_app_eq ι W hι hW
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} Λ) ι
  let e : Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).map f) ≅
      Arrow.mk g := Arrow.isoMk eM eN (by simp [g])
  refine isFiniteConstantMapOn_of_pullback_iso hA (φ := φ)
    (P.mapArrow.mapIso e ≪≫ ?_)
  -- The arrow functor applies the inverse image to the underlying morphism.
  change Arrow.mk (P.map g) ≅ Arrow.mk ((cst (TopCat.of A)).map φ)
  rw [hg]
  exact pullbackConstantArrowIso ι φ

section Cokernel

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, a morphism
of constructible sheaves is finite constant on the members of a finite partition into constructible
locally closed sets. -/
theorem IsConstructible.exists_partition_map {F G : X.Sheaf (ModuleCat.{u} Λ)}
    (hF : F.IsConstructible) (hG : G.IsConstructible) (f : F ⟶ G) :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → Set X),
      (∀ i, Topology.IsConstructible (Z i) ∧ IsLocallyClosed (Z i)) ∧
      Pairwise (Disjoint on Z) ∧ ⋃ i, Z i = Set.univ ∧ ∀ i, IsFiniteConstantMapOn f (Z i) := by
  obtain ⟨_, Z, hZ, hZd, hZU, h⟩ := TauCeti.hasConstructibleStratification_iff_exists_fin.1
    (hF.hasConstructibleStratification_and hG)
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
  exact isConstructible_of_finite hZ hd hU fun i ↦ (h i).cokernel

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

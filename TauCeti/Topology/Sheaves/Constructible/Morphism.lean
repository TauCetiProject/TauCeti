/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.SubsetInclusion
public import TauCeti.Topology.Sheaves.Constructible.Basic
import TauCeti.Topology.Constructible.Partition
import TauCeti.Topology.Sheaves.LocallyConstant.ConstantSheaf

/-!
# Finite constant morphisms of sheaves of modules

A morphism is finite constant on a subset when its restriction comes from a homomorphism
of finitely generated modules. This property passes to smaller subsets and isomorphic arrows.
On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets,
`IsConstructible.exists_partition_map` gives a finite partition into constructible locally
closed pieces on which the morphism between constructible sheaves is finite constant.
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

/-- If `f` restricted to `Z` becomes the constant morphism of `φ` after inverse image along the
inclusion of `A` into `Z`, then `f` is finite constant on `A`. -/
private lemma isFiniteConstantMapOn_of_pullback_iso {F G : X.Sheaf (ModuleCat.{u} Λ)} {f : F ⟶ G}
    {A Z : Set X} (hA : A ⊆ Z) {M N : ModuleCat.{u} Λ} {φ : M ⟶ N} [Module.Finite Λ M]
    [Module.Finite Λ N]
    (e : Arrow.mk ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
        (TopCat.ofHom (ContinuousMap.inclusion hA) :
          TopCat.of A ⟶ TopCat.of Z)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z)).map f)) ≅
      Arrow.mk ((cst (TopCat.of A)).map φ)) :
    IsFiniteConstantMapOn f A := by
  let comp : TopCat.Sheaf.pullback (ModuleCat.{u} Λ) (subsetInclusion Z) ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} Λ)
        (TopCat.ofHom (ContinuousMap.inclusion hA) :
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
    TopCat.ofHom (ContinuousMap.inclusion hA)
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
  let ι : TopCat.of A ⟶ TopCat.of Z := TopCat.ofHom (ContinuousMap.inclusion hA)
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

section Partition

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

end Partition

end TopCat.Sheaf

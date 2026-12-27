/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FilteredColimit
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Topology.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.QuasiSeparated

/-!
# Sheaf cohomology of quasi-compact open sets commutes with filtered colimits

Let `X` be a space with a basis of quasi-compact open sets, for example the space of a scheme. The
quasi-compact and quasi-separated open sets, and their finite coverings by quasi-compact open sets,
satisfy the conditions of `TauCeti.CategoryTheory.IsFiniteCechBasis`. So the cohomology of a
quasi-compact and quasi-separated open set commutes with small filtered colimits of abelian sheaves.
The space `X` itself need be neither quasi-compact nor quasi-separated.

## Main results

* `TauCeti.Topology.isFiniteCechBasis_finiteCompactCoverings`: the conditions hold.
* `TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation`:
  `Hⁿ(U, -)` preserves small filtered colimits for `U` open, quasi-compact and quasi-separated.
* `TauCeti.Topology.preservesColimitsOfShape_sheafSections`: the case `n = 0`, for the sections
  over `U` themselves, and `TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat`: the
  same for sheaves of modules.
* `TauCeti.Topology.preservesColimitsOfShape_functorH`: the same for `Hⁿ(X, -)` when `X` is
  quasi-compact and quasi-separated.

## References

* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739).
-/

public section

universe w w' u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

namespace TauCeti.Topology

variable (X : TopCat.{u})

/-- The finite coverings of an open set by quasi-compact open sets. -/
def finiteCompactCoverings (U : Opens X) : Set (PreZeroHypercover.{u} U) :=
  {E | Finite E.I₀ ∧ (∀ i, IsCompact (E.X i : Set X)) ∧ ∀ x ∈ U, ∃ i, x ∈ E.X i}

variable {X}

@[simp]
lemma mem_finiteCompactCoverings_iff {U : Opens X} {E : PreZeroHypercover.{u} U} :
    E ∈ finiteCompactCoverings X U ↔
      Finite E.I₀ ∧ (∀ i, IsCompact (E.X i : Set X)) ∧ ∀ x ∈ U, ∃ i, x ∈ E.X i :=
  Iff.rfl

/-- On a space with a basis of quasi-compact open sets, the quasi-compact and quasi-separated open
sets and their finite coverings by quasi-compact open sets satisfy the conditions of
`IsFiniteCechBasis`. -/
theorem isFiniteCechBasis_finiteCompactCoverings [PrespectralSpace X] :
    IsFiniteCechBasis (Opens.grothendieckTopology X)
      (fun U ↦ IsCompact (U : Set X) ∧ IsQuasiSeparated (U : Set X))
      (finiteCompactCoverings X) where
  finite _ _ hE := (mem_finiteCompactCoverings_iff.1 hE).1
  sieve₀_mem {U} _ {E} hE x hx := by
    obtain ⟨i, hi⟩ := (mem_finiteCompactCoverings_iff.1 hE).2.2 x hx
    exact ⟨E.X i, E.f i, E.sieve₀_f i, hi⟩
  hasWidePullback _ _ _ _ _ := inferInstance
  widePullback_mem {_} hU {E} hE n a _ := by
    refine ⟨?_, hU.2.of_subset
      (SetLike.coe_subset_coe.2 (leOfHom (WidePullback.base fun k ↦ E.f (a k))))⟩
    rw [CompleteLattice.widePullback_eq_iInf, Opens.coe_iInf, ← Set.sInter_range]
    exact hU.2.isCompact_sInter_of_nonempty (Set.finite_range _) (Set.range_nonempty _)
      (Set.forall_mem_range.2 fun k ↦ SetLike.coe_subset_coe.2 (leOfHom (E.f (a k))))
      (Set.forall_mem_range.2 fun k ↦ (E.X (a k)).isOpen)
      (Set.forall_mem_range.2 fun k ↦ (mem_finiteCompactCoverings_iff.1 hE).2.1 _)
  exists_sieve₀_le {U} hU S hS := by
    -- Choose a quasi-compact open neighbourhood in the sieve for each point, then finitely many.
    have h (x : X) (hx : x ∈ U) : ∃ V : Opens X, IsCompact (V : Set X) ∧ x ∈ V ∧
        ∃ f : V ⟶ U, S f := by
      obtain ⟨W, f, hf, hxW⟩ := hS x hx
      obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVW⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxW W.isOpen
      exact ⟨⟨V, hVo⟩, hVc, hxV, (homOfLE hVW : (⟨V, hVo⟩ : Opens X) ⟶ W) ≫ f,
        S.downward_closed hf _⟩
    choose! V hVc hxV f hf using h
    obtain ⟨t, htU, ht⟩ := hU.1.elim_nhds_subcover (fun x ↦ (V x : Set X))
      fun x hx ↦ (V x).isOpen.mem_nhds (hxV x hx)
    let E : PreZeroHypercover.{u} U :=
      { I₀ := t
        X := fun x ↦ V x
        f := fun x ↦ (f x (htU x x.property)) }
    refine ⟨E, mem_finiteCompactCoverings_iff.2 ⟨inferInstanceAs (Finite t),
      fun x ↦ hVc _ (htU _ x.property), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨⟨y, hy⟩, hxy⟩
    · refine (Sieve.generate_le_iff _ _).2 ?_
      rintro _ _ ⟨x⟩
      exact hf _ (htU _ x.property)

/-- On a space with a basis of quasi-compact open sets, the cohomology of a quasi-compact and
quasi-separated open set commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation [PrespectralSpace X]
    {U : Opens X} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (n : ℕ)
    (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      (Sheaf.cohomologyPresheafFunctor.{u} (Opens.grothendieckTopology X) n ⋙
        (evaluation _ _).obj (op U)) :=
  (isFiniteCechBasis_finiteCompactCoverings
    (X := X)).preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation ⟨hU, hU'⟩ n I

/-- On a space with a basis of quasi-compact open sets, the sections of abelian sheaves over a
quasi-compact and quasi-separated open set commute with filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections [PrespectralSpace X] {U : Opens X}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (I : Type w)
    [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) := by
  have := preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation hU hU' 0 I
  refine preservesColimitsOfShape_of_natIso (F := Sheaf.cohomologyPresheafFunctor.{u}
    (Opens.grothendieckTopology X) 0 ⋙ (evaluation _ _).obj (op U)) (NatIso.ofComponents
    (fun F ↦ (TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv F U).toAddCommGrpIso)
    fun {F G} f ↦ ?_)
  ext x
  exact TauCeti.CategoryTheory.cohomologyZeroSectionsEquiv_naturality_right f U x

/-- On a space with a basis of quasi-compact open sets, the sections of sheaves of modules over a
quasi-compact and quasi-separated open set commute with filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections_moduleCat (Λ : Type u) [Ring Λ] [PrespectralSpace X]
    {U : Opens X} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (I : Type w)
    [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U)) := by
  let K := SmallModel.{u} I
  have : IsFiltered K := .of_equivalence (equivSmallModel I)
  have := preservesColimitsOfShape_sheafSections hU hU' K
  have := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
  have := Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification
    (J := Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) K
  -- the abelian group of sections of the underlying abelian sheaf is that of the module of sections
  have : PreservesColimitsOfShape K
      ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U) ⋙
        forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) :=
    inferInstanceAs (PreservesColimitsOfShape K
      (sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)))
  have : PreservesColimitsOfShape K
      ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U)) :=
    preservesColimitsOfShape_of_reflects_of_preserves _
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
  exact preservesColimitsOfShape_of_equiv (equivSmallModel I).symm _

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, sheaf
cohomology commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_functorH [CompactSpace X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] (n : ℕ) (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I]
    [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH (Opens.grothendieckTopology X) n :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u}) :=
  (isFiniteCechBasis_finiteCompactCoverings (X := X)).preservesColimitsOfShape_functorH
    isTerminalTop ⟨isCompact_univ, isQuasiSeparated_univ⟩ n I

end TauCeti.Topology

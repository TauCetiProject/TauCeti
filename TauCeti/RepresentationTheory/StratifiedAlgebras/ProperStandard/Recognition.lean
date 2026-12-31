/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Head
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.QuotientFlag
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Recognizing proper standards from flags

Suppose each candidate maps to its labelled simple with strictly lower kernel,
and each standard has a flag by candidates in its own stratum. The covering
projectives force these maps to be surjective. The final quotient of each flag
gives a presentation of the corresponding candidate. The earlier factors have
no nonzero maps into the radical of the proper standard, so the presentation
kills exactly the traces defining that proper standard.

## References

* A. Frisk,
  [Two-step tilting for standardly stratified algebras](https://admjournal.luguniv.edu.ua/index.php/adm/article/download/998/527),
  §2.1, p. 40, (wPS3)–(wPS4). Here support replaces the simple-factor flag
  in (wPS3) so that recognition works without finite length.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (D : LabelledCovers.{u, v} R I)
  {W : I → ModuleCat.{v} R}

/-- A proper submodule of the standard lies in the comparison kernel if it has
a flag by quotients of projectives from outside the strictly lower strata. -/
theorem le_properStandardKernel_of_hasFiniteFlag (i : I)
    {K : Submodule R (standardQuotient D.P i)} (hne : K ≠ ⊤)
    {E : ExactStructure (ModuleCat.{v} R)} {s : Set I}
    (hk : E.hasFiniteFlag (ObjectProperty.ofObjOn W s) (ModuleCat.of R K))
    (hs : ∀ j ∈ s, ¬ j < i) (hq : ∀ j ∈ s, ∃ q : D.P j ⟶ W j, Epi q) :
    K ≤ properStandardKernel D i := by
  let k : ModuleCat.of R K ⟶ standardQuotient D.P i := ModuleCat.ofHom K.subtype
  have hK : K ≤ LinearMap.ker (standardHead D i le_rfl).hom :=
    le_ker_of_ne_top_of_isSuperfluous_ker (isSuperfluous_ker_standardHead D i le_rfl) hne
  have hz : (k ≫ properStandardπ D i) ≫ properStandardHead D i = 0 := by
    rw [Category.assoc, properStandardπ_properStandardHead]
    exact ModuleCat.hom_ext (LinearMap.le_ker_iff_comp_subtype_eq_zero.mp hK)
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (properStandardHead D i))
    (k ≫ properStandardπ D i) hz
  have hr := supportedOn_jacobson_properStandard D i
  rw [← ker_properStandardHead] at hr
  have hg0 : g = 0 := by
    refine hk.hom_eq_zero ?_ g
    intro X hX f
    obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hX
    obtain ⟨q, hq⟩ := hq j hj
    apply (comp_eq_zero_iff_of_epi (q ≫ e.inv)).mp
    exact (D.supportedOn_iff _ _).mp hr j (hs j hj) _
  rw [← ker_properStandardπ, LinearMap.le_ker_iff_comp_subtype_eq_zero]
  have hzero : k ≫ properStandardπ D i = 0 := by rw [← hg, hg0, zero_comp]
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, k, ModuleCat.hom_ofHom] using
    congrArg ModuleCat.Hom.hom hzero

/-- A flag within a stratum forces the candidate at the given label to map onto
its simple, provided the kernels have strictly lower support. -/
theorem epi_of_filteredBy_standardQuotient (i : I) (p : ∀ j, W j ⟶ D.L j)
    (hs : ∀ j ∈ Set.Icc i i,
      D.supportedOn (Set.Iio j) (ModuleCat.of R (LinearMap.ker (p j).hom)))
    (hf : filteredBy W (Set.Icc i i) (standardQuotient D.P i)) : Epi (p i) := by
  apply epi_of_ne_zero_to_simple
  intro hp
  obtain ⟨u, hu⟩ := D.exists_ne_zero_of_epi (standardHead D i le_rfl)
  refine hu (hf.hom_eq_zero_of_tgt ?_ u)
  intro X hX f
  obtain ⟨j, hj, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff W).mp hX
  have hz : (f ≫ e.hom) ≫ p j = 0 := by
    by_cases h : i = j
    · subst j
      rw [hp, comp_zero]
    exact (D.supportedOn_iff {j} _).mp ((D.supportedOn_simple_iff {j} j).mpr rfl) i h _
  obtain ⟨g, hg⟩ := KernelFork.IsLimit.lift' (ModuleCat.kernelIsLimit (p j)) (f ≫ e.hom) hz
  have hg0 : g = 0 := (D.supportedOn_iff _ _).mp (hs j hj) i (not_lt_of_ge hj.2) _
  apply (comp_eq_zero_iff_of_mono e.hom).mp
  rw [← hg, hg0, zero_comp]

/-- Recognize the proper standard at `i` using only the candidates in its stratum.
Their kernels over the simples must have strictly lower support, and they must filter
the standards in that stratum. No quotient presentations are required. -/
theorem nonempty_iso_properStandard_of_filteredBy (i : I) (p : ∀ j, W j ⟶ D.L j)
    (hs : ∀ j ∈ Set.Icc i i, D.supportedOn (Set.Iio j) (ModuleCat.of R (LinearMap.ker (p j).hom)))
    (hf : ∀ j ∈ Set.Icc i i, filteredBy W (Set.Icc j j) (standardQuotient D.P j)) :
    Nonempty (properStandard D i ≅ W i) := by
  have hp (j : I) (hj : j ∈ Set.Icc i i) : Epi (p j) :=
    epi_of_filteredBy_standardQuotient D j p
      (fun k hk ↦ hs k (Set.Icc_subset_Icc hj.1 hj.2 hk)) (hf j hj)
  have hquot (j : I) (hj : j ∈ Set.Icc i i) :=
    (exists_epi_of_filteredBy_standardQuotient D j le_rfl (hf j hj)
      (fun k hk _ _ ↦ ⟨p k, hp k (Set.Icc_subset_Icc hj.1 hj.2 hk)⟩)).2
  have hi : i ∈ Set.Icc i i := ⟨le_rfl, le_rfl⟩
  have := hp i hi
  obtain ⟨q, hq, hk⟩ := hquot i hi
  have hn : q ≠ 0 := fun hz ↦ Simple.not_isZero (D.L i)
    (IsZero.of_epi_eq_zero (q ≫ p i) (by rw [hz, zero_comp]))
  have hle := IsSemisimpleModule.jacobson_le_ker R R _ _ (p i).hom
  have : Mono (ModuleCat.ofHom (Submodule.inclusion hle)) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective hle)
  have he : LinearMap.ker q.hom = properStandardKernel D i := by
    refine le_antisymm ?_ ?_
    · refine le_properStandardKernel_of_hasFiniteFlag D i
        (LinearMap.ker_eq_top.not.mpr fun h ↦ hn (ModuleCat.hom_ext h)) hk
        (fun _ hj ↦ not_lt_of_ge hj.1) ?_
      intro j hj
      obtain ⟨qj, _, _⟩ := hquot j hj
      exact ⟨standardQuotientπ D.P j ≫ qj, inferInstance⟩
    · exact properStandardKernel_le_ker_of_supportedOn_jacobson D i
        ((D.supportedOn (Set.Iio i)).prop_of_mono (ModuleCat.ofHom (Submodule.inclusion hle))
          (hs i hi)) q
  exact ⟨((Submodule.quotEquivOfEq _ _ he.symm).trans
    (q.hom.quotKerEquivOfSurjective ((ModuleCat.epi_iff_surjective _).mp hq))).toModuleIso⟩

end TauCeti.StratifiedAlgebras

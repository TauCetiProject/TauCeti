/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Proper.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Filtration
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Recognition
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Recognition

/-!
# Frisk's criterion for weak proper stratification

Frisk asks for two families of witnesses. The projective presentations identify
the first family with the trace standards by `ker_eq_standardKernel_of_triangular`.
The flags within each stratum then identify the second family with the proper
standards by `nonempty_iso_properStandard_of_filteredBy`.

For recognition it suffices to bound the support of the kernels over the
labelled simples. The flags within each stratum then bound the support of
the first family as well. Frisk's two simple flags add exactly the requirement
that the standards have finite length. This holds automatically for Frisk's
finite-dimensional algebras over algebraically closed fields.

## References

* A. Frisk,
  [Two-step tilting for standardly stratified algebras](https://admjournal.luguniv.edu.ua/index.php/adm/article/download/998/527),
  §2.1, p. 40, (wPS1)–(wPS4).
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (D : LabelledCovers.{u, v} R I)

/-- Triangular presentations and flags within strata imply weak proper stratification
when the kernels over the labelled simples have strictly lower support. -/
theorem isWeaklyProperlyStratified_of_filteredBy {V W : I → ModuleCat.{v} R}
    (q : ∀ i, D.P i ⟶ V i) [∀ i, Epi (q i)] (b : ∀ i, W i ⟶ D.L i)
    (hq : ∀ i, filteredBy V (Set.Ioi i) (ModuleCat.of R (LinearMap.ker (q i).hom)))
    (hb : ∀ i, D.supportedOn (Set.Iio i) (ModuleCat.of R (LinearMap.ker (b i).hom)))
    (hf : ∀ i, filteredBy W (Set.Icc i i) (V i)) : IsWeaklyProperlyStratified D := by
  have hs (i : I) : D.supportedOn (Set.Iic i) (V i) := by
    refine D.filteredBy_le_supportedOn_of_ker Set.Icc_subset_Iic_self ?_ _ (hf i)
    intro j hj
    exact ⟨b j, (D.supportedOn_le_supportedOn_iff _ _).mpr (Set.Iio_subset_Iic hj.2) _ (hb j)⟩
  let e (i : I) := standardQuotientIsoOfKerEq D.P i (q i)
    (ker_eq_standardKernel_of_triangular D q i
      ((D.supportedOn _).prop_of_mono (ModuleCat.ofHom (LinearMap.range (q i).hom).subtype) (hs i))
      (hq i) (fun _ _ ↦ inferInstance))
  have hW (i : I) := (filteredBy W (Set.Icc i i)).prop_of_iso (e i).symm (hf i)
  have hw (i : I) := nonempty_iso_properStandard_of_filteredBy D i b
    (fun j _ ↦ hb j) (fun j _ ↦ hW j)
  refine (isWeaklyProperlyStratified_def D).mpr
    ⟨isPrestandardlyStratified_of_hasFiniteFlag_ker D q hs hq, fun i ↦ ?_⟩
  unfold filteredBy
  rw [ObjectProperty.ofObjOn_congr (s := Set.Icc i i) (fun j _ ↦ hw j)]
  exact hW i

/-- Weak proper stratification is equivalent to triangular presentations and flags
within strata with strictly lower kernels over the simples. These conditions force
the first family to have lower or equal support and the second to surject onto the simples. -/
theorem isWeaklyProperlyStratified_iff_exists :
    IsWeaklyProperlyStratified D ↔
      ∃ (V W : I → ModuleCat.{v} R) (q : ∀ i, D.P i ⟶ V i) (b : ∀ i, W i ⟶ D.L i),
        (∀ i, Epi (q i) ∧
          filteredBy V (Set.Ioi i) (ModuleCat.of R (LinearMap.ker (q i).hom))) ∧
        (∀ i, D.supportedOn (Set.Iio i) (ModuleCat.of R (LinearMap.ker (b i).hom))) ∧
        ∀ i, filteredBy W (Set.Icc i i) (V i) := by
  constructor
  · intro h
    obtain ⟨hs, hf⟩ := (isWeaklyProperlyStratified_def D).mp h
    refine ⟨standardQuotient D.P, properStandard D, standardQuotientπ D.P,
      properStandardHead D, fun i ↦ ⟨inferInstance, ?_⟩, fun i ↦ ?_, hf⟩
    · rw [ker_standardQuotientπ]
      exact (isPrestandardlyStratified_def D).mp hs i
    · rw [ker_properStandardHead]
      exact supportedOn_jacobson_properStandard D i
  · rintro ⟨V, W, q, b, hq, hb, hf⟩
    have : ∀ i, Epi (q i) := fun i ↦ (hq i).1
    exact isWeaklyProperlyStratified_of_filteredBy D q b (fun i ↦ (hq i).2) hb hf

/-- **Frisk's four conditions.** Weak proper stratification with finite-length standards
is equivalent to the existence of two families with triangular projective presentations,
the two prescribed simple flags, and proper standard flags within the strata. -/
theorem isWeaklyProperlyStratified_and_isFiniteLength_iff_exists :
    (IsWeaklyProperlyStratified D ∧ ∀ i, IsFiniteLength R (standardQuotient D.P i)) ↔
      ∃ (V W : I → ModuleCat.{v} R) (q : ∀ i, D.P i ⟶ V i)
        (a : ∀ i, V i ⟶ D.L i) (b : ∀ i, W i ⟶ D.L i),
        (∀ i, Epi (q i) ∧
          filteredBy V (Set.Ioi i) (ModuleCat.of R (LinearMap.ker (q i).hom))) ∧
        (∀ i, Epi (a i) ∧
          filteredBy D.L (Set.Iic i) (ModuleCat.of R (LinearMap.ker (a i).hom))) ∧
        (∀ i, Epi (b i) ∧
          filteredBy D.L (Set.Iio i) (ModuleCat.of R (LinearMap.ker (b i).hom))) ∧
        ∀ i, filteredBy W (Set.Icc i i) (V i) := by
  constructor
  · rintro ⟨h, hfin⟩
    obtain ⟨hs, hf⟩ := (isWeaklyProperlyStratified_def D).mp h
    refine ⟨standardQuotient D.P, properStandard D, standardQuotientπ D.P,
      fun i ↦ standardHead D i le_rfl, properStandardHead D, fun i ↦ ⟨inferInstance, ?_⟩,
      fun i ↦ ⟨inferInstance, ?_⟩, fun i ↦ ⟨inferInstance, ?_⟩, hf⟩
    · rw [ker_standardQuotientπ]
      exact (isPrestandardlyStratified_def D).mp hs i
    · rw [D.filteredBy_iff_isFiniteLength_and_supportedOn, ker_standardHead]
      let J := Module.jacobson R (standardQuotient D.P i)
      have := ModuleCat.mono_as_hom'_subtype J
      exact ⟨(hfin i).of_injective J.injective_subtype, (D.supportedOn (Set.Iic i)).prop_of_mono
        (ModuleCat.ofHom J.subtype) (supportedOn_standardQuotient D i)⟩
    · rw [D.filteredBy_iff_isFiniteLength_and_supportedOn, ker_properStandardHead]
      have h := (hfin i).of_surjective
        ((ModuleCat.epi_iff_surjective (properStandardπ D i)).mp inferInstance)
      exact ⟨h.of_injective (Submodule.injective_subtype _),
        supportedOn_jacobson_properStandard D i⟩
  · rintro ⟨V, W, q, a, b, h₁, h₂, h₃, h₄⟩
    have hq : ∀ i, Epi (q i) := fun i ↦ (h₁ i).1
    have hV (i : I) : IsFiniteLength R (V i) ∧ D.supportedOn (Set.Iic i) (V i) := by
      apply (D.filteredBy_iff_isFiniteLength_and_supportedOn _ _).mp
      exact ObjectProperty.prop_X₂_of_shortExact _
        (LinearMap.shortExact_shortComplexKer ((ModuleCat.epi_iff_surjective (a i)).mp (h₂ i).1))
        (h₂ i).2 (filteredBy_apply Set.self_mem_Iic)
    have hb := fun i ↦ ((D.filteredBy_iff_isFiniteLength_and_supportedOn _ _).mp (h₃ i).2).2
    refine ⟨(isWeaklyProperlyStratified_iff_exists D).mpr ⟨V, W, q, b, h₁, hb, h₄⟩,
      fun i ↦ ?_⟩
    let e := standardQuotientIsoOfKerEq D.P i (q i)
      (ker_eq_standardKernel_of_triangular D q i
        ((D.supportedOn _).prop_of_mono (ModuleCat.ofHom (LinearMap.range (q i).hom).subtype)
          (hV i).2) (h₁ i).2 (fun j _ ↦ hq j))
    exact (hV i).1.of_injective e.toLinearEquiv.injective

end TauCeti.StratifiedAlgebras

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Flag.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.Injective.Envelope.ArtinAlgebra
import TauCeti.Algebra.Module.ProjectiveCover.FinitePresentation
import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Dimension
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.FinitePresentation
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag

/-!
# Quotient closure of costandard filtrations

For a prestandard stratification with finite-length injective hulls of the simples,
left strength is equivalent to closure of proper costandard flags under quotients.
The forward implication applies
`IsPrestandardlyStratified.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero`
only to quotients of individual proper costandards.

For the converse it suffices to test the quotients of the injective
hulls by their simple socles. Dimension shifting gives vanishing of second extensions
of standards by simples, and finite presentation of the standard kernels lets us
apply `LabelledCovers.projective_of_ext_simple_eq_zero` to those kernels.

For a quasihereditary Artin algebra this gives the criterion with ordinary costandards.

## References

* V. Dlab and C. M. Ringel, *The module theoretical approach to quasi-hereditary algebras*
  (1992), Lemma 4.1.
* C. M. Ringel, [Iyama's finiteness theorem via strongly
  quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/iyama8.pdf),
  Appendix A1, Proposition, (1) and (6).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {A : Type u} [Ring A] {I : Type w} {E : I → ModuleCat.{v} A}

section Preorder

variable [Preorder I] {D : LabelledCovers.{u, v} A I} {ι : ∀ i, D.L i ⟶ E i}
  [∀ i, Injective (E i)]

/-- Under left strong prestandard stratification, finite flags by proper costandards
are closed under quotients when the proper costandards have finite length. -/
theorem IsLeftStronglyPrestandardlyStratified.isClosedUnderQuotients_properCostandardFlags
    (h : IsLeftStronglyPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hfin : ∀ i, IsFiniteLength A (properCostandard ι i)) :
    ((ExactStructure.abelian _).hasFiniteFlag
      (properCostandardObjects ι Set.univ)).IsClosedUnderQuotients where
  prop_of_epi f _ hX := by
    let := HasExt.standard (ModuleCat.{v} A)
    obtain ⟨hs, hp⟩ := (isLeftStronglyPrestandardlyStratified_def D).mp h
    let P := ObjectProperty.ofObj (standardQuotient D.P)
    have := P.isClosedUnderQuotients_extRightOrthogonal_of_hasProjectiveDimensionLE 1
      (fun _ ⟨i⟩ ↦ hp i)
    refine ExactStructure.hasFiniteFlag_of_epi ?_ f hX
    intro X Y g _ hfactor
    obtain ⟨j, -, ⟨e⟩⟩ := (ObjectProperty.ofObjOn_iff _).mp hfactor
    have hY := (hfin j).of_surjective ((ModuleCat.epi_iff_surjective (e.inv ≫ g)).mp inferInstance)
    refine (hs.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι hY).mpr ?_
    have ho : P.extRightOrthogonal 1 (properCostandard ι j) := by
      apply ObjectProperty.extRightOrthogonal_iff.mpr
      rintro _ ⟨i⟩
      exact hs.ext_standardQuotient_properCostandard_eq_zero hι
    exact fun i ↦ ObjectProperty.extRightOrthogonal_iff.mp
      ((P.extRightOrthogonal 1).prop_of_epi (e.inv ≫ g) ho) ⟨i⟩

/-- A prestandard stratification is left strong if the cokernels of the inclusions
of the labelled simples into their injective hulls have proper costandard flags. -/
theorem IsPrestandardlyStratified.isLeftStronglyPrestandardlyStratified_of_hasFiniteFlag_cokernel
    (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i))
    (hc : ∀ j, (ExactStructure.abelian _).hasFiniteFlag
      (properCostandardObjects ι Set.univ) (cokernel (ι j))) :
    IsLeftStronglyPrestandardlyStratified D := by
  let := HasExt.standard (ModuleCat.{v} A)
  rw [isLeftStronglyPrestandardlyStratified_iff_projective]
  refine ⟨h, fun i ↦ ?_⟩
  have := h.finitePresentation_of_hasFiniteFlag_standardObjects
    ((isPrestandardlyStratified_def D).mp h i)
  apply D.projective_of_ext_simple_eq_zero
  intro j
  -- Shift from the trace kernel to the standard, then from the simple to its cokernel.
  have hK := (standardKernel D.P i).shortExact_quotientShortComplex
  refine hK.ext_X₁_eq_zero_of_ext_X₃_eq_zero (n := 0) ?_
  intro x
  have := (hι j).mono
  have hs := cokernelSequence_shortExact (ι j)
  obtain ⟨y, rfl⟩ := (hs.extClass_postcomp_bijective_of_injective _ (n := 0) rfl).surjective x
  have hy : y = 0 := h.ext_eq_zero_of_hasFiniteFlag_standardObjects_properCostandardObjects hι
    ((ExactStructure.abelian _).le_hasFiniteFlag _ _
      (standardObjects_standardQuotient D.P (Set.mem_univ i))) (hc j) y
  rw [hy]
  exact map_zero _

/-- For a prestandard stratification with finite-length injective hulls of the simples,
left strength is equivalent to closure of proper costandard flags under quotients,
even for nonsingleton strata. -/
theorem isLeftStronglyPrestandardlyStratified_iff_isClosedUnderQuotients_properCostandardFlags
    (hι : ∀ i, IsEssentialMono (ι i))
    (hE : ∀ i, IsFiniteLength A (E i)) :
    IsLeftStronglyPrestandardlyStratified D ↔ IsPrestandardlyStratified D ∧
      ((ExactStructure.abelian _).hasFiniteFlag
        (properCostandardObjects ι Set.univ)).IsClosedUnderQuotients := by
  constructor
  · intro h
    exact ⟨((isLeftStronglyPrestandardlyStratified_def D).mp h).1,
      h.isClosedUnderQuotients_properCostandardFlags hι fun i ↦
        (hE i).of_injective
          ((ModuleCat.mono_iff_injective (properCostandardι ι i)).mp inferInstance)⟩
  · rintro ⟨h, hquot⟩
    let := HasExt.standard (ModuleCat.{v} A)
    refine h.isLeftStronglyPrestandardlyStratified_of_hasFiniteFlag_cokernel hι fun j ↦ ?_
    exact ObjectProperty.prop_of_epi _ (cokernel.π (ι j))
      ((h.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero hι (hE j)).mpr
        fun _ _ ↦ Ext.eq_zero_of_injective _)

end Preorder

variable [PartialOrder I] {D : LabelledCovers.{u, v} A I} {ι : ∀ i, D.L i ⟶ E i}
  [∀ i, Injective (E i)]

/-- **Ringel's quotient criterion.** A quasihereditary Artin algebra is left strongly
quasihereditary exactly when the costandard-filtered modules are closed under quotients. -/
theorem isLeftStronglyQuasihereditary_iff_isClosedUnderQuotients_costandardFlags
    (R : Type*) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]
    (hι : ∀ i, IsEssentialMono (ι i)) :
    IsLeftStronglyQuasihereditary D ↔ IsQuasihereditary D ∧
      ((ExactStructure.abelian _).hasFiniteFlag
        (costandardObjects E Set.univ)).IsClosedUnderQuotients := by
  have hE (i : I) := ((ModuleCat.isEssentialMono_iff _).mp (hι i)).2.isFiniteLength_of_finite R
  rw [isLeftStronglyQuasihereditary_def,
    isLeftStronglyPrestandardlyStratified_iff_isClosedUnderQuotients_properCostandardFlags hι hE,
    and_right_comm, ← isQuasihereditary_def]
  refine and_congr_right fun h ↦ ?_
  rw [((isQuasihereditary_def D).mp h).2.properCostandardObjects_eq_costandardObjects hι]

end TauCeti.StratifiedAlgebras

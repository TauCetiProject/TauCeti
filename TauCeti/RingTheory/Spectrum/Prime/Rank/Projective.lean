/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.LocalProperties.Invertible

/-!
# Finite flat modules of locally constant rank are projective

A finite projective module over a commutative ring `R` is free at every prime, and its rank
`Module.rankAtStalk` is locally constant on `Spec R`. This file proves the converse for finite
modules, without assuming them finitely presented: a module that is free at every prime is flat,
and a finite flat module of locally constant rank is finitely presented, hence projective.

The condition on the rank cannot be dropped. Let `R` be an infinite product of fields and `I` the
ideal of finitely supported families. Every `R`-module is flat, so `R ⧸ I` is finite and flat, but
it is not finitely presented, because `I` is not finitely generated.

## Main results

* `Module.flat_of_freeLocus_eq_univ`: a module that is free at every prime is flat.
* `Module.FinitePresentation.of_isLocallyConstant_rankAtStalk`: a finite flat module of locally
  constant rank is finitely presented.
* `Module.projective_iff_isLocallyConstant_rankAtStalk`: a finite flat module is projective if and
  only if its rank is locally constant.

## References

* [The Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX): characterizations of
  finite locally free modules.
-/

public section

open PrimeSpectrum

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A module that is free at every prime is flat. -/
theorem flat_of_freeLocus_eq_univ (h : freeLocus R M = Set.univ) : Module.Flat R M :=
  flat_of_localized_maximal _ fun P _ ↦ by
    have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      mem_freeLocus.1 (h ▸ Set.mem_univ (⟨P, inferInstance⟩ : PrimeSpectrum R))
    exact (flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl _).1 inferInstance

variable [Module.Finite R M] [Module.Flat R M]

/-- A finite flat module of locally constant rank is finitely presented. -/
theorem FinitePresentation.of_isLocallyConstant_rankAtStalk
    (h : IsLocallyConstant (rankAtStalk (R := R) M)) : Module.FinitePresentation R M := by
  -- The elements `g` such that the rank is constant on the basic open `D(g)` generate `R`.
  let s : Set R := {g | ∃ n, ∀ p ∈ basicOpen g, rankAtStalk M p = n}
  have hs : Ideal.span s = ⊤ := by
    by_contra! hs
    obtain ⟨m, _, hsm⟩ := Ideal.exists_le_maximal _ hs
    obtain ⟨_, ⟨g, rfl⟩, hgm, hg⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp
      ((h.isOpen_fiber (rankAtStalk M ⟨m, inferInstance⟩)).mem_nhds rfl)
    exact hgm (hsm (Ideal.subset_span ⟨_, fun p hp ↦ hg hp⟩))
  refine .of_localizationSpan s hs fun ⟨g, n, hg⟩ ↦ ?_
  refine .of_finite_of_flat_of_rankAtStalk_constant n fun q _ ↦ ?_
  rw [rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (.powers g) M)]
  exact hg _ ((localization_away_comap_range (Localization.Away g) g).subset ⟨_, rfl⟩)

variable (R M) in
/-- **A finite flat module is projective if and only if its rank is locally constant**
(Stacks, Tag 00NX). -/
theorem projective_iff_isLocallyConstant_rankAtStalk :
    Module.Projective R M ↔ IsLocallyConstant (rankAtStalk (R := R) M) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have := finitePresentation_of_projective R M
    exact isLocallyConstant_rankAtStalk
  · have := FinitePresentation.of_isLocallyConstant_rankAtStalk h
    exact Flat.projective_of_finitePresentation

end Module

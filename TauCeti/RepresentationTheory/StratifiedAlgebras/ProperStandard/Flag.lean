/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperStandard.Hom
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.QuotientFlag
import TauCeti.Algebra.Category.ModuleCat.Quotient

/-!
# Proper standard flags on standards

In a flag of a standard by proper standards, the last quotient is the canonical
proper standard up to automorphism. This identifies the penultimate term even when
the allowed labels include several members of the same stratum.

We apply the final quotient test of `exists_epi_of_filteredBy_standardQuotient`
and the division property of proper standard endomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] (D : LabelledCovers.{u, v} R I)
  (i : I)

/-- Every nonzero map from the standard to its proper standard has the same kernel. -/
theorem ker_eq_properStandardKernel_of_ne_zero
    {q : standardQuotient D.P i ⟶ properStandard D i} (hq : q ≠ 0) :
    LinearMap.ker q.hom = properStandardKernel D i := by
  obtain ⟨f, hf, -⟩ := existsUnique_properStandardπ_comp_eq D i
    (supportedOn_jacobson_properStandard D i) q
  have := isIso_of_properStandard_end_ne_zero D i f
    (fun h ↦ hq (by rw [← hf, h, comp_zero]))
  rw [← hf, ModuleCat.hom_comp, LinearMap.ker_comp_of_ker_eq_bot _
    ((ModuleCat.mono_iff_ker_eq_bot f).mp inferInstance), ker_properStandardπ]

/-- A standard has a flag by proper standards with labels in `s` exactly when its
label belongs to `s` and the comparison kernel has such a flag. -/
theorem filteredBy_properStandard_standardQuotient_iff {s : Set I} :
    filteredBy (properStandard D) s (standardQuotient D.P i) ↔
      i ∈ s ∧ filteredBy (properStandard D) s (ModuleCat.of R (properStandardKernel D i)) := by
  constructor
  · intro h
    obtain ⟨hi, q, hq, hk⟩ := exists_epi_of_filteredBy_standardQuotient D i le_rfl h
      (fun j _ _ ↦ ⟨properStandardHead D j, inferInstance⟩)
    have hn : q ≠ 0 := fun hz ↦ Simple.not_isZero (D.L i)
      (IsZero.of_epi_eq_zero (q ≫ properStandardHead D i) (by rw [hz, zero_comp]))
    rw [ker_eq_properStandardKernel_of_ne_zero D i hn] at hk
    exact ⟨hi, hk⟩
  · rintro ⟨hi, hk⟩
    exact ObjectProperty.prop_X₂_of_shortExact _
      (properStandardKernel D i).shortExact_quotientShortComplex hk (filteredBy_apply hi)

end TauCeti.StratifiedAlgebras

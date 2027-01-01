/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Endpoints
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head

/-!
# The last nonzero factor of a flag on a standard module

If the nonzero factors map onto their labelled simples, the head of the standard
forces the last nonzero factor to have the same label. Its kernel retains a flag,
which lets us recognize presentations of proper standards.

The last nonzero factor is supplied by the general endpoint theorem for finite flags.
Only the vanishing of maps to other labelled simples is specific to standards.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

open ExactStructure

universe u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I] (D : LabelledCovers.{u, v} R I)

/-- The last nonzero factor of a flag on a nonzero standard has the original label if
every other nonzero factor surjects onto its labelled simple. The kernel retains a flag. -/
theorem exists_epi_of_filteredBy_standardQuotient (i : I) (hi : i ≤ i)
    {V : I → ModuleCat.{v} R} {s : Set I}
    (h : filteredBy V s (standardQuotient D.P i))
    (hp : ∀ j ∈ s, i ≠ j → ¬ IsZero (V j) → ∃ p : V j ⟶ D.L j, Epi p) :
    i ∈ s ∧ ∃ q : standardQuotient D.P i ⟶ V i, Epi q ∧ q ≠ 0 ∧
      filteredBy V s (ModuleCat.of R (LinearMap.ker q.hom)) := by
  have hn : ¬ IsZero (standardQuotient D.P i) :=
    fun hz ↦ (isZero_standardQuotient_iff D i).mp hz hi
  obtain ⟨hi, hV, q, hq, hk⟩ := h.exists_epi_of_hom_eq_zero hn i (L := D.L)
    (fun _ _ hne _ ↦ hom_standardQuotient_simple_eq_zero D i hne) (by
      intro j hj hne hV
      obtain ⟨p, hp⟩ := hp j hj hne hV
      exact ⟨p, fun hz ↦ Simple.not_isZero _ (IsZero.of_epi_eq_zero p hz)⟩)
  exact ⟨hi, q, hq, fun hz ↦ hV (IsZero.of_epi_eq_zero q hz),
    (filteredBy V s).prop_of_iso (ModuleCat.kernelIsoKer q) hk⟩

end TauCeti.StratifiedAlgebras

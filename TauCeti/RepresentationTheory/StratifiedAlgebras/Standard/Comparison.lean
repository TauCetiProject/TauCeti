/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Endpoints
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Kernel
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.ProjectiveFlag

/-!
# Recovering standards from standard flags

The last factor of a flag of a standard has the same simple head. Thus an inclusion
of filtered classes gives a quotient comparison, and equality recovers every allowed
standard by comparing its trace kernel. Only reflexivity is required of each relation.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Lemma 2.18, the comparison of labelled objects and filtered classes.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  (B : ExactStructure (ModuleCat.{v} R)) [r : LE I] [Std.Refl r.le] (s : LE I)
  [Std.Refl s.le] {a b : Set I}

local notation "Δ[" t "]" => @standardQuotient R _ I t D.P
local notation "𝓕[" t "]" => (fun u ↦ ExactStructure.hasFiniteFlag B
  (@standardObjects R _ I t D.P u))

/-- Inclusion of standard flag classes preserves allowed labels and gives a deflation
from each old standard to the new standard of the same label. -/
theorem exists_isDeflation_standardQuotient_of_hasFiniteFlag_le
    (h : 𝓕[r] a ≤ 𝓕[s] b) {i : I} (hi : i ∈ a) :
    i ∈ b ∧ ∃ f : Δ[r] i ⟶ Δ[s] i, B.IsDeflation f := by
  let := r
  have hf := h _ (B.le_hasFiniteFlag (standardObjects D.P a) _
    (standardObjects_standardQuotient D.P hi))
  obtain ⟨j, hj, f, he⟩ := hf.exists_isDeflation_ofObjOn
    (fun hz ↦ (isZero_standardQuotient_iff D i).mp hz (Std.Refl.refl i))
  have := he.epi
  have hij : i = j := by
    let := s
    exact (eq_and_exists_iso_of_epi_standardQuotient D i (Std.Refl.refl j)
      (@standardQuotientπ R _ I r D.P i ≫ f)).1
  subst j
  exact ⟨hj, f, he⟩

/-- Equality of the two flag classes on a set detects the standards on that set. -/
theorem hasFiniteFlag_standardObjects_eq_iff :
    𝓕[r] a = 𝓕[s] a ↔ ∀ i ∈ a, Nonempty (Δ[r] i ≅ Δ[s] i) := by
  let := r
  refine ⟨fun h i hi ↦ ?_, fun h ↦ congrArg B.hasFiniteFlag (ObjectProperty.ofObjOn_congr h)⟩
  obtain ⟨_, f, hf⟩ := exists_isDeflation_standardQuotient_of_hasFiniteFlag_le D B s h.le hi
  obtain ⟨_, g, hg⟩ :=
    exists_isDeflation_standardQuotient_of_hasFiniteFlag_le (r := s) D B r h.ge hi
  have := hf.epi
  have := hg.epi
  apply (nonempty_iso_standardQuotient_iff_standardKernel_eq D.P s.le i).mpr
  exact le_antisymm
    ((letI := s; standardKernel_le_standardKernel_iff D r.le i).mpr
      ((D.supportedOn _).prop_of_epi f (supportedOn_standardQuotient D i)))
    ((standardKernel_le_standardKernel_iff D s.le i).mpr
      ((D.supportedOn _).prop_of_epi g (letI := s; supportedOn_standardQuotient D i)))

end TauCeti.StratifiedAlgebras

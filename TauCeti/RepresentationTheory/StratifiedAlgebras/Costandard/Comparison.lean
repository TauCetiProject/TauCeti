/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Endpoints
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Hom

/-!
# Recovering costandards from costandard flags

The initial factor of a flag of a costandard has the same simple socle. Mutual
inclusion of flag classes thus gives embeddings in both directions. When the ambient
module at a tested label is injective, the composite is invertible by its action on
the essential socle. No projective covers or transitivity are required.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Lemma 2.18, the comparison of labelled objects and filtered classes.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w}
  {L E : I → ModuleCat.{v} R} [∀ i, Simple (L i)] {ι : ∀ i, L i ⟶ E i}
  (hd : ∀ i j, Nonempty (L i ≅ L j) → i = j) (hι : ∀ i, IsEssentialMono (ι i))
  (B : ExactStructure (ModuleCat.{v} R)) [r : LE I] [Std.Refl r.le] (s : LE I)
  [Std.Refl s.le] {a b : Set I}

local notation "∇[" t "]" => @costandard R _ I t E
local notation "𝓕[" t "]" => (fun u ↦ ExactStructure.hasFiniteFlag B
  (@costandardObjects R _ I t E u))

include hd hι

/-- Inclusion of costandard flag classes preserves allowed labels and gives an inflation
from each new costandard at an old label into the old costandard. -/
theorem exists_isInflation_costandard_of_hasFiniteFlag_le
    (h : 𝓕[r] a ≤ 𝓕[s] b) {i : I} (hi : i ∈ a) :
    i ∈ b ∧ ∃ f : ∇[s] i ⟶ ∇[r] i, B.IsInflation f := by
  let := r
  have hf := h _ (B.le_hasFiniteFlag (costandardObjects E a) _
    (ObjectProperty.ofObjOn_apply (costandard E) hi))
  have := (hι i).mono
  let u := costandardLift E i (ι i)
    (socle_comp_eq_zero_of_not_le_of_distinct hd hι i (Std.Refl.refl i))
  obtain ⟨j, hj, f, hm⟩ := hf.exists_isInflation_ofObjOn
    (fun hz ↦ Simple.not_isZero _ (IsZero.of_mono u hz))
  have := hm.mono
  have hij : j = i := by
    by_contra hn
    have := (hι j).mono
    let v := (letI := s; costandardLift E j (ι j)
      (socle_comp_eq_zero_of_not_le_of_distinct hd hι j (Std.Refl.refl j)))
    have hz := (hι i).hom_eq_zero_of_not_iso (fun e ↦ hn (hd j i e))
      (v ≫ f ≫ costandardι E i)
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _ hz)
  subst j
  exact ⟨hj, f, hm⟩

/-- Equality of the two flag classes on a set detects the costandards on that set. -/
theorem hasFiniteFlag_costandardObjects_eq_iff (hinj : ∀ i ∈ a, Injective (E i)) :
    𝓕[r] a = 𝓕[s] a ↔ ∀ i ∈ a, Nonempty (∇[r] i ≅ ∇[s] i) := by
  let := r
  refine ⟨fun h i hi ↦ ?_, fun h ↦ congrArg B.hasFiniteFlag (ObjectProperty.ofObjOn_congr h)⟩
  obtain ⟨_, f, hf⟩ := exists_isInflation_costandard_of_hasFiniteFlag_le hd hι B s h.le hi
  obtain ⟨_, g, hg⟩ :=
    exists_isInflation_costandard_of_hasFiniteFlag_le (r := s) hd hι B r h.ge hi
  have := hf.mono
  have := hg.mono
  have := hinj i hi
  have := (hι i).mono
  have : IsIso (g ≫ f) := isIso_of_costandardLift_comp_ne_zero
    (socle_comp_eq_zero_of_not_le_of_distinct hd hι i (Std.Refl.refl i))
    (hι i) (g ≫ f) (hι i) (fun _ h ↦ h)
    (fun hz ↦ Simple.not_isZero _ (IsZero.of_mono_eq_zero _ hz))
  have : Epi f := epi_of_epi g f
  have : IsIso f := isIso_of_mono_of_epi f
  exact ⟨(asIso f).symm⟩

end TauCeti.StratifiedAlgebras

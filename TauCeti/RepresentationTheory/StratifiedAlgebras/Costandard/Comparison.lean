/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Endpoints
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Support
import TauCeti.CategoryTheory.Abelian.Injective.SimpleSocle

/-!
# Recovering costandards from costandard flags

The initial factor of a flag of a costandard has the same simple socle. Mutual
inclusion of flag classes thus gives mutual support bounds and identifies the
costandards inside their common injective envelopes.

## References

* M. Flores, Y. Kimura and B. Rognerud,
  [Combinatorics of quasi-hereditary structures](https://arxiv.org/abs/2004.04726),
  Lemma 2.18, the comparison of labelled objects and filtered classes.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} (hι : ∀ i, IsEssentialMono (ι i))
  (B : ExactStructure (ModuleCat.{v} R)) [r : Preorder I] (s : Preorder I) {a b : Set I}

local notation "∇[" t "]" => @costandard R _ I (@Preorder.toLE I t) E
local notation "𝓕[" t "]" => (fun u ↦ ExactStructure.hasFiniteFlag B
  (@costandardObjects R _ I (@Preorder.toLE I t) E u))

include hι

/-- Inclusion of costandard flag classes preserves allowed labels and embeds the new
costandard at each old label into the old costandard. -/
theorem exists_mono_costandard_of_hasFiniteFlag_le
    (h : 𝓕[r] a ≤ 𝓕[s] b) {i : I} (hi : i ∈ a) :
    i ∈ b ∧ ∃ f : ∇[s] i ⟶ ∇[r] i, Mono f := by
  let := r
  have hf := h _ (B.le_hasFiniteFlag (costandardObjects E a) _
    (ObjectProperty.ofObjOn_apply (costandard E) hi))
  have := (hι i).mono
  let u := costandardLift E i (ι i) (socle_comp_eq_zero_of_not_le hι i)
  obtain ⟨j, hj, f, hm⟩ := hf.exists_mono_ofObjOn
    (fun hz ↦ Simple.not_isZero _ (IsZero.of_mono u hz))
  have hij : j = i := by
    by_contra hn
    have := (hι j).mono
    let v := (letI := s; costandardLift E j (ι j) (socle_comp_eq_zero_of_not_le hι j))
    have hz := (hι i).hom_eq_zero_of_not_iso (fun e ↦ hn (D.distinct j i e))
      (v ≫ f ≫ costandardι E i)
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _ hz)
  subst j
  exact ⟨hj, f, hm⟩

/-- Equality of the two flag classes on a set detects the costandards on that set. -/
theorem hasFiniteFlag_costandardObjects_eq_iff [∀ i, Injective (E i)] :
    𝓕[r] a = 𝓕[s] a ↔ ∀ i ∈ a, Nonempty (∇[r] i ≅ ∇[s] i) := by
  let := r
  refine ⟨fun h i hi ↦ ?_, fun h ↦ congrArg B.hasFiniteFlag (ObjectProperty.ofObjOn_congr h)⟩
  obtain ⟨_, f, hf⟩ := exists_mono_costandard_of_hasFiniteFlag_le hι B s h.le hi
  obtain ⟨_, g, hg⟩ :=
    exists_mono_costandard_of_hasFiniteFlag_le (r := s) hι B r h.ge hi
  obtain ⟨e, _⟩ := exists_costandard_iso_of_supportedOn hι s.le i
    ((D.supportedOn _).prop_of_mono g (letI := s; supportedOn_costandard hι i))
    ((D.supportedOn _).prop_of_mono f (supportedOn_costandard hι i))
  exact ⟨e⟩

end TauCeti.StratifiedAlgebras

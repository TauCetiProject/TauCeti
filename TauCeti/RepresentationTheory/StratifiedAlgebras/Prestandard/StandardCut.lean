/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Restriction
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Head
import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.ProjectiveFlag
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal

/-!
# Detecting lower sets by standards

A set contains the supports of its standards and proper costandards exactly when
no map or first extension of standards goes into the set from its complement.
For the projective-cover step an epimorphism onto an excluded standard
extends across every allowed quotient by the vanishing of first extensions.
On the whole projective cover such an epimorphism would contradict the head label.

This lower-set test extends the standard side of Mazorchuk's quasihereditary criterion
to prestandard stratifications.

## References

* J. Külshammer, [Towards bound quivers for exact categories](https://arxiv.org/abs/2312.13205),
  Lemma 43 (Mazorchuk).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I]
  {D : LabelledCovers.{u, v} R I} {E : I → ModuleCat.{v} R}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
  [HasExt.{t} (ModuleCat.{v} R)] {s : Set I}

namespace IsPrestandardlyStratified

private theorem restrictFlag (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) {M : ModuleCat.{v} R}
    (hM : (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P Set.univ) M)
    (hz : ∀ j ∈ s, ∀ f : M ⟶ properCostandard ι j, f = 0) :
    (ExactStructure.abelian _).hasFiniteFlag (standardObjects D.P sᶜ) M := by
  refine hM.restrict_of_epi_mem
    (Q := fun X ↦ ∀ j ∈ s, ∀ f : X ⟶ properCostandard ι j, f = 0) hz ?_ ?_
  · intro X hX k _ q hq hk
    have := (hι k).mono
    have he := hX k hk ((q ≫ standardHead D k le_rfl) ≫ properCostandardSocle ι k)
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero _
      ((comp_eq_zero_iff_of_epi _).mp he))
  intro S hS h₃ h₂ j hj f
  obtain ⟨k, _, ⟨e⟩⟩ := (standardObjects_iff D.P).mp h₃
  have hs := (ExactStructure.abelian_conflation S).mp hS
  obtain ⟨g, hg⟩ := hs.exists_f_comp_eq_of_ext_eq_zero
    (ext_eq_zero_of_iso e (h.ext_standardQuotient_properCostandard_eq_zero hι)) f
  rw [← hg, h₂ j hj g, comp_zero]

/-- A lower set for standard and proper-costandard supports is detected on the
standards alone, using only degrees zero and one. -/
theorem supportedOn_iff_standardQuotient_vanishing (h : IsPrestandardlyStratified D)
    (hι : ∀ i, IsEssentialMono (ι i)) (s : Set I) :
    (∀ j ∈ s, D.supportedOn s (standardQuotient D.P j) ∧
      D.supportedOn s (properCostandard ι j)) ↔
    ∀ i ∉ s, ∀ j ∈ s,
      (∀ f : standardQuotient D.P i ⟶ standardQuotient D.P j, f = 0) ∧
      ∀ x : Ext.{t} (standardQuotient D.P i) (standardQuotient D.P j) 1, x = 0 := by
  constructor
  · intro hs i hi j hj
    have hz := (D.supportedOn_iff _ _).mp (hs j hj).1
    refine ⟨fun f ↦ (comp_eq_zero_iff_of_epi (standardQuotientπ D.P i)).mp
      (hz i hi _), ?_⟩
    have hP := h.restrictFlag hι ((isPrestandardlyStratified_iff D).mp h |>.1 i)
      (s := s) (fun k hk ↦ (D.supportedOn_iff _ _).mp (hs k hk).2 i hi)
    have hK := ((hasFiniteFlag_P_iff D i).mp hP).2
    have hS := (standardKernel D.P i).shortExact_quotientShortComplex
    refine hS.ext_eq_zero_of_exists_f_comp_eq fun f ↦
      ⟨0, (comp_zero).trans (hK.hom_eq_zero ?_ f).symm⟩
    intro Z hZ g
    obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
    exact (comp_eq_zero_iff_of_epi (standardQuotientπ D.P k ≫ e.inv)).mp (hz k hk _)
  · intro hv j hj
    have hP (i : I) (hi : i ∉ s) := hasFiniteFlag_P_of_ext_eq_zero (s := sᶜ)
      (h.hasFiniteFlag_P i)
      (fun a ha b hb ↦ (hv a ha b (not_not.mp hb)).2) hi
    constructor
    · refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ (hP i hi).hom_eq_zero ?_ f
      intro Z hZ g
      obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
      exact (comp_eq_zero_iff_of_epi e.inv).mp ((hv k hk j hj).1 _)
    · refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ (hP i hi).hom_eq_zero ?_ f
      intro Z hZ g
      obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
      exact (comp_eq_zero_iff_of_epi e.inv).mp
        (hom_standardQuotient_properCostandard_eq_zero hι (fun e : k = j ↦ hk (e ▸ hj)) _)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras

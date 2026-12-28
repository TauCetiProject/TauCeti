/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.FilteredOrthogonality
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
  [HasExt.{t} (ModuleCat.{v} R)]

namespace IsPrestandardlyStratified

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
    have hP := h.hasFiniteFlag_sdiff_of_hom_properCostandard_eq_zero hι (h.hasFiniteFlag_P i)
      (s := s) (fun k hk ↦ (D.supportedOn_iff _ _).mp (hs k hk.2).2 i hi)
    have hK := ((hasFiniteFlag_P_iff D i).mp hP).2
    have hS := (standardKernel D.P i).shortExact_quotientShortComplex
    refine hS.ext_eq_zero_of_exists_f_comp_eq fun f ↦
      ⟨0, (comp_zero).trans (hK.hom_eq_zero ?_ f).symm⟩
    intro Z hZ g
    obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
    exact (comp_eq_zero_iff_of_epi (standardQuotientπ D.P k ≫ e.inv)).mp (hz k hk.2 _)
  · intro hv j hj
    have hP (i : I) (hi : i ∉ s) := hasFiniteFlag_P_of_ext_eq_zero (s := sᶜ)
      (h.hasFiniteFlag_P i)
      (fun a ha b hb ↦ (hv a ha.2 b (not_not.mp hb.2)).2) hi
    constructor
    · refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ (hP i hi).hom_eq_zero ?_ f
      intro Z hZ g
      obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
      exact (comp_eq_zero_iff_of_epi e.inv).mp ((hv k hk.2 j hj).1 _)
    · refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ (hP i hi).hom_eq_zero ?_ f
      intro Z hZ g
      obtain ⟨k, hk, ⟨e⟩⟩ := (standardObjects_iff _).mp hZ
      exact (comp_eq_zero_iff_of_epi e.inv).mp
        (hom_standardQuotient_properCostandard_eq_zero hι (fun e : k = j ↦ hk.2 (e ▸ hj)) _)

end IsPrestandardlyStratified

end TauCeti.StratifiedAlgebras

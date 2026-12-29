/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtOrthogonal.Dimension
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.InjectiveDimension
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Envelope
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Flag
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Injective dimension criteria for costandards

For a quasihereditary Artin algebra, taking the injective envelopes of the labelled
simples and the bound one gives the homological tests for right strong quasiheredity.
The tests themselves work for arbitrary families of modules, with injectivity needed
for the cokernel test. The orthogonal tests require enough projectives.

These are dual to the criteria in C. M. Ringel,
[Iyama's finiteness theorem via strongly
quasi-hereditary algebras](https://arxiv.org/abs/0912.5001), Appendix A1.

The flag and cokernel tests dualize the formalization in `Standard/Dimension.lean`
(Tau Ceti PR #65500). The `ofObjOn` lemma in `Abelian/Injective/Dimension/Basic.lean`
generalizes the dual of its flag argument to arbitrary indexed families.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [LE I]

/-- Changing representatives and their injective envelopes preserves the injective
dimension of each costandard. -/
theorem injectiveDimension_costandard_eq_of_iso {L L' E E' : I → ModuleCat.{v} R}
    {ι : ∀ j, L j ⟶ E j} {ι' : ∀ j, L' j ⟶ E' j}
    (hι : ∀ j, IsInjectiveEnvelope (ι j).hom) (hι' : ∀ j, IsInjectiveEnvelope (ι' j).hom)
    (a : ∀ j, L j ≅ L' j) (i : I) :
    injectiveDimension (costandard E i) = injectiveDimension (costandard E' i) := by
  obtain ⟨_, b, _⟩ := exists_iso_costandard hι hι' a
  exact injectiveDimension_eq_of_iso (b i)

variable (E : I → ModuleCat.{v} R) (s : Set I)

/-- Uniform injective dimension bounds can be tested on all costandard flags. -/
theorem forall_hasInjectiveDimensionLT_costandard_iff_forall_of_hasFiniteFlag (d : ℕ) :
    (∀ i ∈ s, HasInjectiveDimensionLT (costandard E i) d) ↔
      ∀ M, (ExactStructure.abelian _).hasFiniteFlag (costandardObjects E s) M →
        HasInjectiveDimensionLT M d :=
  (ObjectProperty.forall_hasInjectiveDimensionLT_ofObjOn_iff (costandard E) s d).trans
    (ObjectProperty.forall_hasInjectiveDimensionLT_iff_forall_of_hasFiniteFlag _ d)

/-- Inside an injective module the costandard has injective dimension at most one
exactly when the quotient by it is injective. -/
theorem hasInjectiveDimensionLE_one_costandard_iff (i : I) [Injective (E i)] :
    HasInjectiveDimensionLE (costandard E i) 1 ↔ Injective (cokernel (costandardι E i)) :=
  ((cokernelSequence_shortExact (costandardι E i)).hasInjectiveDimensionLT_X₃_iff
    0 inferInstance).symm.trans injective_iff_hasInjectiveDimensionLT_one.symm

variable [HasExt.{t} (ModuleCat.{v} R)] [EnoughProjectives (ModuleCat.{v} R)]

/-- Subobject closure of the left Ext orthogonal detects a positive uniform
injective dimension bound on the selected costandards. -/
theorem forall_hasInjectiveDimensionLE_costandard_iff_isClosedUnderSubobjects (n : ℕ) :
    (∀ i ∈ s, HasInjectiveDimensionLE (costandard E i) (n + 1)) ↔
      ((costandardObjects E s).extLeftOrthogonal (n + 1)).IsClosedUnderSubobjects :=
  (ObjectProperty.forall_hasInjectiveDimensionLT_ofObjOn_iff (costandard E) s (n + 2)).trans
    ((costandardObjects E s).isClosedUnderSubobjects_extLeftOrthogonal_iff n).symm

/-- It suffices to test Ext against subobjects of projectives. -/
theorem forall_hasInjectiveDimensionLE_costandard_iff_extLeftOrthogonal_of_projective_of_mono
    (n : ℕ) :
    (∀ i ∈ s, HasInjectiveDimensionLE (costandard E i) (n + 1)) ↔
      ∀ ⦃K Q : ModuleCat.{v} R⦄ [Projective Q] (f : K ⟶ Q) [Mono f],
        (costandardObjects E s).extLeftOrthogonal (n + 1) K :=
  (ObjectProperty.forall_hasInjectiveDimensionLT_ofObjOn_iff (costandard E) s (n + 2)).trans
    (ObjectProperty.forall_hasInjectiveDimensionLE_iff_extLeftOrthogonal_of_projective_of_mono
      (costandardObjects E s) n)

end TauCeti.StratifiedAlgebras

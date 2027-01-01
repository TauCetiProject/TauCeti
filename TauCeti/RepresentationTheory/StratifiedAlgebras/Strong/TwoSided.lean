/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Strong.Basic
public import TauCeti.RingTheory.GlobalDimension
import TauCeti.Algebra.Module.Injective.Envelope.ArtinAlgebra
import TauCeti.Algebra.Module.ProjectiveCover.Detection
import TauCeti.CategoryTheory.Filtration.FiniteFlag.InjectiveDimension
import TauCeti.CategoryTheory.Preadditive.LeftPerfect
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCostandardFlag

/-!
# Global dimension for a two-sided strong order

For a left strong prestandard stratification, the first cosyzygy of a simple with
finite-length injective envelope has a proper costandard flag. Thus a bound on the
injective dimensions of the proper costandards gives a bound one higher on the simple.

For a quasihereditary Artin algebra, proper costandards are ordinary costandards.
When the same order is left and right strong, the global dimension is at most two.
Here right strength is expressed by the injective dimension bound on costandards.

## References

* K. Erdmann and A. Parker, [On the global and ∇-filtration dimensions of
  quasi-hereditary algebras](https://arxiv.org/pdf/math/0508156#page=3), after Lemma 1.1.3.
* C. M. Ringel, [Iyama's finiteness theorem via strongly quasi-hereditary algebras](
  https://www.math.uni-bielefeld.de/~ringel/opus/iyama8.pdf), Appendix A2(2).
  We use the dual argument, with quotients of injectives.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {A : Type u} [Ring A] {I : Type w} {E : I → ModuleCat.{v} A}

/-- For a left strong prestandard stratification, a simple with finite-length injective
envelope has injective dimension at most one more than a uniform bound for the proper
costandards. The labels may form a preorder. -/
theorem IsLeftStronglyPrestandardlyStratified.hasInjectiveDimensionLE_simple [Preorder I]
    {D : LabelledCovers.{u, v} A I} {ι : ∀ i, D.L i ⟶ E i}
    (h : IsLeftStronglyPrestandardlyStratified D) (hι : ∀ i, IsInjectiveEnvelope (ι i).hom)
    {d : ℕ} (hd : ∀ i, HasInjectiveDimensionLE (properCostandard ι i) d)
    (j : I) (hj : IsFiniteLength A (E j)) :
    HasInjectiveDimensionLE (D.L j) (d + 1) := by
  let := HasExt.standard (ModuleCat.{v} A)
  have : ∀ i, Injective (E i) := fun i ↦ (hι i).injective_obj
  have := (hι j).isEssentialMono.mono
  have hs := cokernelSequence_shortExact (ι j)
  obtain ⟨hstr, hp⟩ := (isLeftStronglyPrestandardlyStratified_def D).mp h
  have hfin := hj.of_surjective
    ((ModuleCat.epi_iff_surjective (cokernel.π (ι j))).mp inferInstance)
  have hflag := (hstr.hasFiniteFlag_properCostandardObjects_iff_ext_eq_zero
    (fun i ↦ (hι i).isEssentialMono) hfin).mpr fun i x ↦ by
      have := hp i
      apply (hs.extClass_postcomp_bijective_of_injective (standardQuotient D.P i)
        (n := 0) rfl).injective
      exact (HasProjectiveDimensionLT.subsingleton (standardQuotient D.P i) 2 2 le_rfl _).elim _ _
  refine (hs.hasInjectiveDimensionLT_X₃_iff d inferInstance).mp ?_
  refine (ObjectProperty.forall_hasInjectiveDimensionLT_iff_forall_of_hasFiniteFlag
    (properCostandardObjects ι Set.univ) (d + 1)).mp ?_ _ hflag
  exact (ObjectProperty.forall_hasInjectiveDimensionLT_ofObjOn_iff
    (properCostandard ι) Set.univ (d + 1)).mp fun i _ ↦ hd i

/-- **Erdmann–Parker bound.** A left strongly quasihereditary Artin algebra has global
dimension at most two if the costandards for the same order have injective dimension
at most one. -/
theorem IsLeftStronglyQuasihereditary.globalDimension_le_two_of_hasInjectiveDimensionLE_costandard
    [PartialOrder I] {D : LabelledCovers.{u, v} A I} {ι : ∀ i, D.L i ⟶ E i}
    [Small.{v} A] (h : IsLeftStronglyQuasihereditary D)
    (R : Type*) [CommRing R] [IsArtinianRing R] [Algebra R A] [Module.Finite R A]
    (hι : ∀ i, IsInjectiveEnvelope (ι i).hom)
    (hd : ∀ i, HasInjectiveDimensionLE (costandard E i) 1) :
    globalDimension.{v} A ≤ 2 := by
  let := HasExt.standard (ModuleCat.{v} A)
  have := IsArtinianRing.of_finite R A
  have : ∀ i, Injective (E i) := fun i ↦ (hι i).injective_obj
  obtain ⟨hl, he⟩ := (isLeftStronglyQuasihereditary_def D).mp h
  have hp (i : I) : HasInjectiveDimensionLE (properCostandard ι i) 1 := by
    have := hd i
    exact hasInjectiveDimensionLT_of_iso
      (he.properCostandardIsoCostandard (fun k ↦ (hι k).isEssentialMono) i).symm 2
  refine (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat.{v} A) 2).mpr
    fun M ↦ (D.hasProjectiveDimensionLT_iff_forall_ext_simple_eq_zero M 3).mpr ?_
  intro j x
  have := hl.hasInjectiveDimensionLE_simple hι hp j
    ((hι j).isEssential_range.isFiniteLength_of_finite R)
  exact x.eq_zero_of_hasInjectiveDimensionLT 3 le_rfl

end TauCeti.StratifiedAlgebras

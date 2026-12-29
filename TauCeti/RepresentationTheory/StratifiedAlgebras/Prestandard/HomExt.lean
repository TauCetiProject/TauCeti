/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.HomExtStep
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.StandardCut
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.ProperCut
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential
import TauCeti.Algebra.Module.ProjectiveCover.HomDetection
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# The essential order from Hom and first extensions

An edge of the essential order records an occurrence of a simple in a standard
or a proper costandard. Project the edges to the fixed strata before taking
reflexive transitive closure. For prestandard stratifications with essential
injective envelopes of the simples, nonzero maps and first extensions between
standards generate this relation. If standards and proper costandards have finite
length, the reversed arrows between proper costandards also generate it.

To compare two preorders, only the competing one needs to be prestandardly
stratified. If the labelled standards agree, test its projective flags against
the original proper costandards. If the labelled proper costandards agree,
test the original standards against the competing proper costandards, using
first-extension vanishing to recover support. Only this second comparison
needs a length hypothesis, on the original standards.

The proof compares lower sets. Since the inverse image of a set of strata is
a set of labels, the comparison works for any map of labels. Taking that map
to be the identity recovers the result for individual labels.

## References

* J. Külshammer, [Towards bound quivers for exact categories](https://arxiv.org/abs/2312.13205),
  Lemma 43 (Mazorchuk's description in the quasihereditary case).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Relation

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

variable {I : Type w} {Λ : Type w'}

variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

variable [∀ i, Injective (E i)]

section Preorder

variable [Preorder I] [HasExt.{t} (ModuleCat.{v} R)]

/-- For a prestandard stratification, nonzero maps and first extensions between
standards generate the essential relation on strata. This extends Mazorchuk's
quasihereditary criterion (Külshammer, Lemma 43). -/
theorem IsPrestandardlyStratified.stratumEssentialLE_eq_reflTransGen_homExtStep_standardQuotient
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) (ρ : I → Λ) :
    stratumEssentialLE D ι ρ = ReflTransGen (Relation.Map (fun i j ↦
      homExtStep.{t} (standardQuotient D.P i) (standardQuotient D.P j)) ρ ρ) := by
  refine stratumEssentialLE_eq_of_supportedOn ι ρ fun s ↦ ?_
  simp only [not_homExtStep_iff]
  exact h.supportedOn_iff_standardQuotient_vanishing hι s

variable [∀ i, IsNoetherian R (standardQuotient D.P i)]
  [∀ i, IsArtinian R (standardQuotient D.P i)]
  [∀ i, IsNoetherian R (properCostandard ι i)]
  [∀ i, IsArtinian R (properCostandard ι i)]

/-- The dual criterion with fixed strata uses proper costandards and reverses the arrows. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_eq_reflTransGen_homExtStep_properCostandard
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i)) (ρ : I → Λ) :
    stratumEssentialLE D ι ρ = ReflTransGen (Relation.Map (fun i j ↦
      homExtStep.{t} (properCostandard ι j) (properCostandard ι i)) ρ ρ) := by
  refine stratumEssentialLE_eq_of_supportedOn ι ρ fun s ↦ ?_
  simp only [not_homExtStep_iff]
  exact h.supportedOn_iff_properCostandard_vanishing hι s fun _ _ ↦
    ⟨isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩,
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩⟩

end Preorder

section Minimality

variable [s : Preorder I] [Preorder Λ] {ρ : I → Λ}

/-- If the labelled standards agree, the competing prestandard stratification
bounds the essential relation of the original preorder `r`. Only the competing
preorder needs to make the map to strata monotone. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_standardQuotient
    (hs : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hρ : Monotone ρ) (r : Preorder I)
    (e : ∀ i, Nonempty ((letI := r.toLE; standardQuotient D.P i) ≅
      (letI := s.toLE; standardQuotient D.P i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  let := s
  have hΔ := ((stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mp
    (stratumEssentialLE_le hρ (fun i ↦ (hι i).mono))).1
  let := r
  apply (stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mpr
  refine ⟨fun j ↦ (D.supportedOn _).prop_of_iso (e j).some.symm (hΔ j), fun j ↦ ?_⟩
  -- A competing projective flag has only factors at or above its head label.
  let := s
  refine (D.supportedOn_iff _ _).mpr fun i hi f ↦ (hs.hasFiniteFlag_P i).hom_eq_zero ?_ f
  intro X hX g
  obtain ⟨k, hk, ⟨d⟩⟩ := (standardObjects_iff _).mp hX
  have hkj : k ≠ j := fun h ↦ hi (h ▸ hρ hk)
  -- Transport this factor to the original standard, where Hom vanishes off the diagonal.
  let := r
  exact (comp_eq_zero_iff_of_epi ((e k).some.hom ≫ d.inv)).mp
    (hom_standardQuotient_properCostandard_eq_zero hι hkj _)

/-- If the labelled proper costandards agree and the original standards have
finite length, the competing prestandard stratification bounds the essential
relation of `r`. The proper costandards need no length bound. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_properCostandard
    (hs : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (hρ : Monotone ρ) (r : Preorder I)
    [∀ i, IsNoetherian R (letI := r; standardQuotient D.P i)]
    [∀ i, IsArtinian R (letI := r; standardQuotient D.P i)]
    (e : ∀ i, Nonempty ((letI := r.toLT; properCostandard ι i) ≅
      (letI := s.toLT; properCostandard ι i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  let := s
  obtain ⟨hΔ, hC⟩ := (stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mp
    (stratumEssentialLE_le hρ (fun i ↦ (hι i).mono))
  let := r
  apply (stratumEssentialLE_le_iff (inferInstance : Preorder Λ)).mpr
  refine ⟨fun j ↦ ?_, fun j ↦ (D.supportedOn _).prop_of_iso (e j).some.symm (hC j)⟩
  let := HasExt.standard (ModuleCat.{v} R)
  -- Test the original standard against the competing proper costandards.
  let := s
  refine D.supportedOn_of_hom_eq_zero (C := properCostandard ι)
    (fun i _ ↦ ⟨_, (isEssentialMono_properCostandardSocle ι i (hι i)).mono⟩) ?_ ?_
  · intro i hi f
    let := r
    exact zero_of_comp_mono (e i).some.inv
      (hom_standardQuotient_properCostandard_eq_zero hι
        (fun h : j = i ↦ hi (h ▸ le_rfl)) _)
  · intro k hk _ i hi
    exact hs.ext_simple_properCostandard_eq_zero_of_supportedOn hι
      (fun h ↦ hi (le_trans h hk)) (hΔ k)

end Minimality

end TauCeti.StratifiedAlgebras

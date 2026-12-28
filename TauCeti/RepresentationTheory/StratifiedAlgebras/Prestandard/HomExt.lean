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

/-!
# The essential order from Hom and first extensions

An edge of the essential order records an occurrence of a simple in a standard
or a proper costandard. Project the edges to the fixed strata before taking
reflexive transitive closure. For prestandard stratifications with essential
injective envelopes of the simples, nonzero maps and first extensions between
standards generate this relation. If standards and proper costandards have finite
length, the reversed arrows between proper costandards also generate it.

To compare competing presentations, transport the first description across
isomorphisms of labelled standards. The competing order then bounds the
original essential relation. The reversed description gives the corresponding
bound when only the labelled proper costandards are preserved.

The proof compares lower sets. Since the inverse image of a set of strata is
a set of labels, the comparison works for any map of labels. Taking that map
to be the identity recovers the result for individual labels.

## References

* J. Külshammer, [Towards bound quivers for exact categories](https://arxiv.org/abs/2312.13205),
  Lemma 43 (Mazorchuk's description in the quasihereditary case).
-/

public section

open CategoryTheory CategoryTheory.Abelian Relation

namespace TauCeti.StratifiedAlgebras

universe t u v w w'

variable {I : Type w} {Λ : Type w'}

variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

variable [HasExt.{t} (ModuleCat.{v} R)]

variable [∀ i, Injective (E i)]

section Preorder

variable [Preorder I]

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

variable [r : Preorder I] [Preorder Λ] {ρ : I → Λ}

omit [HasExt.{t} (ModuleCat.{v} R)] in
/-- The essential relation lies below every competing presentation on the same
strata with isomorphic labelled standards. The map to strata need only be monotone
for the competing preorder. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_standardQuotient
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (s : Preorder I) (hs : letI := s; IsPrestandardlyStratified D)
    (hρ : letI := s; Monotone ρ)
    (e : ∀ i, Nonempty ((letI := r.toLE; standardQuotient D.P i) ≅
      (letI := s.toLE; standardQuotient D.P i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  -- Start with the original presentation, then switch to the competing preorder after transport.
  let := r
  let := HasExt.standard (ModuleCat.{v} R)
  have he : (fun i j ↦ homExtStep (standardQuotient D.P i) (standardQuotient D.P j)) =
      (letI := s.toLE; fun i j ↦ homExtStep (standardQuotient D.P i) (standardQuotient D.P j)) :=
    funext fun i ↦ funext fun j ↦ propext (Iso.homExtStep_congr (e i).some (e j).some)
  rw [h.stratumEssentialLE_eq_reflTransGen_homExtStep_standardQuotient hι ρ, he]
  let := s
  rw [← hs.stratumEssentialLE_eq_reflTransGen_homExtStep_standardQuotient hι ρ]
  exact stratumEssentialLE_le hρ hι

omit [HasExt.{t} (ModuleCat.{v} R)] in
/-- In finite length, preserving just the labelled proper costandards also forces
the competing order to contain the essential relation. -/
theorem IsPrestandardlyStratified.stratumEssentialLE_le_of_iso_properCostandard
    [∀ i, IsNoetherian R (standardQuotient D.P i)]
    [∀ i, IsArtinian R (standardQuotient D.P i)]
    [∀ i, IsNoetherian R (properCostandard ι i)]
    [∀ i, IsArtinian R (properCostandard ι i)]
    (h : IsPrestandardlyStratified D) (hι : ∀ i, IsEssentialMono (ι i))
    (s : Preorder I) (hs : letI := s; IsPrestandardlyStratified D)
    (hρ : letI := s; Monotone ρ)
    (e : ∀ i, Nonempty ((letI := r.toLT; properCostandard ι i) ≅
      (letI := s.toLT; properCostandard ι i))) :
    letI := r; stratumEssentialLE D ι ρ ≤ (· ≤ ·) := by
  -- Start with the original presentation, then switch to the competing preorder after transport.
  let := r
  let := HasExt.standard (ModuleCat.{v} R)
  have he : (fun i j ↦ homExtStep (properCostandard ι j) (properCostandard ι i)) =
      (letI := s.toLT; fun i j ↦ homExtStep (properCostandard ι j) (properCostandard ι i)) :=
    funext fun i ↦ funext fun j ↦ propext (Iso.homExtStep_congr (e j).some (e i).some)
  rw [h.stratumEssentialLE_eq_reflTransGen_homExtStep_properCostandard hι ρ, he]
  have hP (i : I) : IsFiniteLength R (D.P i) :=
    isFiniteLength_of_hasFiniteFlag_standardObjects D.P
      (fun _ _ ↦ isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
      (h.hasFiniteFlag_P i)
  let := s
  have hΔ (i : I) := isFiniteLength_iff_isNoetherian_isArtinian.mp
    ((hP i).of_surjective ((ModuleCat.epi_iff_surjective (standardQuotientπ D.P i)).mp
      inferInstance))
  let : ∀ i, IsNoetherian R (standardQuotient D.P i) := fun i ↦ (hΔ i).1
  let : ∀ i, IsArtinian R (standardQuotient D.P i) := fun i ↦ (hΔ i).2
  let : ∀ i, IsNoetherian R (properCostandard ι i) :=
    fun i ↦ isNoetherian_of_linearEquiv (e i).some.toLinearEquiv
  let : ∀ i, IsArtinian R (properCostandard ι i) :=
    fun i ↦ isArtinian_of_linearEquiv (e i).some.toLinearEquiv
  rw [← hs.stratumEssentialLE_eq_reflTransGen_homExtStep_properCostandard hι ρ]
  exact stratumEssentialLE_le hρ hι

end Minimality

end TauCeti.StratifiedAlgebras

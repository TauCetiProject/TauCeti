/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential
import TauCeti.Algebra.Module.ProjectiveCover.HomDetection
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Orthogonal
import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Orthogonality
import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Hom

/-!
# Comparing prestandard stratifications on fixed strata

The essential relation of a preorder is contained in any order on the strata
that admits a prestandard stratification with the same labelled standards
and a monotone map to the strata. The proof tests the competing projective
flags against the original proper costandards.

If the original standards have finite length, agreement of the labelled proper
costandards also suffices. In this case first-extension vanishing lets us test
the support of each original standard by maps to the competing proper costandards.
Neither argument requires the original preorder to give a prestandard stratification.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w w'

variable {I : Type w} {Λ : Type w'}
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)]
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

end TauCeti.StratifiedAlgebras

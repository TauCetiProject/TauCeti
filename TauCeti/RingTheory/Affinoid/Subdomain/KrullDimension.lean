/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Affinoid.Subdomain.Basic

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Affinoid.FiniteQuotient
import TauCeti.RingTheory.Affinoid.Subdomain.Flat

/-!
# Dimension under affinoid restriction

A classical point has the same height in every affinoid subdomain containing it. Consequently
one can compute the dimension of a subdomain using only its classical trace and the ambient
ring, including for the empty subdomain. The height comparison uses flatness of restriction
and the equality of corresponding maximal ideals after extension, via Mathlib's dimension
formula for going down.
-/

public section

namespace TauCeti.IsAffinoidSubdomainMap

universe u

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

/-- The height of a classical point is unchanged by affinoid restriction. -/
theorem height_maximalSpectrumComap (h : IsAffinoidSubdomainMap φ U) (hA : IsAffinoidAlgebra K A)
    (y : MaximalSpectrum B) :
    (h.isAffinoidAlgebra.maximalSpectrumComap φ y).asIdeal.height = y.asIdeal.height := by
  let := φ.toAlgebra
  have : Module.Flat A B := h.flat hA
  have := hA.isNoetherianRing
  have := h.isAffinoidAlgebra.isNoetherianRing
  have hmap := h.map_maximalSpectrumComap_asIdeal hA y
  rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal] at hmap ⊢
  have heq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (y.asIdeal.under A) y.asIdeal
  rw [Ideal.under_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, hmap,
    Ideal.map_quotient_self, Ideal.height_bot, add_zero] at heq
  exact heq.symm

/-- The dimension of an affinoid subdomain is the supremum of the ambient heights of its
classical points. The empty supremum is `⊥`, the dimension of the zero ring. -/
theorem ringKrullDim_eq_iSup_height (h : IsAffinoidSubdomainMap φ U) (hA : IsAffinoidAlgebra K A) :
    ringKrullDim B = ⨆ x ∈ U, (x.asIdeal.height : WithBot ℕ∞) := by
  rw [← h.range_maximalSpectrumComap hA, iSup_range]
  simp_rw [h.height_maximalSpectrumComap hA]
  refine le_antisymm ((ringKrullDim_le_iff_isMaximal_height_le _).mpr fun m hm ↦ ?_)
    (iSup_le fun y ↦ Ideal.height_le_ringKrullDim_of_isPrime)
  exact le_iSup (fun y : MaximalSpectrum B ↦ (y.asIdeal.height : WithBot ℕ∞)) ⟨m, hm⟩

end TauCeti.IsAffinoidSubdomainMap

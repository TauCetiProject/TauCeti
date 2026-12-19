/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.SystemOfParameters
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Systems of parameters along integral local extensions

For an injective integral extension of local rings, a list in the smaller ring
is a system of parameters exactly when its image is one. In particular one can
recognize parameters of the smaller ring from a parameter system chosen upstairs.
-/

public section

open IsLocalRing Ideal

namespace TauCeti

/-- Injective integral extensions of local rings preserve and reflect systems of
parameters. Neither ring needs to be Noetherian. -/
theorem isSystemOfParameters_map_iff_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    {xs : List R} :
    IsSystemOfParameters S (xs.map (algebraMap R S)) ↔ IsSystemOfParameters R xs := by
  rw [isSystemOfParameters_iff, isSystemOfParameters_iff, List.length_map,
    ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R), ← map_ofList]
  apply and_congr_right'
  constructor
  · intro h
    apply le_antisymm
    · rw [← comap_eq_maximalIdeal_of_isIntegral (R := R) (maximalIdeal S), ← h, comap_radical]
      exact radical_mono le_comap_map
    rw [radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hp⟩ ↦ ?_
    obtain ⟨Q, -, hQ, hQP⟩ := exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S)
      (by simp [← RingHom.ker_eq_comap_bot])
    rw [under_def] at hQP
    have hle : maximalIdeal S ≤ Q := h ▸ hQ.radical_le_iff.mpr
      (map_le_iff_le_comap.mpr (hQP.symm ▸ hP))
    rw [← hQP, ← comap_eq_maximalIdeal_of_isIntegral (R := R) (maximalIdeal S)]
    exact comap_mono hle
  · intro h
    apply le_antisymm
    · rw [← radical_map_maximalIdeal_of_isIntegral (R := R)]
      exact radical_mono (map_mono (h ▸ le_radical))
    rw [← radical_map_maximalIdeal_of_isIntegral (R := R), ← h]
    exact (radical_mono (map_radical_le _)).trans (radical_idem _).le

end TauCeti

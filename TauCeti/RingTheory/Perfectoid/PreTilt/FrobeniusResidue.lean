/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Residue

import Mathlib.RingTheory.WittVector.Identities

/-!
# Triviality of `φ ^ n ∘ g` on the Witt residue specialization

Let `A` be a local ring in which the prime `p` is not a unit, and let `g : A ≃+* A` be a ring
automorphism whose inverse `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`. Then `φ ^ n ∘ g`
acts trivially on `PreTilt.residue A p : PreTilt A p →+* ResidueField A`, and `φ ^ n ∘ W(g♭)` acts
trivially on `W(PreTilt A p) →+* W(ResidueField A)`.

Applying this to `𝓞_ℂ_[p]` and a Frobenius element `g⁻¹` for `p ^ n` on the valuation ring of
`ℚ̄_p` (`PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal`) yields triviality of
`φ ^ n ∘ W(g♭)` on the image of `W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`.

## Main results

* `PreTilt.residue_map_pow_prime_pow`, `PreTilt.residue_iterate_frobenius_map`: `φ ^ n ∘ g` acts
  trivially on `PreTilt.residue A p`.
* `TauCeti.WittVector.map_residue_iterate_frobenius_map`: `φ ^ n ∘ W(g♭)` acts trivially on
  `W(A♭) → W(ResidueField A)`.
* `PadicComplex.map_residue_iterate_frobenius_galoisEquiv`: triviality of `φ ^ n ∘ g` on the image
  of `W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`.

## Provenance

`PadicComplex.map_residue_iterate_frobenius_galoisEquiv` adapts
`New.Period.toWittResidue_smul_of_isFrob` in `src/Lib/PadicHodge/PeriodRings/Ainf.lean` in
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), working directly on zeroth coordinates of `PreTilt A p`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
-/

public section

open Ideal IsLocalRing

namespace PreTilt

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then
`PreTilt.residue A p (PreTilt.map p g x) ^ p ^ n = PreTilt.residue A p x`. -/
theorem residue_map_pow_prime_pow {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p (PreTilt.map p (g : A →+* A) x) ^ p ^ n = PreTilt.residue A p x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 x)
  have hga : Ideal.Quotient.mk (span {(p : A)}) (g a) =
      PreTilt.coeff 0 (PreTilt.map p (g : A →+* A) x) := by
    rw [PreTilt.coeff_map, ← ha, ModP.map_mk, RingEquiv.coe_toRingHom]
  rw [PreTilt.residue_eq_of_mk_eq_coeff_zero hga, PreTilt.residue_eq_of_mk_eq_coeff_zero ha]
  have hsub := (IsLocalRing.residue_eq_zero_iff _).mpr (hg (g a))
  rw [g.symm_apply_apply, map_sub, map_pow, sub_eq_zero] at hsub
  exact hsub.symm

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then `φ ^ n ∘ g` acts trivially on
`PreTilt.residue A p`. -/
theorem residue_iterate_frobenius_map {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p ((frobenius (PreTilt A p) p)^[n] (PreTilt.map p (g : A →+* A) x)) =
      PreTilt.residue A p x := by
  rw [iterate_frobenius, map_pow]
  exact residue_map_pow_prime_pow hg x

end PreTilt

namespace TauCeti.WittVector

open _root_.WittVector

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then `φ ^ n ∘ W(g♭)` acts trivially
on the Witt residue specialization `W(A♭) → W(ResidueField A)`. -/
theorem map_residue_iterate_frobenius_map {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (w : WittVector p (PreTilt A p)) :
    map (PreTilt.residue A p)
        ((WittVector.frobenius (p := p))^[n] (map (PreTilt.map p (g : A →+* A)) w)) =
      map (PreTilt.residue A p) w := by
  ext i
  simp only [map_coeff, WittVector.iterate_frobenius_coeff, map_pow]
  exact PreTilt.residue_map_pow_prime_pow hg (w.coeff i)

end TauCeti.WittVector

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- If `g⁻¹` is a Frobenius for `p ^ n` on the valuation ring of `ℚ̄_p`, then `φ ^ n ∘ g` acts
trivially on the image of `A_inf = W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`. -/
theorem map_residue_iterate_frobenius_galoisEquiv {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    {n : ℕ} (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ n) g⁻¹)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) ((WittVector.frobenius (p := p))^[n]
        (WittVector.map (PreTilt.map p (PadicComplexInt.galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          w)) = WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) w :=
  TauCeti.WittVector.map_residue_iterate_frobenius_map
    (PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal hg) w

end PadicComplex

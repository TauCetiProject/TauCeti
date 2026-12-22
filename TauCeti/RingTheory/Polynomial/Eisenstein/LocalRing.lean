/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

/-!
# Eisenstein polynomials over local rings

Over a local ring, an Eisenstein polynomial at the maximal ideal has a unit leading coefficient.

## Main results

* `Polynomial.IsEisensteinAt.isUnit_leadingCoeff`: over a local ring, a polynomial that is
  Eisenstein at the maximal ideal has unit leading coefficient.
* `Polynomial.IsEisensteinAt.exists_monic_aeval_eq_zero`: an Eisenstein polynomial can be scaled by
  a unit to a monic Eisenstein polynomial of the same degree with the same roots.
* `Polynomial.IsEisensteinAt.natDegree_eq_of_map_eq_monicOfCoeff`: an Eisenstein polynomial mapped
  onto `monicOfCoeff c` over a nontrivial commutative semiring has degree `n`.
-/

public section

open IsLocalRing

namespace Polynomial.IsEisensteinAt

variable {R : Type*} [CommSemiring R] [IsLocalRing R] {f : R[X]}

/-- Over a local ring, a polynomial that is Eisenstein at the maximal ideal has unit leading
coefficient. -/
theorem isUnit_leadingCoeff (hf : f.IsEisensteinAt (maximalIdeal R)) : IsUnit f.leadingCoeff :=
  notMem_maximalIdeal.mp hf.leading

/-- Over a local ring, an Eisenstein polynomial at the maximal ideal whose map to a nontrivial
commutative semiring equals `monicOfCoeff c` has degree `n`. -/
theorem natDegree_eq_of_map_eq_monicOfCoeff {S : Type*} [CommSemiring S] [Nontrivial S]
    (hf : f.IsEisensteinAt (maximalIdeal R)) {φ : R →+* S} {n : ℕ} {c : Fin n → S}
    (hmap : f.map φ = TauCeti.Polynomial.monicOfCoeff c) : f.natDegree = n :=
  TauCeti.Polynomial.natDegree_eq_of_map_eq_monicOfCoeff
    ((hf.isUnit_leadingCoeff).map φ).ne_zero hmap

variable {S : Type*} [Semiring S] [Algebra R S] {x : S}

/-- Over a local ring, an Eisenstein polynomial at the maximal ideal has a unit leading
coefficient, so scaling it by the inverse gives a monic Eisenstein polynomial of the same degree
with the same roots. -/
theorem exists_monic_aeval_eq_zero (hf : f.IsEisensteinAt (maximalIdeal R)) (hx : aeval x f = 0) :
    ∃ g : R[X], g.Monic ∧ g.IsEisensteinAt (maximalIdeal R) ∧ aeval x g = 0 ∧
      g.natDegree = f.natDegree := by
  obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp hf.leading
  have hdeg : (C (↑u⁻¹ : R) * f).natDegree = f.natDegree :=
    natDegree_C_mul_eq_of_mul_eq_one u.mul_inv
  have hmo : (C (↑u⁻¹ : R) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by simp [← hu])
  refine ⟨C (↑u⁻¹ : R) * f, hmo, ⟨?_, fun {n} hn ↦ ?_, fun h ↦ hf.notMem ?_⟩, by simp [hx], hdeg⟩
  · rw [hmo.leadingCoeff]
    exact (maximalIdeal.isMaximal R).ne_top ∘ (Ideal.eq_top_iff_one _).mpr
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_left _ _ (hf.mem (hdeg ▸ hn))
  · have := Ideal.mul_mem_left _ (u : R) h
    rwa [coeff_C_mul, ← mul_assoc, Units.mul_inv, one_mul] at this

end Polynomial.IsEisensteinAt

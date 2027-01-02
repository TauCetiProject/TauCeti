/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusCoefficients
public import TauCeti.RingTheory.KoszulComplex.Specialization

/-!
# Reduction of the logarithmic torus complex

The comparison sends each Laurent monomial to the same monomial over the
quotient. Reduction modulo `q - 1` therefore gives the logarithmic complex
at one, whose differential uses ordinary signed exponents.
-/

public section

noncomputable section

open CategoryTheory AddMonoidAlgebra ModuleCat

universe u

namespace TauCeti.QTorus

variable {R : Type u} [CommRing R] (q : Rˣ) (f : R) (ι : Type)

lemma changeCoefficients_surjective {S : Type u} [CommRing S] (σ : R →+* S)
    (hs : Function.Surjective σ) : Function.Surjective (changeCoefficients (ι := ι) σ) := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add y z hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩
  | single m r =>
    obtain ⟨a, rfl⟩ := hs r
    exact ⟨single m a, changeCoefficients_single _ _ _⟩

lemma exists_smul_of_changeCoefficients_eq_zero (x : AddMonoidAlgebra R (ι →₀ ℤ))
    (hx : changeCoefficients (Ideal.Quotient.mk (Ideal.span {f})) x = 0) :
    ∃ y, f • y = x := by
  classical
  have hd (m : ι →₀ ℤ) : f ∣ x.coeff m := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      ← coeff_mapRingHom (Ideal.Quotient.mk (Ideal.span {f})) x]
    have he : mapRingHom _ (Ideal.Quotient.mk (Ideal.span {f})) x = 0 := by
      simpa only [changeCoefficients_apply] using hx
    rw [he, coeff_zero]
    rfl
  choose g hg using hd
  refine ⟨ofCoeff (Finsupp.onFinset x.coeff.support
    (fun m ↦ if m ∈ x.coeff.support then g m else 0) ?_), ?_⟩
  · intro m hm
    by_contra h
    exact hm (ite_eq_right h)
  · ext m
    rw [coeff_smul_apply, coeff_ofCoeff, Finsupp.onFinset_apply, smul_eq_mul]
    split
    · exact (hg m).symm
    · rename_i h
      rw [mul_zero, Finsupp.notMem_support_iff.mp h]

variable [LinearOrder ι]

/-- Termwise reduction at a principal ideal identifies the logarithmic complex
with the one at the image of the parameter. -/
def reductionIso (t : (R ⧸ Ideal.span {f})ˣ)
    (h : Ideal.Quotient.mk (Ideal.span {f}) q = t) :
    ((extendScalars (Ideal.Quotient.mk (Ideal.span {f}))).mapHomologicalComplex _).obj
      (logComplex q ι) ≅ logComplex t ι := by
  let σ := Ideal.Quotient.mk (Ideal.span {f})
  have := isIso_koszulSpecializationMap (pairwise_commute_logDerivative q (ι := ι))
    (pairwise_commute_logDerivative t) (changeCoefficients σ)
    (logDerivative_changeCoefficients σ q t h)
    (changeCoefficients_surjective ι σ Ideal.Quotient.mk_surjective)
    (exists_smul_of_changeCoefficients_eq_zero f ι)
  exact asIso (koszulSpecializationMap _ _ _ (logDerivative_changeCoefficients σ q t h))

end TauCeti.QTorus

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Functoriality
public import TauCeti.RingTheory.Perfectoid.AMax.IdealEnvelope.Functoriality
import TauCeti.RingTheory.AdicCompletion.Localization.Subalgebra
import TauCeti.RingTheory.DividedPowers.Padic.Basic

/-!
# Comparison of the completed divided-power and maximal envelopes of an ideal

Let `I` be an ideal of a `ℤ_[p]`-algebra `A`. The divided-power envelope `D(I)` of `I` is contained
in `A[I/p]`, and `periodPDEnvelopeOfIdeal.completionToMax` is the map between the `p`-adic
completions induced by the inclusion. It sends the divided power `x ^ n / n!` of `x ∈ I` to
`(p ^ n / n!) (x / p) ^ n`.

A Frobenius lift `φ` on `A` satisfies `φ(x) ∈ p D(I)` for `x ∈ I`. Hence `φ` extends to a map from
the completion of `A[I/p]` to that of `D(I)`. Its composites with `completionToMax` are the
extensions of `φ` to the two completions. For Fontaine's kernel `I = ker θ` this is the inclusion
`φ(A_max) ⊆ A_cris`.

All these maps are determined by their values on `A`, because both completions have no
`p`-torsion. Whether `completionToMax` is injective is not discussed here.

## Main definitions

* `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusLiftToPD`: the extension of a Frobenius
  lift to a map from the completion of `A[I/p]` to that of `D(I)`.

## Main results

* `TauCeti.periodPDEnvelopeOfIdeal.completionToMax_dpow`: the value of the comparison map on divided
  powers.
* `TauCeti.periodPDEnvelopeOfIdeal.eq_completionToMax`: uniqueness of the comparison map.
* `TauCeti.periodPDEnvelopeOfIdeal.completionToMax_mapOfMem`: naturality of the comparison map.
* `TauCeti.periodPDEnvelopeOfIdeal.completionToMax_frobeniusLiftToPD`,
  `TauCeti.periodMaxEnvelopeOfIdeal.Completion.frobeniusLiftToPD_completionToMax`: both composites
  are the extensions of the Frobenius lift.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §§2.2–2.3.
* P. Colmez, *Espaces de Banach de dimension finie*, J. Inst. Math. Jussieu **1** (2002), 331–439,
  §8.5.
-/

public noncomputable section

open Ideal

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ_[p] A]
  [Algebra ℤ_[p] B] (I : Ideal A) {J : Ideal B}

namespace periodPDEnvelopeOfIdeal

/-- The inclusion of the divided-power envelope of `I` in `A[I/p]` sends `x ^ n / n!` to
`(p ^ n / n!) (x / p) ^ n`. -/
@[simp]
theorem toMax_inclusion_dp (x : I) (n : ℕ) :
    toMax p I (inclusion p I x (periodPDEnvelope.dp p A x n)) =
      algebraMap ℤ_[p] _ ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        periodMaxEnvelopeOfIdeal.divP p I x ^ n := by
  apply Subtype.ext
  rw [coe_toMax, coe_inclusion, periodPDEnvelope.coe_dp, PadicInt.inverse_factorial_mul_pow_eq]
  simp [IsScalarTower.algebraMap_apply ℤ_[p] A (periodMaxEnvelopeOfIdeal p I),
    IsScalarTower.algebraMap_apply ℤ_[p] A (Localization.Away (p : A))]

/-- The comparison map sends the divided power `x ^ n / n!` of `x ∈ I` to
`(p ^ n / n!) (x / p) ^ n`. -/
theorem completionToMax_dpow (x : I) (n : ℕ) :
    completionToMax p I ((Completion.dividedPowers p I).dpow n (algebraMap A _ (x : A))) =
      algebraMap ℤ_[p] _ ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) *
        periodMaxEnvelopeOfIdeal.Completion.divP p I x ^ n := by
  simp [← IsScalarTower.algebraMap_apply]

variable {I} in
/-- The comparison map is the only ring homomorphism between the completed envelopes which is the
identity on `A`. -/
theorem eq_completionToMax {g : Completion p I →+* periodMaxEnvelopeOfIdeal.Completion p I}
    (hg : ∀ a, g (algebraMap A _ a) = algebraMap A _ a) : g = completionToMax p I :=
  Completion.ringHom_ext p (periodMaxEnvelopeOfIdeal.Completion.isSMulRegular_natCast p I)
    fun a ↦ (hg a).trans ((completionToMax p I).commutes a).symm

variable {I} in
/-- The comparison map is natural for ring homomorphisms `f : A →+* B` with `f(I) ⊆ J + (p)`. For
a map of pairs `(A, I) → (B, J)`, the map `Completion.mapOfMem` is `Completion.map`, by
`Completion.mapOfMem_eq_map`. -/
theorem completionToMax_mapOfMem (f : A →+* B) (hf : I.map f ≤ J ⊔ span {(p : B)})
    (x : Completion p I) :
    completionToMax p J (Completion.mapOfMem p f (fun _ hx ↦
        algebraMap_mem_pdIdeal_of_mem_sup p J (hf (Ideal.mem_map_of_mem f hx))) x) =
      periodMaxEnvelopeOfIdeal.Completion.map p f hf (completionToMax p I x) := by
  refine RingHom.congr_fun
    (f := (completionToMax p J : Completion p J →+* periodMaxEnvelopeOfIdeal.Completion p J).comp
      (Completion.mapOfMem p f _))
    (g := (periodMaxEnvelopeOfIdeal.Completion.map p f hf).comp
      (completionToMax p I : _ →+* periodMaxEnvelopeOfIdeal.Completion p I)) ?_ x
  exact Completion.ringHom_ext p (periodMaxEnvelopeOfIdeal.Completion.isSMulRegular_natCast p J)
    fun a ↦ by simp

end periodPDEnvelopeOfIdeal

variable (φ : A →+* A) (hφ : DeltaRing.IsFrobeniusLift p φ)

namespace periodMaxEnvelopeOfIdeal.Completion

/-- A Frobenius lift `φ` on `A` extends to a map from the completion of `A[I/p]` to the completed
divided-power envelope of `I`, because `φ(x)` is divisible by `p` in the envelope for `x ∈ I`. -/
def frobeniusLiftToPD : Completion p I →+* periodPDEnvelopeOfIdeal.Completion p I :=
  lift (periodPDEnvelopeOfIdeal.Completion.isSMulRegular_natCast p I)
    ((algebraMap A (periodPDEnvelopeOfIdeal.Completion p I)).comp φ)
    (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
      have h := Ideal.mem_map_of_mem (algebraMap _ (periodPDEnvelopeOfIdeal.Completion p I))
        (periodPDEnvelopeOfIdeal.algebraMap_frobeniusLift_mem_span_natCast p I φ hφ hx)
      rwa [Ideal.map_span_natCast, ← IsScalarTower.algebraMap_apply] at h)

@[simp]
theorem frobeniusLiftToPD_algebraMap (a : A) :
    frobeniusLiftToPD p I φ hφ (algebraMap A (Completion p I) a) =
      algebraMap A (periodPDEnvelopeOfIdeal.Completion p I) (φ a) :=
  lift_algebraMap ..

/-- The map `frobeniusLiftToPD` is the only ring homomorphism between the completed envelopes which
extends the Frobenius lift on `A`. -/
theorem eq_frobeniusLiftToPD {g : Completion p I →+* periodPDEnvelopeOfIdeal.Completion p I}
    (hg : ∀ a, g (algebraMap A (Completion p I) a) =
      algebraMap A (periodPDEnvelopeOfIdeal.Completion p I) (φ a)) :
    g = frobeniusLiftToPD p I φ hφ :=
  eq_lift _ _ _ hg

/-- The composite of the comparison map with `frobeniusLiftToPD` is the extension of the Frobenius
lift to the completed divided-power envelope. -/
@[simp]
theorem frobeniusLiftToPD_completionToMax (x : periodPDEnvelopeOfIdeal.Completion p I) :
    frobeniusLiftToPD p I φ hφ (periodPDEnvelopeOfIdeal.completionToMax p I x) =
      periodPDEnvelopeOfIdeal.Completion.frobeniusLift p I φ hφ x :=
  RingHom.congr_fun (periodPDEnvelopeOfIdeal.Completion.eq_frobeniusLift p I φ hφ
    (g := (frobeniusLiftToPD p I φ hφ).comp
      (periodPDEnvelopeOfIdeal.completionToMax p I : _ →+* Completion p I)) fun a ↦ by simp) x

variable {I} in
/-- If `f` commutes with Frobenius lifts on `A` and `B`, then the maps which it induces on the
completed envelopes commute with `frobeniusLiftToPD`. -/
theorem frobeniusLiftToPD_map (ψ : B →+* B) (hψ : DeltaRing.IsFrobeniusLift p ψ) (f : A →+* B)
    (hf : I.map f ≤ J ⊔ span {(p : B)}) (hcomm : ψ.comp f = f.comp φ) (x : Completion p I) :
    frobeniusLiftToPD p J ψ hψ (map p f hf x) =
      periodPDEnvelopeOfIdeal.Completion.mapOfMem p f (fun _ hx ↦
        periodPDEnvelopeOfIdeal.algebraMap_mem_pdIdeal_of_mem_sup p J
          (hf (Ideal.mem_map_of_mem f hx))) (frobeniusLiftToPD p I φ hφ x) := by
  refine RingHom.congr_fun (f := (frobeniusLiftToPD p J ψ hψ).comp (map p f hf))
    (g := (periodPDEnvelopeOfIdeal.Completion.mapOfMem p f _).comp
      (frobeniusLiftToPD p I φ hφ)) ?_ x
  refine Subalgebra.ringHom_ext_adicCompletion_of_isLocalizationAway _ p
    (periodPDEnvelopeOfIdeal.Completion.isSMulRegular_natCast p J) fun a ↦ ?_
  simpa using congrArg (algebraMap B (periodPDEnvelopeOfIdeal.Completion p J))
    (RingHom.congr_fun hcomm a)

end periodMaxEnvelopeOfIdeal.Completion

namespace periodPDEnvelopeOfIdeal

open periodMaxEnvelopeOfIdeal.Completion (frobeniusLiftToPD frobeniusLiftToPD_completionToMax)

/-- The composite of `frobeniusLiftToPD` with the comparison map is the extension of the Frobenius
lift to the completion of `A[I/p]`. -/
@[simp]
theorem completionToMax_frobeniusLiftToPD (y : periodMaxEnvelopeOfIdeal.Completion p I) :
    completionToMax p I (frobeniusLiftToPD p I φ hφ y) =
      periodMaxEnvelopeOfIdeal.Completion.frobeniusLift p I φ hφ y :=
  RingHom.congr_fun (periodMaxEnvelopeOfIdeal.Completion.eq_frobeniusLift p I φ hφ
    (g := (completionToMax p I : _ →+* periodMaxEnvelopeOfIdeal.Completion p I).comp
      (frobeniusLiftToPD p I φ hφ)) fun a ↦ by simp) y

/-- The comparison map commutes with the extensions of a Frobenius lift. -/
theorem frobeniusLift_completionToMax (x : Completion p I) :
    periodMaxEnvelopeOfIdeal.Completion.frobeniusLift p I φ hφ (completionToMax p I x) =
      completionToMax p I (Completion.frobeniusLift p I φ hφ x) := by
  rw [← completionToMax_frobeniusLiftToPD, frobeniusLiftToPD_completionToMax]

end periodPDEnvelopeOfIdeal

end TauCeti

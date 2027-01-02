/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusTransport
public import TauCeti.RingTheory.QCalculus.Framing.TorusLocal
public import TauCeti.RingTheory.QCalculus.Framing.AdicLogarithmic
public import TauCeti.RingTheory.AdicCompletion.Map

/-!
# Divided Frobenius on the adically completed split torus

Complete the operators on the module of Laurent polynomials and restrict
scalars to the original base. The transported retraction criterion proves the
comparison on the completed logarithmic complexes for any ideal of definition
for which `[p]_q` stays regular.
-/

public section

noncomputable section

open CategoryTheory TauCeti.QCrys IsLocalRing

variable {R : Type*} [CommRing R]

/-- The completion action as an algebra homomorphism over the original base. -/
def AdicCompletion.mapEndAlg (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    Module.End R M →ₐ[R] Module.End R (AdicCompletion I M) :=
  AlgHom.ofLinearMap
    (LinearMap.restrictScalarsₗ R (AdicCompletion I R) _ _ R ∘ₗ AdicCompletion.map I)
    (by
      have h := map_one (AdicCompletion.mapEnd I M)
      rw [AdicCompletion.mapEnd_apply] at h
      exact congrArg (LinearMap.restrictScalars R) h)
    (fun x y ↦ by
      have h := map_mul (AdicCompletion.mapEnd I M) x y
      simp only [AdicCompletion.mapEnd_apply] at h
      exact congrArg (LinearMap.restrictScalars R) h)

@[simp]
lemma AdicCompletion.mapEndAlg_apply (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]
    (g : Module.End R M) (x : AdicCompletion I M) :
    AdicCompletion.mapEndAlg I M g x = AdicCompletion.map I g x :=
  (rfl)

namespace TauCeti.QTorus

variable (q : Rˣ) (p : ℕ) (I : Ideal R) (ι : Type*) [LinearOrder ι]

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)

/-- Signed logarithmic complex on the completed torus. -/
abbrev adicLogComplex := transportedComplex q (AdicCompletion.mapEndAlg I A)

/-- Power substitution on completed coefficients with divided target differential. -/
abbrev adicDividedPowerMap (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p)) :
    adicLogComplex (q ^ p) I ι ⟶ (adicLogComplex q I ι).principalDecalage
      (qInteger (q : R) p) (isSMulRegular_koszulCochainComplex_X _ _ hf) :=
  transportedPowerMap q p (AdicCompletion.mapEndAlg I A) hf

/-- The toric logarithmic model is the décalage of the completed difference complex. -/
def adicGammaIso (hq : IsSMulRegular R ((q : R) - 1))
    (hI : IsSMulRegular (AdicCompletion I A) ((q : R) - 1)) :
    (koszulCochainComplex (fun s : ι ↦ (framing q hq).adicGamma I s - 1)
      ((framing q hq).pairwise_commute_adicGammaSubOne I)).principalDecalage
      ((q : R) - 1) (isSMulRegular_koszulCochainComplex_X _ _ hI) ≅ adicLogComplex q I ι := by
  have he : (framing q hq (ι := ι)).adicLogQDeriv I =
      fun i ↦ AdicCompletion.mapEndAlg I A (logDerivative q i) := by
    funext i
    rw [QFraming.adicLogQDeriv, framing_logQDeriv]
    exact LinearMap.ext fun x ↦ (AdicCompletion.mapEndAlg_apply I _ x).symm
  simpa only [he] using (framing q hq (ι := ι)).principalDecalageAdicGammaIso I hI

variable [Finite ι] [IsLocalRing R] [CharP (ResidueField R) p]

theorem quasiIso_adicDividedPowerMap (hp : p ≠ 0) (hq : residue R (q : R) = 1)
    (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p)) :
    QuasiIso (adicDividedPowerMap q p I ι hf) :=
  quasiIso_transportedPowerMap q p _ hp
    (fun n hn ↦ (isUnit_laurentQInteger_of_not_dvd q p hq n hn).dvd) hf

end TauCeti.QTorus

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusDerivedReduction
public import TauCeti.RingTheory.QCalculus.Framing.TorusAdic
public import TauCeti.RingTheory.AdicCompletion.SemilinearReduction

/-!
# Derived reduction of the principal-adically completed torus

Specializing the completed coefficient operators through the first stage of
the adic tower gives the Laurent model over the quotient. For a regular
parameter this computes derived reduction, including at `q = 1`.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory ModuleCat TauCeti.DerivedDeRham AdicCompletion

universe w w' u

namespace TauCeti.QTorus

variable {R : Type u} [CommRing R] (q : Rˣ) (ι : Type) [LinearOrder ι] {f : R}

/-- Ordinary principal reduction after completion at the same parameter. -/
def adicReductionIso (t : (R ⧸ Ideal.span {f})ˣ)
    (h : Ideal.Quotient.mk (Ideal.span {f}) q = t) :
    (complexBaseChange (Ideal.Quotient.mk (Ideal.span {f}))).obj
      (adicLogComplex q (Ideal.span {f}) ι) ≅ logComplex t ι := by
  let σ := Ideal.Quotient.mk (Ideal.span {f})
  let u := changeCoefficients (ι := ι) σ
  let Φ := mapEndAlg (Ideal.span {f}) (AddMonoidAlgebra R (ι →₀ ℤ))
  have hu (s : ι) (x : AdicCompletion (Ideal.span {f}) (AddMonoidAlgebra R (ι →₀ ℤ))) :
      logDerivative t s (specialize u x) = specialize u (Φ (logDerivative q s) x) := by
    rw [show Φ = mapEndAlg (Ideal.span {f}) _ from rfl, mapEndAlg_apply]
    exact specialize_intertwine u _ _ (logDerivative_changeCoefficients σ q t h s) x
  have := isIso_koszulSpecializationMap
    (fun _ _ hs ↦ (pairwise_commute_logDerivative q hs).map Φ)
    (pairwise_commute_logDerivative t) (specialize u) hu
    (specialize_surjective u (changeCoefficients_surjective ι σ Ideal.Quotient.mk_surjective))
    (exists_smul_of_specialize_eq_zero u (exists_smul_of_changeCoefficients_eq_zero f ι))
  exact asIso (koszulSpecializationMap _ _ _ hu)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Derived reduction after principal completion, without Noetherian hypotheses. -/
def adicDerivedReductionIso (hf : IsRegular f)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ Ideal.span {f}))]
    (t : (R ⧸ Ideal.span {f})ˣ) (h : Ideal.Quotient.mk (Ideal.span {f}) q = t) :
    (derivedReduction (Ideal.span {f})).obj
      (Q.obj (adicLogComplex q (Ideal.span {f}) ι)) ≅ Q.obj (logComplex t ι) := by
  have hk : ∀ n, IsSMulRegular ((adicLogComplex q (Ideal.span {f}) ι).X n) f :=
    isSMulRegular_koszulCochainComplex_X _ _
      (isSMulRegular_torus hf.left.isSMulRegular).adicCompletion
  have := isIso_derivedExtendScalarsCounit_app (isRegular_iff_mem_nonZeroDivisors.mp hf) hk
  exact asIso ((derivedExtendScalarsCounit (Ideal.Quotient.mk (Ideal.span {f}))).app
    (adicLogComplex q (Ideal.span {f}) ι)) ≪≫ Q.mapIso (adicReductionIso q ι t h)

/-- Specialization of the `(q - 1)`-adically completed torus to ordinary Euler operators. -/
def adicDerivedSpecializationOneIso (hq : IsRegular ((q : R) - 1))
    [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ Ideal.span {(q : R) - 1}))] :
    (derivedReduction (Ideal.span {(q : R) - 1})).obj
      (Q.obj (adicLogComplex q (Ideal.span {(q : R) - 1}) ι)) ≅
      Q.obj (logComplex (1 : (R ⧸ Ideal.span {(q : R) - 1})ˣ) ι) :=
  adicDerivedReductionIso q ι hq 1 (by
    rw [Units.val_one, ← map_one (Ideal.Quotient.mk (Ideal.span {(q : R) - 1})),
      Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _)

end TauCeti.QTorus

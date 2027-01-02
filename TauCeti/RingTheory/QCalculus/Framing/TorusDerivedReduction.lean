/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusReduction
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.ReductionTriangle

/-!
# Derived specialization of the algebraic logarithmic torus

The terms of the logarithmic Koszul model are regular for every regular
scalar on the base. Thus the ordinary reduction comparison computes the
derived tensor product with a principal quotient. At `q = 1` the resulting
operators are the ordinary Euler derivatives on signed Laurent powers.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory AddMonoidAlgebra TauCeti.DerivedDeRham

universe w w' u

namespace TauCeti.QTorus

variable {R : Type u} [CommRing R] (q : Rˣ) (ι : Type) [LinearOrder ι]

omit [LinearOrder ι] in
lemma logDerivative_one_single (s : ι) (m : ι →₀ ℤ) (r : R) :
    logDerivative 1 s (single m r) = single m (r * (m s : R)) := by
  simp

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Derived base change of the toric logarithmic model to a regular principal quotient. -/
def derivedReductionIso {f : R} (hf : IsRegular f)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ Ideal.span {f}))]
    (t : (R ⧸ Ideal.span {f})ˣ) (h : Ideal.Quotient.mk (Ideal.span {f}) q = t) :
    (derivedReduction (Ideal.span {f})).obj (Q.obj (logComplex q ι)) ≅ Q.obj (logComplex t ι) := by
  have hk : ∀ n, IsSMulRegular ((logComplex q ι).X n) f :=
    isSMulRegular_koszulCochainComplex_X _ _ (isSMulRegular_torus hf.left.isSMulRegular)
  have := isIso_derivedExtendScalarsCounit_app (isRegular_iff_mem_nonZeroDivisors.mp hf) hk
  exact asIso ((derivedExtendScalarsCounit (Ideal.Quotient.mk (Ideal.span {f}))).app
    (logComplex q ι)) ≪≫ Q.mapIso (reductionIso q f ι t h)

/-- Specialization modulo `q - 1` gives the ordinary logarithmic differential. -/
def derivedSpecializationOneIso (hq : IsRegular ((q : R) - 1))
    [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ Ideal.span {(q : R) - 1}))] :
    (derivedReduction (Ideal.span {(q : R) - 1})).obj (Q.obj (logComplex q ι)) ≅
      Q.obj (logComplex (1 : (R ⧸ Ideal.span {(q : R) - 1})ˣ) ι) :=
  derivedReductionIso q ι hq 1 (by
    rw [Units.val_one, ← map_one (Ideal.Quotient.mk (Ideal.span {(q : R) - 1})),
      Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton_self _)

end TauCeti.QTorus

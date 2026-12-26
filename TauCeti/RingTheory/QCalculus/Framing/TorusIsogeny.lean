/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusFrobenius
public import TauCeti.RingTheory.KoszulComplex.DecalageLocalization

/-!
# Inverting the toric Frobenius parameter

The divided map followed by the comparison from décalage gives the integral
Frobenius map on the logarithmic complex. Its component on a set of coordinates
`J` carries an extra factor `[p]_q ^ J.card`. After inverting `[p]_q` this
map is a quasi-isomorphism.
-/

public section

noncomputable section

open CategoryTheory ModuleCat TauCeti.QCrys IsLocalRing

namespace TauCeti.QTorus

variable {R : Type*} [CommRing R] (q : Rˣ) (p : ℕ) (I : Ideal R) (ι : Type*)
  (φ : R ≃+* R) [LinearOrder ι]

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)
local notation "F" => Functor.mapHomologicalComplex
  (ModuleCat.restrictScalars (RingEquiv.toRingHom (RingEquiv.symm φ)))
  (ComplexShape.up ℤ)

variable
  (hφ : φ q = (↑(q ^ p) : R)) (hI : I.map φ.toRingHom = I)

/-- Frobenius on the completed logarithmic model, with undivided target. -/
def integralFrobenius (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p))
    (hφ : φ q = (↑(q ^ p) : R)) (hI : I.map φ.toRingHom = I) :
    (F).obj (adicLogComplex q I ι) ⟶ adicLogComplex q I ι :=
  adicFrobenius q p I ι φ hf hφ hI ≫ fromKoszulDecalage _ _ hf

lemma integralFrobenius_f_apply (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p))
    (n : ℤ) (x : ((F).obj (adicLogComplex q I ι)).X n)
    (J : Finset ι) :
    ((integralFrobenius q p I ι φ hf hφ hI).f n x).val J =
      qInteger (q : R) p ^ J.card • ((adicFrobenius q p I ι φ hf hφ hI).f n x).val.val J := by
  rw [integralFrobenius, HomologicalComplex.comp_f, ModuleCat.comp_apply]
  exact fromKoszulDecalage_f_apply _ _ hf _ _ _

variable [Finite ι] [IsLocalRing R] [CharP (ResidueField R) p]

/-- Inverting the toric Frobenius parameter makes the comparison a quasi-isomorphism. -/
theorem quasiIso_localized_integralFrobenius
    (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p))
    (hp : p ≠ 0) (hq : residue R (q : R) = 1)
    (T : Submonoid R) (ht : qInteger (q : R) p ∈ T) :
    QuasiIso (((localizedModuleFunctor T).mapHomologicalComplex _).map
      (integralFrobenius q p I ι φ hf hφ hI)) := by
  have := quasiIso_adicFrobenius q p I ι φ hφ hI hf hp hq
  rw [integralFrobenius, Functor.map_comp]
  have h := isIso_localized_fromKoszulDecalage
    (fun i : ι ↦ AdicCompletion.mapEndAlg I A (logDerivative q i))
    (fun _ _ h ↦ (pairwise_commute_logDerivative q h).map _) hf T ht
  infer_instance

end TauCeti.QTorus

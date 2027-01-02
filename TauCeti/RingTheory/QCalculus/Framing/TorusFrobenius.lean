/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusAdic
public import TauCeti.RingTheory.QCalculus.Framing.TorusCoefficients
public import TauCeti.RingTheory.AdicCompletion.Semilinear

/-!
# Frobenius pullback of the logarithmic torus model

For an automorphism `φ` sending `q` to `q^p`, scalar extension along `φ` is
restriction along its inverse. If `φ` preserves the ideal of definition,
this pullback identifies the completed logarithmic complex at `q` with the
one at `q^p`. Composing with divided power substitution gives the principal
décalage comparison at `[p]_q`.
-/

public section

noncomputable section

open CategoryTheory TauCeti.QCrys IsLocalRing AdicCompletion

namespace TauCeti.QTorus

variable {R : Type*} [CommRing R] (q : Rˣ) (p : ℕ) (I : Ideal R) (ι : Type*)
  (φ : R ≃+* R)

local notation "A" => AddMonoidAlgebra R (ι →₀ ℤ)

lemma changeCoefficients_leftInverse :
    Function.LeftInverse (changeCoefficients (ι := ι) φ.symm.toRingHom)
      (changeCoefficients φ.toRingHom) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [_root_.map_zero, _root_.map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r =>
    rw [changeCoefficients_single, changeCoefficients_single]
    exact congrArg (AddMonoidAlgebra.single m) (φ.symm_apply_apply r)

private lemma map_symm_le (hI : I.map φ.toRingHom = I) : I.map φ.symm.toRingHom ≤ I := by
  calc
    _ = (I.map φ.toRingHom).map φ.symm.toRingHom := by rw [hI]
    _ ≤ I := by rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id]

variable [LinearOrder ι]

/-- The coefficient twist on the completed torus. -/
def adicTwistIso (t : Rˣ) (h : φ q = t) (hI : I.map φ.toRingHom = I) :
    ((ModuleCat.restrictScalars φ.symm.toRingHom).mapHomologicalComplex _).obj
        (adicLogComplex q I ι) ≅ adicLogComplex t I ι := by
  have h' := map_symm_le I φ hI
  have he : φ.symm.toRingHom t = q := φ.symm_apply_eq.mpr h.symm
  let u := mapSemilinear h' (changeCoefficients (ι := ι) φ.symm.toRingHom)
  have hb : Function.Bijective u :=
    ⟨(mapSemilinear_mapSemilinear h' _ hI.le _ (changeCoefficients_leftInverse ι φ.symm)).injective,
      (mapSemilinear_mapSemilinear hI.le _ h' _ (changeCoefficients_leftInverse ι φ)).surjective⟩
  let Φ := mapEndAlg I A
  have hu (i : ι) (x : AdicCompletion I A) :
      Φ (logDerivative q i) (u x) = u (Φ (logDerivative t i) x) := by
    rw [show Φ = mapEndAlg I A from rfl, mapEndAlg_apply, mapEndAlg_apply]
    exact mapSemilinear_intertwine h' _ _ _ (logDerivative_changeCoefficients _ t q he i) x
  have hq := fun i j (h : i ≠ j) ↦ (pairwise_commute_logDerivative q h).map Φ
  have ht := fun i j (h : i ≠ j) ↦ (pairwise_commute_logDerivative t h).map Φ
  have := isIso_koszulSemilinearMap ht hq u hu hb
  exact (asIso (koszulSemilinearMap ht hq u hu)).symm

/-- The divided Frobenius map out of the scalar pullback. -/
def adicFrobenius (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p))
    (hφ : φ q = (↑(q ^ p) : R)) (hI : I.map φ.toRingHom = I) :
    ((ModuleCat.restrictScalars φ.symm.toRingHom).mapHomologicalComplex _).obj
        (adicLogComplex q I ι) ⟶
      (adicLogComplex q I ι).principalDecalage (qInteger (q : R) p)
        (isSMulRegular_koszulCochainComplex_X _ _ hf) :=
  (adicTwistIso q I ι φ (q ^ p) hφ hI).hom ≫ adicDividedPowerMap q p I ι hf

variable [Finite ι] [IsLocalRing R] [CharP (ResidueField R) p]

/-- Frobenius pullback computes the principal décalage on the completed split torus. -/
theorem quasiIso_adicFrobenius (hφ : φ q = (↑(q ^ p) : R)) (hI : I.map φ.toRingHom = I)
    (hf : IsSMulRegular (AdicCompletion I A) (qInteger (q : R) p))
    (hp : p ≠ 0) (hq : residue R (q : R) = 1) :
    QuasiIso (adicFrobenius q p I ι φ hf hφ hI) := by
  have := quasiIso_adicDividedPowerMap q p I ι hp hq hf
  unfold adicFrobenius
  infer_instance

end TauCeti.QTorus

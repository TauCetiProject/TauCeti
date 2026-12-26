/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QCalculus.Framing.TorusPower
public import TauCeti.RingTheory.KoszulComplex.Semilinear

/-!
# Changing the base ring in the toric logarithmic complex

A ring map carrying the parameter to the new parameter induces a semilinear
chain map. For an automorphism of the base this identifies the coefficient
twist of the source complex with the complex at the transformed parameter.
-/

public section

noncomputable section

open CategoryTheory AddMonoidAlgebra

universe u

namespace TauCeti

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) (q : Rˣ) (t : Sˣ)

lemma QCrys.map_laurentQInteger (h : σ q = t) (n : ℤ) :
    σ (laurentQInteger q n) = laurentQInteger t n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [laurentQInteger_natCast, map_qInteger, h, laurentQInteger_natCast]
  · have ht : Units.map σ.toMonoidHom q = t := Units.ext h
    have he : σ (↑(q ^ (-(m : ℤ))) : R) = (↑(t ^ (-(m : ℤ))) : S) := by
      exact congrArg Units.val ((map_zpow (Units.map σ.toMonoidHom) q (-(m : ℤ))).trans
        (congrArg (· ^ (-(m : ℤ))) ht))
    rw [laurentQInteger_neg_natCast, laurentQInteger_neg_natCast, map_mul, map_neg, he,
      map_qInteger, h]

namespace QTorus

variable {ι : Type*}

/-- Apply the base ring map to coefficients while keeping all exponents. -/
def changeCoefficients :
    AddMonoidAlgebra R (ι →₀ ℤ) →ₛₗ[σ] AddMonoidAlgebra S (ι →₀ ℤ) where
  toFun := mapRingHom _ σ
  map_add' := map_add _
  map_smul' r x := by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | single m c => simp [smul_single]

lemma changeCoefficients_apply (x : AddMonoidAlgebra R (ι →₀ ℤ)) :
    changeCoefficients σ x = mapRingHom _ σ x := (rfl)

@[simp]
lemma changeCoefficients_single (m : ι →₀ ℤ) (r : R) :
    changeCoefficients σ (single m r) = single m (σ r) :=
  mapRingHom_single _ _ _

lemma logDerivative_changeCoefficients (h : σ q = t) (s : ι)
    (x : AddMonoidAlgebra R (ι →₀ ℤ)) :
    logDerivative t s (changeCoefficients σ x) = changeCoefficients σ (logDerivative q s x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single m c => simp [QCrys.map_laurentQInteger σ q t h]

variable (ι : Type*) [LinearOrder ι] (e : R ≃+* R)

/-- The coefficient comparison on signed Koszul complexes. -/
def changeCoefficientsMap (h : σ q = t) :
    logComplex q ι ⟶ ((ModuleCat.restrictScalars σ).mapHomologicalComplex _).obj (logComplex t ι) :=
  koszulSemilinearMap _ _ (changeCoefficients σ) (logDerivative_changeCoefficients σ q t h)

/-- Scalar extension along an automorphism, written as restriction along its inverse. -/
def twistIso (t : Rˣ) (h : e q = t) :
    ((ModuleCat.restrictScalars e.symm.toRingHom).mapHomologicalComplex _).obj (logComplex q ι) ≅
      logComplex t ι := by
  have he : e.symm.toRingHom t = q := e.symm_apply_eq.mpr h.symm
  have hb : Function.Bijective (changeCoefficients (ι := ι) e.symm.toRingHom) := by
    have eq : ⇑(changeCoefficients (ι := ι) e.symm.toRingHom) =
        ⇑(mapRingEquiv (ι →₀ ℤ) e.symm) := by
      funext x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | single m c =>
        rw [changeCoefficients_single, mapRingEquiv_single]
        rfl
    rw [eq]
    exact (mapRingEquiv (ι →₀ ℤ) e.symm).bijective
  have : IsIso (changeCoefficientsMap e.symm.toRingHom t q ι he) :=
    isIso_koszulSemilinearMap _ _ _ (logDerivative_changeCoefficients _ _ _ he) hb
  exact (asIso (changeCoefficientsMap e.symm.toRingHom t q ι he)).symm

end QTorus

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Relative Frobenius of a free delta algebra

The free delta algebra over `A` is polynomial in the iterated delta variables.
It carries a delta endomorphism over `A` which acts on those variables by the
absolute Frobenius lift. This is the relative Frobenius lift under the canonical
identification of the free algebra with the free algebra after scalar twist.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.FreeDeltaAlgebra

open DeltaRing

variable (p : ℕ) (A : Type*) [CommRing A] (S : Type*)

local notation "F" => FreeDeltaAlgebra p A S

/-- The polynomial presentation by all iterates of delta. -/
def equivMvPolynomial : F ≃ₐ[A] MvPolynomial (S × ℕ) A :=
  (equivTensorProduct p A S).trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
      (FreeDeltaRing.equivMvPolynomial p S).toIntAlgEquiv).trans <|
        MvPolynomial.algebraTensorAlgEquiv ℤ A

@[simp]
theorem equivMvPolynomial_X (s : S) (n : ℕ) :
    equivMvPolynomial p A S (X s n) = MvPolynomial.X (s, n) := by
  rw [equivMvPolynomial, AlgEquiv.trans_apply, equivTensorProduct_X, AlgEquiv.trans_apply]
  change MvPolynomial.algebraTensorAlgEquiv ℤ A
    ((1 : A) ⊗ₜ[ℤ] FreeDeltaRing.equivMvPolynomial p S (FreeDeltaRing.X s n)) = _
  rw [FreeDeltaRing.equivMvPolynomial_X, MvPolynomial.algebraTensorAlgEquiv_tmul,
    MvPolynomial.map_X, one_smul]

theorem isRegular_natCast (hr : IsRegular (p : A)) : IsRegular (p : F) := by
  refine isLeftRegular_iff_isRegular.mp fun x y h ↦ (equivMvPolynomial p A S).injective ?_
  change (p : F) * x = (p : F) * y at h
  have he := congrArg (equivMvPolynomial p A S) h
  rw [map_mul, map_mul, map_natCast, ← map_natCast (MvPolynomial.C (σ := S × ℕ) (R := A))] at he
  ext m
  apply hr.left
  simpa only [MvPolynomial.coeff_C_mul] using congrArg
    (fun f : MvPolynomial (S × ℕ) A ↦ f.coeff m) he

variable [Fact p.Prime] [DeltaRing p A]

/-- The endomorphism fixes `A` and sends each free generator to its Frobenius lift. -/
def relativeFrobenius : F →ₐ[A] F :=
  (lift p A S isDeltaMap_algebraMap fun s ↦ DeltaRing.frobenius p F (X s 0)).val

theorem isDeltaMap_relativeFrobenius :
    IsDeltaMap p (relativeFrobenius p A S : F →+* F) := by
  rw [relativeFrobenius]
  exact (lift p A S isDeltaMap_algebraMap fun s ↦ DeltaRing.frobenius p F (X s 0)).property

@[simp]
theorem relativeFrobenius_X_zero (s : S) :
    relativeFrobenius p A S (X s 0) = DeltaRing.frobenius p F (X s 0) := by
  rw [relativeFrobenius, lift_apply_X, Function.iterate_zero_apply]

/-- In every delta variable the relative Frobenius is the absolute Frobenius
on that variable. The identity is checked first in the torsion-free free delta ring. -/
theorem relativeFrobenius_X (s : S) (n : ℕ) :
    relativeFrobenius p A S (X s n) = DeltaRing.frobenius p F (X s n) := by
  have hr : IsRegular (p : FreeDeltaRing p S) :=
    IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hφ := (isDeltaMap_iff_comp_frobenius hr (DeltaRing.frobenius p _)).mpr rfl
  have hg := isDeltaMap_ofFreeDeltaRing (p := p) (B := A) (S := S)
  let f := ofFreeDeltaRing (p := p) A (S := S)
  have he : (relativeFrobenius p A S : F →+* F).comp f =
      f.comp (DeltaRing.frobenius p _) := by
    apply FreeDeltaRing.isDeltaMap_ext ((isDeltaMap_relativeFrobenius p A S).comp hg)
      (hg.comp hφ)
    intro t
    rw [RingHom.comp_apply, RingHom.comp_apply, hg.map_frobenius, ofFreeDeltaRing_X,
      AlgHom.coe_toRingHom, relativeFrobenius_X_zero]
  have hx := DFunLike.congr_fun he (FreeDeltaRing.X s n)
  unfold f at hx
  rwa [RingHom.comp_apply, RingHom.comp_apply, hg.map_frobenius, ofFreeDeltaRing_X] at hx

end TauCeti.FreeDeltaAlgebra

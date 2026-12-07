/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic

import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Derivations of multivariate formal power series

In finitely many variables a derivation into a variable-adically separated module is determined by
its values on the coefficients and variables. Truncating a series and using the Leibniz rule gives
agreement at each adic level. For formally unramified coefficients, evaluation on the variables is
a linear equivalence, whose inverse is the linear combination of the formal partial derivatives.

## Main declarations

* `MvPowerSeries.derivation_ext_of_C_X`: uniqueness from the coefficients and variables.
* `MvPowerSeries.derivationEquivPi`: the linear equivalence given by evaluation on variables.
* `MvPowerSeries.derivationBasis`: the basis of partial derivatives.

## References

* J. Kollár, *Lectures on Resolution of Singularities*, 3.74(5) and 3.94.
* [Axiom Math, MMP](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/PowerSeries/Derivations.lean#L210-L252)
  gives the separable-field basis proof. The extensionality argument here uses the native
  variable-ideal powers and truncation.
-/

public section

open scoped BigOperators

namespace MvPowerSeries

variable {σ k K : Type*}

section Ext

variable [CommSemiring k] [CommRing K] [Algebra k K] [Finite σ]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (MvPowerSeries σ K) M]
  [IsHausdorff (Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) M]

/-- A derivation into a variable-adically separated module is determined by its values on
constant series and the variables. -/
theorem derivation_ext_of_C_X {D E : Derivation k (MvPowerSeries σ K) M}
    (hC : ∀ a : K, D (C a) = E (C a)) (hX : ∀ i, D (X i) = E (X i)) : D = E := by
  set I : Ideal (MvPowerSeries σ K) := Ideal.span (Set.range X) with hI
  have hp (p : MvPolynomial σ K) :
      D (p : MvPowerSeries σ K) = E (p : MvPowerSeries σ K) := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.coe_C] using hC a
    | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
    | mul_X p i hp =>
      simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, hp, hX]
  ext f
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro n
  let p := f.truncTotal (n + 1)
  have hmem : f - (p : MvPowerSeries σ K) ∈ I ^ (n + 1) := by
    rw [hI, mem_pow_span_range_X_iff_le_order]
    refine nat_le_order fun d hd ↦ ?_
    simp only [map_sub, MvPolynomial.coeff_coe, p, coeff_truncTotal f hd, sub_self]
  have h := Submodule.sub_mem _ (D.apply_mem_pow_smul_top_of_mem_pow_succ hmem)
    (E.apply_mem_pow_smul_top_of_mem_pow_succ hmem)
  rw [SModEq.sub_mem]
  simpa only [map_sub, hp p, sub_sub_sub_cancel_right] using h

end Ext

section Coordinates

/-- A linear combination of base-restricted partial derivatives evaluates to the weighted sum
of their values. -/
theorem sum_smul_pderiv_restrictScalars_apply [CommSemiring k] [CommSemiring K] [Algebra k K]
    [Fintype σ] (v : σ → MvPowerSeries σ K)
    (f : MvPowerSeries σ K) :
    (∑ i, v i • (pderiv (R := K) i).restrictScalars k) f = ∑ i, v i * pderiv i f := by
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap]
  simp [LinearMap.sum_apply, smul_eq_mul]

variable [CommRing k] [CommRing K] [Algebra k K] [Algebra.FormallyUnramified k K]

/-- With formally unramified coefficients, derivations into a variable-adically separated
module are determined on the variables. -/
theorem derivation_ext [Finite σ] {M : Type*} [AddCommGroup M] [Module k M]
    [Module (MvPowerSeries σ K) M]
    [IsHausdorff (Ideal.span (Set.range (X : σ → MvPowerSeries σ K))) M]
    {D E : Derivation k (MvPowerSeries σ K) M}
    (hX : ∀ i, D (X i) = E (X i)) : D = E := by
  apply derivation_ext_of_C_X _ hX
  let : Module K M := Module.compHom M (algebraMap K (MvPowerSeries σ K))
  have : IsScalarTower K (MvPowerSeries σ K) M := IsScalarTower.of_compHom _ _ _
  have h := Derivation.eq_of_formallyUnramified (S := k)
    (δ₁ := D.compAlgebraMap K) (δ₂ := E.compAlgebraMap K) fun a ↦ by
      simp only [Derivation.map_algebraMap]
  intro a
  simpa only [Derivation.compAlgebraMap_apply, algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply] using DFunLike.congr_fun h a

variable [Fintype σ]


/-- Evaluating a derivation on the variables gives its coordinates in the partial derivative
basis. The inverse takes the corresponding linear combination of the partial derivatives. -/
noncomputable def derivationEquivPi :
    Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K) ≃ₗ[MvPowerSeries σ K]
      (σ → MvPowerSeries σ K) where
  toFun D i := D (X i)
  invFun v := ∑ i, v i • (pderiv (R := K) i).restrictScalars k
  left_inv D := by
    classical
    apply derivation_ext
    intro i
    rw [sum_smul_pderiv_restrictScalars_apply]
    simp [pderiv_X, Pi.single_apply]
  right_inv v := by
    classical
    funext i
    dsimp only
    rw [sum_smul_pderiv_restrictScalars_apply]
    simp [pderiv_X, Pi.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The forward coordinate of a derivation is its value on the corresponding variable. -/
@[simp]
theorem derivationEquivPi_apply (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (i : σ) :
    derivationEquivPi D i = D (X i) := by rfl

/-- The inverse coordinate map evaluates as a sum of scalar multiples of partial derivatives. -/
@[simp]
theorem derivationEquivPi_symm_apply (v : σ → MvPowerSeries σ K) (f : MvPowerSeries σ K) :
    (derivationEquivPi (k := k)).symm v f = ∑ i, v i * pderiv i f := by
  exact sum_smul_pderiv_restrictScalars_apply v f

/-- Every derivation is the sum of the partial derivatives weighted by its values on the
variables. -/
theorem derivation_apply_eq_sum_pderiv
    (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) (f : MvPowerSeries σ K) :
    D f = ∑ i, D (X i) * pderiv i f := by
  simpa only [LinearEquiv.symm_apply_apply, derivationEquivPi_apply] using
    (derivationEquivPi_symm_apply (k := k) (derivationEquivPi D) f)

/-- The formal partial derivatives form a basis, with the caller's variable index type. -/
noncomputable def derivationBasis :
    Module.Basis σ (MvPowerSeries σ K) (Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K)) :=
  (Pi.basisFun (MvPowerSeries σ K) σ).map (derivationEquivPi (k := k)).symm

/-- Each basis vector is the corresponding coefficient-linear partial derivative, restricted to
the base ring. -/
@[simp]
theorem derivationBasis_apply (i : σ) :
    derivationBasis (k := k) (K := K) i = (pderiv (R := K) i).restrictScalars k := by
  classical
  ext f
  simp [derivationBasis, Pi.basisFun_apply, Pi.single_apply]

/-- The coordinate of a derivation in the partial derivative basis is its value on the
corresponding variable. -/
@[simp]
theorem derivationBasis_repr_apply (D : Derivation k (MvPowerSeries σ K) (MvPowerSeries σ K))
    (i : σ) : derivationBasis.repr D i = D (X i) := by
  simp [derivationBasis]

end Coordinates

end MvPowerSeries

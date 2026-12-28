/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.LinearMap

import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv

/-!
# The adic completion of a finite free polynomial module

Let `R` be a commutative ring, `σ` a finite set of variables and `I = (X_i | i ∈ σ)` the ideal of
the variables of `R[X_i]`, whose adic completion is the power series ring `R⟦X_i⟧`
(Mathlib's `MvPowerSeries.toAdicCompletionAlgEquiv`). For a finite type `ι`, this file identifies
the `I`-adic completion of the free module `ι →₀ R[X_i]` with the module of functions
`ι → R⟦X_i⟧` (`MvPolynomial.adicCompletionFinsuppEquiv`), and shows that the completion
`AdicCompletion.map I f` of a polynomial linear map `f` becomes the map `f.toMvPowerSeries` with
the same matrix, read over power series (`MvPolynomial.adicCompletionFinsuppEquiv_map`).

So the concrete completed chains of Heegaard Floer theory, arbitrary functions from the generators
to the power series ring, are the adic completions of the polynomial chains, and the completed
differentials and chain maps are the adic completions of the polynomial ones. In particular the
results on adic completions of complexes (`TauCeti.Algebra.Homology.SquareZero.AdicCompletion`,
`TauCeti.Algebra.Homology.Hypercube.AdicCompletion`) apply to them.

The identification is the composite of the completion of `ι →₀ R[X_i] ≃ ι → R[X_i]`,
Mathlib's `AdicCompletion.piEquivOfFintype` and the inverse of
`MvPowerSeries.toAdicCompletionAlgEquiv` in each coordinate. It is semilinear over that ring
isomorphism between the completion of `R[X_i]` and `R⟦X_i⟧`. On the image of a polynomial chain it
reads the chain as a function to power series (`MvPolynomial.adicCompletionFinsuppEquiv_of`),
because the inverse of `MvPowerSeries.toAdicCompletionAlgEquiv` sends the image of a polynomial to
the polynomial read as a power series (`MvPowerSeries.toAdicCompletionAlgEquiv_symm_of`).

## Main definitions

* `MvPolynomial.adicCompletionFinsuppEquiv`: the `I`-adic completion of `ι →₀ R[X_i]` is
  `ι → R⟦X_i⟧`.

## Main results

* `MvPolynomial.adicCompletionFinsuppEquiv_of`: it extends reading polynomial chains as functions
  to power series.
* `MvPolynomial.adicCompletionFinsuppEquiv_symm_coe`: its inverse reads functions to power series
  with polynomial values as polynomial chains in the completion.
* `MvPolynomial.adicCompletionFinsuppEquiv_apply`: its coordinates, as completions of the
  coordinate projections.
* `MvPolynomial.adicCompletionFinsuppEquiv_map`,
  `MvPolynomial.adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries`: it carries the completion of
  a polynomial linear map to the map with the same matrix over power series.
-/

public section

open MvPolynomial MvPowerSeries

namespace MvPolynomial

variable (σ R : Type*) [Finite σ] [CommRing R] (ι : Type*) [Finite ι]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **The adic completion of a finite free polynomial module.** The adic completion of
`ι →₀ R[X_i]` along the ideal of the variables is the module of functions `ι → R⟦X_i⟧`, semilinearly
over the isomorphism between the completion of `R[X_i]` and `R⟦X_i⟧`. It reads polynomial chains
as functions to power series (`MvPolynomial.adicCompletionFinsuppEquiv_of`) and carries completed
polynomial maps to the maps with the same matrices over power series
(`MvPolynomial.adicCompletionFinsuppEquiv_map`). -/
noncomputable def adicCompletionFinsuppEquiv :
    AdicCompletion (idealOfVars σ R) (ι →₀ MvPolynomial σ R) ≃ₛₗ[
      ((toAdicCompletionAlgEquiv σ R).symm.toRingEquiv :
        AdicCompletion (idealOfVars σ R) (MvPolynomial σ R) →+* MvPowerSeries σ R)]
      (ι → MvPowerSeries σ R) :=
  ((AdicCompletion.congr (idealOfVars σ R)
      (Finsupp.linearEquivFunOnFinite (MvPolynomial σ R) (MvPolynomial σ R) ι)).trans
    (letI := Classical.decEq ι; letI := Fintype.ofFinite ι;
      AdicCompletion.piEquivOfFintype (idealOfVars σ R) fun _ : ι => MvPolynomial σ R)).trans
    { toFun := fun y x => (toAdicCompletionAlgEquiv σ R).symm (y x)
      invFun := fun z x => toAdicCompletionAlgEquiv σ R (z x)
      map_add' := fun y y' => funext fun x => map_add _ (y x) (y' x)
      map_smul' := fun a y => funext fun x => map_mul _ a (y x)
      left_inv := fun y => funext fun x => AlgEquiv.apply_symm_apply _ (y x)
      right_inv := fun z => funext fun x => AlgEquiv.symm_apply_apply _ (z x) }

variable {σ R ι}

/-- The coordinate at `i` of the identification is the completion of the coordinate projection,
followed by the inverse of `MvPowerSeries.toAdicCompletionAlgEquiv`. -/
theorem adicCompletionFinsuppEquiv_apply
    (x : AdicCompletion (idealOfVars σ R) (ι →₀ MvPolynomial σ R)) (i : ι) :
    adicCompletionFinsuppEquiv σ R ι x i = (toAdicCompletionAlgEquiv σ R).symm
      (AdicCompletion.map (idealOfVars σ R) (LinearMap.proj i ∘ₗ
        (Finsupp.linearEquivFunOnFinite (MvPolynomial σ R) (MvPolynomial σ R) ι).toLinearMap)
        x) := by
  simp only [adicCompletionFinsuppEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, AdicCompletion.piEquivOfFintype_apply, AdicCompletion.pi,
    LinearMap.pi_apply, AdicCompletion.congr_apply, ← AdicCompletion.map_comp_apply]

/-- **The identification reads polynomial chains as functions to power series.** -/
@[simp]
theorem adicCompletionFinsuppEquiv_of (p : ι →₀ MvPolynomial σ R) :
    adicCompletionFinsuppEquiv σ R ι (AdicCompletion.of (idealOfVars σ R) _ p) =
      fun i => (p i : MvPowerSeries σ R) := by
  funext i
  rw [adicCompletionFinsuppEquiv_apply, AdicCompletion.map_of]
  exact toAdicCompletionAlgEquiv_symm_of (p i)

/-- The inverse of the identification sends a polynomial chain, read as a function to power
series, to its image in the completion. -/
@[simp]
theorem adicCompletionFinsuppEquiv_symm_coe (p : ι →₀ MvPolynomial σ R) :
    (adicCompletionFinsuppEquiv σ R ι).symm (fun i => (p i : MvPowerSeries σ R)) =
      AdicCompletion.of (idealOfVars σ R) _ p := by
  rw [LinearEquiv.symm_apply_eq, adicCompletionFinsuppEquiv_of]

/-- The image of the basis vector `single i 1` is the basis vector `Pi.single i 1`. -/
@[simp]
theorem adicCompletionFinsuppEquiv_of_single [DecidableEq ι] (i : ι) :
    adicCompletionFinsuppEquiv σ R ι (AdicCompletion.of _ _ (Finsupp.single i 1)) =
      Pi.single i 1 := by
  rw [adicCompletionFinsuppEquiv_of, coe_finsupp_single, MvPolynomial.coe_one]

/-- Every element of the completion is the combination, with completed coefficients, of the images
of the basis vectors `single i 1`. -/
private theorem eq_sum_smul_of_single [Fintype ι]
    (x : AdicCompletion (idealOfVars σ R) (ι →₀ MvPolynomial σ R)) :
    x = ∑ i, toAdicCompletionAlgEquiv σ R (adicCompletionFinsuppEquiv σ R ι x i) •
      AdicCompletion.of _ _ (Finsupp.single i 1) := by
  classical
  apply (adicCompletionFinsuppEquiv σ R ι).injective
  rw [map_sum]
  simp only [LinearEquiv.map_smulₛₗ, adicCompletionFinsuppEquiv_of_single, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Completed maps are the maps over power series.** The identification carries the completion
of a polynomial linear map `f` between finite free modules to `f.toMvPowerSeries`, the map with
the same matrix read over power series. -/
theorem adicCompletionFinsuppEquiv_map [Fintype ι] {κ : Type*} [Finite κ]
    (f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R)
    (x : AdicCompletion (idealOfVars σ R) (ι →₀ MvPolynomial σ R)) :
    adicCompletionFinsuppEquiv σ R κ (AdicCompletion.map _ f x) =
      f.toMvPowerSeries (adicCompletionFinsuppEquiv σ R ι x) := by
  conv_lhs => rw [eq_sum_smul_of_single x]
  simp only [map_sum, map_smul, AdicCompletion.map_of, LinearEquiv.map_smulₛₗ,
    adicCompletionFinsuppEquiv_of, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.symm_apply_apply]
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.toMvPowerSeries_apply,
    mul_comm]

/-- The inverse of the identification intertwines `f.toMvPowerSeries` with the completion of `f`:
the completed maps between the completions of finite free polynomial modules are the maps with the
same matrices over power series. -/
theorem adicCompletionFinsuppEquiv_symm_comp_toMvPowerSeries [Fintype ι] {κ : Type*} [Finite κ]
    (f : (ι →₀ MvPolynomial σ R) →ₗ[MvPolynomial σ R] κ →₀ MvPolynomial σ R) :
    (adicCompletionFinsuppEquiv σ R κ).symm.toLinearMap ∘ₛₗ f.toMvPowerSeries =
      AdicCompletion.map (idealOfVars σ R) f ∘ₛₗ
        (adicCompletionFinsuppEquiv σ R ι).symm.toLinearMap := by
  ext c : 1
  apply (adicCompletionFinsuppEquiv σ R κ).injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, adicCompletionFinsuppEquiv_map, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

end MvPolynomial

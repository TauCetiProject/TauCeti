/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# The cotangent module at the origin of a formal power series ring

The degree-one coefficient map `TauCeti.cotangentCoeff` from the cotangent module at the
origin is surjective for any variable set. In finitely many variables
`TauCeti.cotangentCoeffEquiv` gives coordinates on the cotangent module, and
`TauCeti.finrank_cotangent_ker_constantCoeff` recovers the number of variables
over any nontrivial commutative ring. For infinitely many variables, both natural-valued
sides of the latter equality are zero.

This is the cotangent dimension calculation for a formal Lie group in coordinates
(Stix, *A course on finite flat group schemes and p-divisible groups*, §10.2.2).
The construction uses `Ideal.Cotangent.lift` and
`MvPowerSeries.coeff_mul_eq_coeff_mul_constantCoeff_of_le_order`. The injectivity calculation uses
`MvPowerSeries.mem_pow_span_range_X_iff_le_order`.
-/

public section

namespace TauCeti

open Finsupp MvPowerSeries

variable {σ R : Type*} [CommRing R]

local notation "I" => RingHom.ker (constantCoeff (σ := σ) (R := R))

/-- The map from the cotangent module at the origin to the tuple of linear coefficients. -/
noncomputable def cotangentCoeff : (I).Cotangent →ₗ[R] (σ → R) :=
  Ideal.Cotangent.lift
    (LinearMap.pi fun i ↦ (coeff (single i 1)).comp
      ((I).subtype.restrictScalars R))
    (by
      intro f g
      have hf : ((1 : ℕ) : ℕ∞) ≤ (f : MvPowerSeries σ R).order :=
        one_le_order_iff_constCoeff_eq_zero.mpr (RingHom.mem_ker.mp f.prop)
      funext i
      simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.subtype_apply, Pi.zero_apply, MulMemClass.coe_mul]
      rw [coeff_mul_eq_coeff_mul_constantCoeff_of_le_order hf _
        (by simp only [degree_single, le_refl]), RingHom.mem_ker.mp g.prop, mul_zero])

/-- On a representative of a cotangent class, the coordinates are the degree-one coefficients. -/
@[simp]
theorem cotangentCoeff_toCotangent (f : I) (i : σ) :
    cotangentCoeff ((I).toCotangent f) i =
      coeff (single i 1) (f : MvPowerSeries σ R) := by
  rw [cotangentCoeff, Ideal.Cotangent.lift_toCotangent]
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.subtype_apply]

/-- The linear coefficients of the cotangent class of `X i` form the coordinate vector at `i`. -/
@[simp]
theorem cotangentCoeff_toCotangent_X [DecidableEq σ] (i : σ) :
    cotangentCoeff ((I).toCotangent ⟨X i, RingHom.mem_ker.mpr (constantCoeff_X i)⟩) =
      Pi.single i (1 : R) := by
  funext j
  simp only [cotangentCoeff_toCotangent, coeff_index_single_X, Pi.single_apply, eq_comm]

/-- Every tuple occurs as the linear coefficients of a series vanishing at the origin. -/
theorem cotangentCoeff_surjective : Function.Surjective (cotangentCoeff (σ := σ) (R := R)) := by
  classical
  intro a
  let f : MvPowerSeries σ R := Function.extend (fun i ↦ single i 1) a 0
  have hf : f ∈ I := by
    rw [RingHom.mem_ker, ← coeff_zero_eq_constantCoeff_apply, coeff_apply]
    exact Function.extend_apply' _ _ _ (by simp)
  refine ⟨(I).toCotangent ⟨f, hf⟩, ?_⟩
  funext i
  rw [cotangentCoeff_toCotangent, coeff_apply]
  exact (single_left_injective one_ne_zero).extend_apply a 0 i

/-- In finitely many variables a cotangent class is determined by its linear coefficients. -/
theorem cotangentCoeff_injective [Finite σ] :
    Function.Injective (cotangentCoeff (σ := σ) (R := R)) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f, rfl⟩ := (I).toCotangent_surjective z
  have hI : I = Ideal.span (Set.range X) :=
    Ideal.ext fun _ ↦ RingHom.mem_ker.trans mem_span_range_X_iff.symm
  rw [Ideal.toCotangent_eq_zero, congrArg (· ^ 2) hI, mem_pow_span_range_X_iff_le_order]
  apply nat_le_order
  intro d hd
  rcases (by lia : d.degree = 0 ∨ d.degree = 1) with h₀ | h₁
  · rw [(degree_eq_zero_iff _).mp h₀, coeff_zero_eq_constantCoeff_apply]
    exact RingHom.mem_ker.mp f.prop
  · have hmem : d ∈ Set.range (fun i : σ ↦ single i 1) :=
      range_single_one.symm ▸ h₁
    obtain ⟨i, rfl⟩ := hmem
    simpa only [cotangentCoeff_toCotangent, Pi.zero_apply] using congrFun hz i

/-- The cotangent module of a formal power series ring in finitely many variables is freely
coordinatized by the degree-one coefficients. -/
noncomputable def cotangentCoeffEquiv [Finite σ] : (I).Cotangent ≃ₗ[R] (σ → R) :=
  LinearEquiv.ofBijective cotangentCoeff ⟨cotangentCoeff_injective, cotangentCoeff_surjective⟩

/-- The forward linear map of the coordinate equivalence is the linear coefficient map. -/
@[simp]
theorem cotangentCoeffEquiv_toLinearMap [Finite σ] :
    (cotangentCoeffEquiv (σ := σ) (R := R)).toLinearMap = cotangentCoeff := by
  apply LinearMap.ext
  intro z
  rw [cotangentCoeffEquiv, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.ofBijective_apply _ _

/-- The equivalence sends a cotangent class to the degree-one coefficients of any representative. -/
@[simp]
theorem cotangentCoeffEquiv_toCotangent [Finite σ] (f : I) (i : σ) :
    cotangentCoeffEquiv ((I).toCotangent f) i =
      coeff (single i 1) (f : MvPowerSeries σ R) := by
  rw [← LinearEquiv.coe_toLinearMap, cotangentCoeffEquiv_toLinearMap, cotangentCoeff_toCotangent]

/-- In finitely many variables, the coordinate equivalence sends the class of `X i` to the
coordinate vector at `i`. -/
@[simp]
theorem cotangentCoeffEquiv_toCotangent_X [Finite σ] [DecidableEq σ] (i : σ) :
    cotangentCoeffEquiv ((I).toCotangent ⟨X i, RingHom.mem_ker.mpr (constantCoeff_X i)⟩) =
      Pi.single i (1 : R) := by
  rw [← LinearEquiv.coe_toLinearMap, cotangentCoeffEquiv_toLinearMap, cotangentCoeff_toCotangent_X]

/-- The coordinate unit vector at `i` corresponds to the class of `X i`. -/
@[simp]
theorem cotangentCoeffEquiv_symm_single [Finite σ] [DecidableEq σ] (i : σ) :
    (cotangentCoeffEquiv (R := R)).symm (Pi.single i 1) =
      (I).toCotangent ⟨X i, RingHom.mem_ker.mpr (constantCoeff_X i)⟩ := by
  apply (cotangentCoeffEquiv (σ := σ) (R := R)).injective
  rw [LinearEquiv.apply_symm_apply, cotangentCoeffEquiv_toCotangent_X]

/-- In finitely many variables over a nontrivial commutative ring, the cotangent module
at the origin has rank equal to the number of variables. In infinitely many variables,
`Module.finrank` and `Nat.card` both return zero. -/
theorem finrank_cotangent_ker_constantCoeff [Nontrivial R] :
    Module.finrank R (I).Cotangent = Nat.card σ := by
  cases finite_or_infinite σ with
  | inl h =>
    let := Fintype.ofFinite σ
    rw [(cotangentCoeffEquiv (σ := σ) (R := R)).finrank_eq, Module.finrank_pi,
      Nat.card_eq_fintype_card]
  | inr h =>
    classical
    have hX : LinearIndependent R fun i : σ ↦
        (I).toCotangent ⟨X i, RingHom.mem_ker.mpr (constantCoeff_X i)⟩ := by
      apply LinearIndependent.of_comp (cotangentCoeff (σ := σ) (R := R))
      simpa only [Function.comp_def, cotangentCoeff_toCotangent_X] using
        Pi.linearIndependent_single_one σ R
    rw [Nat.card_eq_zero_of_infinite, Module.finrank]
    exact Cardinal.toNat_eq_zero.mpr (Or.inr hX.aleph0_le_rank)

end TauCeti

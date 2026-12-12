/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.KHighest
public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Calculus.FDeriv.Rays
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
import TauCeti.Topology.Instances.Matrix

/-!
# Holomorphic extension of coefficients of `K`-highest vectors

Let `n` and `Φ` be finite index types, `ε, ε' : n → ℤˣ` sign vectors, and `o : n → ℤ` an
injective ordering of `n`. For each place `τ : Φ`, let `ρ τ` be a `𝔤𝔩_n`-module on `M τ`, let
`x τ ∈ M τ` be a `K`-highest vector (`TauCeti.IsKHighest`) of weight `u τ` for the sign blocks of
`ε'` and the reversed order `-o`, let `c τ` be a continuous coefficient map
(`TauCeti.DiscreteSeries.IsCoeffMap`) for `ρ τ` with values in a complex Banach space `X τ`, and
let `ℓ` be a continuous multilinear form on `Π τ, X τ`.

This file proves that `h ↦ ℓ (fun τ ↦ c τ (h τ) (x τ))` is holomorphic of weight `u` on `U(ε)^Φ`
in the variant with block-diagonal restriction `ε'`
(`TauCeti.DiscreteSeries.isHolOfWeight_coeffMap`):

* Any element of `U(ε)` that is upper triangular for `o` is diagonal with entries of modulus one,
  hence `expU Y` for a purely imaginary diagonal matrix `Y`; integrating the coefficient ODE along
  `t ↦ expU (t • Y)` shows that `c (h * t) x = Matrix.diagChar u t • c h x`
  (`TauCeti.DiscreteSeries.coeffMap_mul_blockTriangular`).
* Therefore `Matrix.diagChar u b • c h x` depends only on the product `h * b`
  (`TauCeti.DiscreteSeries.diagChar_smul_coeffMap_eq`), giving a well-defined extension `extend τ`
  on `ε'`-block-diagonal factorizations.
* In the exponential chart `Z ↦ exp (lowerLiePart ε ε' o 0 Z) * (1 + Z - lowerLiePart ε ε' o 0 Z)`
  from `TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`, the strictly upper
  triangular part of `lowerLiePart ε ε' o 0 Z` kills `x τ`, so the directional derivative along
  real rays is `ℂ`-linear; integrating along segments proves complex differentiability of
  `extend τ`, and finite-dimensional holomorphy gives `AnalyticAt ℂ` for the multilinear pairing.

## Main results

* `TauCeti.IsKHighest.map_apply_of_blockTriangular`: an `ε'`-block-diagonal `o`-upper
  triangular matrix `Y` acts on a `K`-highest vector of weight `ν` (for `-o`) by `∑ a, ν a * Y a a`.
* `TauCeti.DiscreteSeries.coeffMap_mul_blockTriangular`: right translation by an `o`-triangular
  element `t ∈ U(ε)` multiplies `c h x` by `Matrix.diagChar u t`.
* `TauCeti.DiscreteSeries.diagChar_smul_coeffMap_eq`: `Matrix.diagChar u b • c h x` depends only
  on `h * b`.
* `TauCeti.DiscreteSeries.isHolOfWeight_coeffMap`: `h ↦ ℓ (fun τ ↦ c τ (h τ) (x τ))` is
  holomorphic of weight `u` (`TauCeti.DiscreteSeries.IsHolOfWeight`).

## Provenance

Adapted from `New.HCParam.IsKHighest.apply_triangular`,
`New.HCParam.IsKHighest.coef_mul_triangular`, `New.HCParam.IsKHighest.diagChar_smul_coeffMap_eq`,
`New.HCParam.IsKHighest.apply_lowerLiePart_zero`,
`New.HCParam.IsKHighest.differentiableAt_coeffMap_expU`, and
`New.HCParam.IsKHighest.isHolOfWeight_coeffMap` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
aligned to `TauCeti.IsKHighest`, `TauCeti.DiscreteSeries.IsCoeffMap`,
`TauCeti.DiscreteSeries.IsHolOfWeight`,
`TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup`, `Matrix.compactPart`, and
`TauCeti.exists_expU_diagonal_eq_of_mem_blockTriangularGroup`, with
`TauCeti.IsKHighest.map_apply_of_blockTriangular` generalized to arbitrary `ℂ`-valued weights
`ν : n → ℂ` and `isHolOfWeight_coeffMap` generalized to place-dependent module and Banach-space
families `M X : Φ → Type*`.

## References

* Harish-Chandra, *Representations of semisimple Lie groups IV–VI*, Amer. J. Math. 77 (1955),
  78 (1956).
* A. Knapp, *Representation theory of semisimple groups*, Princeton Univ. Press (1986), Ch. VI.
-/

public section

open Complex ContinuousLinearMap Filter Finset Matrix Topology
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Action of upper-triangular matrices on `K`-highest vectors -/

/-- An `ε'`-block-diagonal, `o`-upper-triangular matrix `Y` acts on a `K`-highest vector `x` of
weight `ν` (for signs `ε'` and order `-o`) by the scalar `∑ a, ν a * Y a a`. -/
theorem _root_.TauCeti.IsKHighest.map_apply_of_blockTriangular {ε' : n → ℤˣ} {o : n → ℤ}
    {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    {ν : n → ℂ} {x : M}
    (hx : TauCeti.IsKHighest ρ (fun i ↦ decide (ε' i = 1)) (-o) ν x)
    (ho : Function.Injective o)
    {Y : Matrix n n ℂ} (hY_block : Y ∈ TauCeti.Fock.blockDiagonalSubalgebra ε')
    (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : n, ν a * Y a a) • x := by
  have hdiag_part : ρ (Matrix.diagonal fun a ↦ Y a a) x = (∑ a : n, ν a * Y a a) • x := by
    simpa only [mul_comm] using
      TauCeti.map_diagonal_apply_of_map_single_self hx.map_single_self_apply (fun a ↦ Y a a)
  have hoff_zero : ρ (Y - Matrix.diagonal fun a ↦ Y a a) x = 0 := by
    have hdecomp : Y - Matrix.diagonal (fun a ↦ Y a a) =
        ∑ a : n, ∑ b : n,
          (Y - Matrix.diagonal fun a ↦ Y a a) a b • Matrix.single a b (1 : ℂ) := by
      simpa [Matrix.smul_single] using
        Matrix.matrix_eq_sum_single (Y - Matrix.diagonal fun a ↦ Y a a)
    rw [hdecomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    rcases eq_or_ne b a with rfl | hab
    · simp
    · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hab.symm, sub_zero]
      by_cases hsign : ε' a = ε' b
      · obtain hlt | hgt := (ho.ne hab).lt_or_gt
        · rw [hY_tri hlt, zero_smul]
        · rw [hx.map_single_apply_eq_zero ((Int.units_decide_eq_one_iff _ _).2 hsign)
            (neg_lt_neg hgt), smul_zero]
      · rw [TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1 hY_block a b hsign,
          zero_smul]
  have hsplit : Y = (Y - Matrix.diagonal fun a ↦ Y a a) + Matrix.diagonal fun a ↦ Y a a :=
    (sub_add_cancel Y _).symm
  conv_lhs => rw [hsplit]
  rw [map_add, LinearMap.add_apply, hoff_zero, zero_add, hdiag_part]

/-! ### Equivariance of coefficient maps under triangular unitary elements -/

/-- **Right equivariance under triangular unitary elements.** For an injective order `o`, a weight
vector `x` of integer weight `u` (each diagonal matrix unit `E a a` acts on `x` by `u a`), and a
coefficient map `c` for `ρ`, right multiplication by `t ∈ U(ε) ∩ blockTriangularGroup ℂ o`
multiplies `c h x` by `Matrix.diagChar u t`. -/
theorem coeffMap_mul_blockTriangular {ε : n → ℤˣ} {o : n → ℤ} {u : n → ℤ}
    {M X : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {x : M}
    {c : TauCeti.Fock.unitaryGroup ε → M →ₗ[ℂ] X}
    (ho : Function.Injective o)
    (hx : ∀ a : n, ρ (Matrix.single a a 1) x = (u a : ℂ) • x)
    (hc : IsCoeffMap ρ c) (h t : TauCeti.Fock.unitaryGroup ε)
    (ht : (t : GL n ℂ) ∈ TauCeti.blockTriangularGroup ℂ o) :
    c (h * t) x = Matrix.diagChar u ((t : GL n ℂ) : Matrix n n ℂ) • c h x := by
  have hw : ∀ i : n, ((ε i : ℤ) : ℂ) ≠ 0 := fun i ↦ Int.cast_ne_zero.2 (Units.ne_zero (ε i))
  obtain ⟨θ, Y, hY, ht_diag, hexpY⟩ :=
    TauCeti.exists_expU_diagonal_eq_of_mem_blockTriangularGroup
      (TauCeti.Fock.signMatrix_eq_diagonal ε) hw ho ht
  let lam : ℂ := ∑ a : n, (u a : ℂ) * ((θ a : ℂ) * I)
  have hactY : ρ (Y : Matrix n n ℂ) x = lam • x := by
    have h := TauCeti.map_diagonal_apply_of_map_single_self hx (fun a ↦ (θ a : ℂ) * I)
    simp only [← hY] at h
    simpa only [lam, mul_comm ((θ _ : ℂ) * I)] using h
  let f (s : ℝ) : X := Complex.exp ((1 - (s : ℂ)) * lam) • c (h * TauCeti.expU (s • Y)) x
  have hderiv (s : ℝ) : HasDerivAt f 0 s := by
    have hfac : HasDerivAt (fun s : ℝ ↦ Complex.exp ((1 - (s : ℂ)) * lam))
        (Complex.exp ((1 - (s : ℂ)) * lam) * -lam) s :=
      ((hasDerivAt_mul_const lam).comp_const_sub 1 (s : ℂ)).cexp.comp_ofReal
    refine (hfac.smul (isCoeffMap_iff.1 hc h Y x s)).congr_deriv ?_
    rw [hactY, map_smul, smul_smul, ← add_smul, mul_neg, mul_comm (Complex.exp _) lam,
      add_neg_cancel, zero_smul]
  have hconst : f 1 = f 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) 1 0
  have hf1 : f 1 = c (h * t) x := by
    simp [f, hexpY]
  have hf0 : f 0 = Matrix.diagChar u ((t : GL n ℂ) : Matrix n n ℂ) • c h x := by
    simp only [f, Complex.ofReal_zero, sub_zero, one_mul, zero_smul, TauCeti.expU_zero, mul_one,
      Matrix.diagChar_def]
    congr 1
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Complex.exp_intCast_mul, ht_diag, Matrix.diagonal_apply_eq]
  rw [← hf1, ← hf0, hconst]

/-- **Well-definedness on `U(ε) · B`.** Under the hypotheses of
`coeffMap_mul_blockTriangular`, the vector `Matrix.diagChar u b • c h x` depends only on the
product `h * b`. -/
theorem diagChar_smul_coeffMap_eq {ε : n → ℤˣ} {o : n → ℤ} {u : n → ℤ}
    {M X : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {x : M}
    {c : TauCeti.Fock.unitaryGroup ε → M →ₗ[ℂ] X}
    (ho : Function.Injective o)
    (hx : ∀ a : n, ρ (Matrix.single a a 1) x = (u a : ℂ) • x)
    (hc : IsCoeffMap ρ c) {h h' : TauCeti.Fock.unitaryGroup ε}
    {b b' : TauCeti.blockTriangularGroup ℂ o}
    (heq : ((h' : GL n ℂ) : Matrix n n ℂ) * ((b' : GL n ℂ) : Matrix n n ℂ) =
      ((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ)) :
    Matrix.diagChar u ((b' : GL n ℂ) : Matrix n n ℂ) • c h' x =
      Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) • c h x := by
  obtain ⟨t, rfl⟩ : ∃ t : TauCeti.Fock.unitaryGroup ε, h * t = h' := mul_left_surjective h h'
  have htb : (t : GL n ℂ) * (b' : GL n ℂ) = (b : GL n ℂ) := by
    apply Units.ext
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] at heq
    exact (h : GL n ℂ).isUnit.mul_left_cancel heq
  have ht_tri : (t : GL n ℂ) ∈ TauCeti.blockTriangularGroup ℂ o := by
    have hmul : (b : GL n ℂ) * (b' : GL n ℂ)⁻¹ ∈ TauCeti.blockTriangularGroup ℂ o :=
      mul_mem b.property (inv_mem b'.property)
    rwa [← htb, mul_inv_cancel_right] at hmul
  have hchar : Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) =
      Matrix.diagChar u ((b' : GL n ℂ) : Matrix n n ℂ) *
        Matrix.diagChar u ((t : GL n ℂ) : Matrix n n ℂ) := by
    rw [← htb, Units.val_mul,
      (TauCeti.mem_blockTriangularGroup_iff.1 ht_tri).diagChar_mul
        (TauCeti.mem_blockTriangularGroup_iff.1 b'.property) ho u,
      mul_comm]
  rw [coeffMap_mul_blockTriangular ho hx hc h t ht_tri, smul_smul, hchar]

/-! ### Complex differentiability in the exponential chart -/

/-- On a `K`-highest vector `x` (for `-o`), `lowerLiePart ε ε' o 0 Y` acts identically to
`lowerMask ε' o Y`, because the strictly upper-triangular part `J Nᴴ J` kills `x`. -/
private theorem apply_lowerLiePart_zero {ε ε' : n → ℤˣ} {o : n → ℤ} {M : Type*} [AddCommGroup M]
    [Module ℂ M] {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {ν : n → ℂ} {x : M}
    (ho : Function.Injective o)
    (hx : TauCeti.IsKHighest ρ (fun i ↦ decide (ε' i = 1)) (-o) ν x) (Y : Matrix n n ℂ) :
    ρ (lowerLiePart ε ε' o 0 Y) x = ρ (lowerMask ε' o Y) x := by
  let U : Matrix n n ℂ := lowerMask ε' o Y - lowerLiePart ε ε' o 0 Y
  have hsub : lowerLiePart ε ε' o 0 Y = lowerMask ε' o Y - U := (sub_sub_cancel _ _).symm
  have hU_zero {i j : n} (h : ¬(o i < o j ∧ ε' j = ε' i)) : U i j = 0 := by
    simp [U, lowerLiePart_apply_apply, h]
  have hU_block : U ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun _ _ hij ↦
      hU_zero fun h ↦ hij h.2.symm
  have hU_tri : U.BlockTriangular o := fun _ _ hij ↦ hU_zero fun h ↦ hij.not_gt h.1
  have hU_diag (a : n) : U a a = 0 := by simp [U]
  have hU_apply : ρ U x = 0 := by
    rw [hx.map_apply_of_blockTriangular ho hU_block hU_tri]
    simp [hU_diag]
  rw [hsub, map_sub, LinearMap.sub_apply, hU_apply, sub_zero]

open scoped Matrix.Norms.L2Operator in
/-- In the exponential chart `Z ↦ h * expU (lowerLiePart ε ε' o 0 Z)`, the coefficient of a
`K`-highest vector is complex differentiable at `0`. -/
private theorem differentiableAt_coeffMap_expU_lowerLiePart {ε ε' : n → ℤˣ} {o : n → ℤ}
    {M X : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {ν : n → ℂ} {x : M}
    {c : TauCeti.Fock.unitaryGroup ε → M →ₗ[ℂ] X} (ho : Function.Injective o)
    (hx : TauCeti.IsKHighest ρ (fun i ↦ decide (ε' i = 1)) (-o) ν x) (hc : IsCoeffMap ρ c)
    (hc_cont : ∀ y : M, Continuous fun h : TauCeti.Fock.unitaryGroup ε ↦ c h y)
    (h : TauCeti.Fock.unitaryGroup ε) :
    DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦
      c (h * TauCeti.expU ⟨lowerLiePart ε ε' o 0 Z,
        lowerLiePart_mem_unitaryLieAlgebraOf ε ε' o 0 Z⟩) x) 0 := by
  let v (Z : Matrix n n ℂ) : Matrix.unitaryLieAlgebraOf (TauCeti.Fock.signMatrix ε) :=
    ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLieAlgebraOf ε ε' o 0 Z⟩
  let D (Z : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] X :=
    ((c (h * TauCeti.expU (v Z)) ∘ₗ (ρ.toLinearMap.flip x)) ∘ₗ
      (lowerMask ε' o : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)).toContinuousLinearMap
  have hD_cont : Continuous D :=
    continuous_clm_apply.2 fun Y ↦ (hc_cont _).comp
      (continuous_const.mul
        (TauCeti.continuous_expU.comp ((lowerLiePart ε ε' o 0).continuous.subtype_mk _)))
  have hD_apply (Y Z : Matrix n n ℂ) :
      D Z Y = c (h * TauCeti.expU (v Z)) (ρ (v Y : Matrix n n ℂ) x) := by
    simp [D, v, apply_lowerLiePart_zero ho hx]
  have hray (Y : Matrix n n ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ c (h * TauCeti.expU (v (s • Y))) x) (D (t • Y) Y) t := by
    have hv_smul (s : ℝ) : v (s • Y) = s • v Y :=
      Subtype.ext (map_smul (lowerLiePart ε ε' o 0) s Y)
    simpa only [hD_apply, hv_smul] using isCoeffMap_iff.1 hc h (v Y) x t
  exact (HasFDerivAt.of_rays (a := 0) hD_cont
    (by simpa only [zero_add] using hray)).differentiableAt

/-- `IsBlockFactor ε' y h b` states that `h` and `b` lie in `blockDiagonalSubalgebra ε'` and
their product equals `Matrix.compactPart ε' y`. -/
private structure IsBlockFactor {ε : n → ℤˣ} (ε' : n → ℤˣ) {o : n → ℤ}
    (y : Matrix n n ℂ) (h : TauCeti.Fock.unitaryGroup ε)
    (b : TauCeti.blockTriangularGroup ℂ o) : Prop where
  /-- The unitary factor lies in the `ε'`-block-diagonal subalgebra. -/
  h_mem : ((h : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε'
  /-- The upper-triangular factor lies in the `ε'`-block-diagonal subalgebra. -/
  b_mem : ((b : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε'
  /-- The product `h * b` equals the `ε'`-compact part of `y`. -/
  eq_mul : Matrix.compactPart ε' y =
    ((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ)

/-- `IsLowerLieChart ε ε' o ψ` packages the local factorization of `ε'`-block-diagonal matrices
near `1` into `exp (lowerLiePart ε ε' o 0 (ψ z)) * b` with `b` upper-triangular for `o`. -/
private def IsLowerLieChart (ε ε' : n → ℤˣ) (o : n → ℤ)
    (ψ : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ᶠ z : Matrix n n ℂ in 𝓝 1, z ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
    ∃ b : GL n ℂ,
      (b : Matrix n n ℂ) = 1 + (1 - lowerLiePart ε ε' o 0) (ψ z) ∧
      b ∈ TauCeti.blockTriangularGroup ℂ o ∧
      NormedSpace.exp (lowerLiePart ε ε' o 0 (ψ z)) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
      (b : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' ∧
      z = NormedSpace.exp (lowerLiePart ε ε' o 0 (ψ z)) * (b : Matrix n n ℂ)

/-- Local factorization near `y = h * b` via `exists_eventually_eq_mul_blockTriangularGroup`
applied to `lowerLiePart ε ε' o 0`, using a pre-built continuous linear shift map
`shift z = Matrix.compactPart ε' (h⁻¹ * z * b⁻¹)`. -/
private theorem eventually_local_chart_factor {ε ε' : n → ℤˣ} {o : n → ℤ}
    {ψ : Matrix n n ℂ → Matrix n n ℂ} (hchart : IsLowerLieChart ε ε' o ψ)
    {h : TauCeti.Fock.unitaryGroup ε} {b : TauCeti.blockTriangularGroup ℂ o}
    {y : Matrix n n ℂ} (hy : IsBlockFactor ε' y h b)
    {shift : Matrix n n ℂ → Matrix n n ℂ} (hshift_cont : Continuous shift)
    (hshift_apply : ∀ z : Matrix n n ℂ,
      shift z = Matrix.compactPart ε'
        ((↑(h : GL n ℂ)⁻¹ : Matrix n n ℂ) * z * (↑(b : GL n ℂ)⁻¹ : Matrix n n ℂ))) :
    shift y = 1 ∧
      ∀ᶠ y' : Matrix n n ℂ in 𝓝 y,
        ∃ t : TauCeti.blockTriangularGroup ℂ o,
          ((t : GL n ℂ) : Matrix n n ℂ) = 1 + (1 - lowerLiePart ε ε' o 0) (ψ (shift y')) ∧
          IsBlockFactor ε' y'
            (h * TauCeti.expU ⟨lowerLiePart ε ε' o 0 (ψ (shift y')),
              lowerLiePart_mem_unitaryLieAlgebraOf ε ε' o 0 _⟩)
            (t * b) := by
  have hh_inv : (↑(h : GL n ℂ)⁻¹ : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra.2
      (TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hy.h_mem).units_inv_left
  have hb_inv : (↑(b : GL n ℂ)⁻¹ : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' :=
    TauCeti.Fock.mem_blockDiagonalSubalgebra.2
      (TauCeti.Fock.mem_blockDiagonalSubalgebra.1 hy.b_mem).units_inv_left
  have hshift_eq (z : Matrix n n ℂ) :
      shift z = (↑(h : GL n ℂ)⁻¹ : Matrix n n ℂ) * Matrix.compactPart ε' z *
        (↑(b : GL n ℂ)⁻¹ : Matrix n n ℂ) := by
    rw [hshift_apply, Matrix.compactPart_mul_of_compactPart_eq_right
        (Matrix.compactPart_eq_self_of_mem_blockDiagonalSubalgebra hb_inv),
      Matrix.compactPart_mul_of_compactPart_eq_left
        (Matrix.compactPart_eq_self_of_mem_blockDiagonalSubalgebra hh_inv)]
  have hshift_y : shift y = 1 := by
    simp [hshift_eq, hy.eq_mul]
  refine ⟨hshift_y, ?_⟩
  filter_upwards [hshift_cont.tendsto' y 1 hshift_y hchart] with y' hy'
  have hmem_cp : shift y' ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' := by
    rw [hshift_apply]
    exact Matrix.compactPart_mem_blockDiagonalSubalgebra ε' _
  obtain ⟨t, ht_eq, ht_tri, hexp_mem, ht_mem, hmul⟩ := hy' hmem_cp
  refine ⟨⟨t, ht_tri⟩, ht_eq,
    ⟨by simpa [TauCeti.coe_expU] using mul_mem hy.h_mem hexp_mem,
     by simpa using mul_mem ht_mem hy.b_mem, ?_⟩⟩
  have hconj := congrArg
    (fun M : Matrix n n ℂ ↦ ((h : GL n ℂ) : Matrix n n ℂ) * M * ((b : GL n ℂ) : Matrix n n ℂ))
    hmul
  conv_lhs at hconj =>
    simp only [hshift_eq, Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul_cancel_right]
  rw [hconj]
  simp [TauCeti.coe_expU, Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Complex differentiability of `extend` at a point `y` admitting an `ε'`-block-diagonal
factorization `compactPart ε' y = h * b`, given the chart `ψ` from
`exists_eventually_eq_mul_blockTriangularGroup`. -/
private theorem differentiableAt_extension_at {ε ε' : n → ℤˣ} {o : n → ℤ} {u : n → ℤ}
    {M X : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {x : M}
    {c : TauCeti.Fock.unitaryGroup ε → M →ₗ[ℂ] X} (ho : Function.Injective o)
    (hx : TauCeti.IsKHighest ρ (fun i ↦ decide (ε' i = 1)) (-o) (fun a ↦ (u a : ℂ)) x)
    (hc : IsCoeffMap ρ c)
    (hc_cont : ∀ y : M, Continuous fun h : TauCeti.Fock.unitaryGroup ε ↦ c h y)
    {extend : Matrix n n ℂ → X}
    (hextend : ∀ (y : Matrix n n ℂ) (h : TauCeti.Fock.unitaryGroup ε)
      (b : TauCeti.blockTriangularGroup ℂ o), IsBlockFactor ε' y h b →
      extend y = Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) • c h x)
    {ψ : Matrix n n ℂ → Matrix n n ℂ}
    (hψ_complex : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1) (hψ_one : ψ 1 = 0)
    (hchart : IsLowerLieChart ε ε' o ψ)
    {y : Matrix n n ℂ} {h : TauCeti.Fock.unitaryGroup ε} {b : TauCeti.blockTriangularGroup ℂ o}
    (hy : IsBlockFactor ε' y h b) :
    DifferentiableAt ℂ extend y ∧
      ∀ᶠ y' : Matrix n n ℂ in 𝓝 y,
        ∃ (h' : TauCeti.Fock.unitaryGroup ε) (b' : TauCeti.blockTriangularGroup ℂ o),
          IsBlockFactor ε' y' h' b' := by
  let shift : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    Matrix.entryMask (fun i j ↦ ε' i = ε' j) ∘L
      mulLeftRight ℂ (Matrix n n ℂ) (↑(h : GL n ℂ)⁻¹ : Matrix n n ℂ)
        (↑(b : GL n ℂ)⁻¹ : Matrix n n ℂ)
  have hshift_apply (z : Matrix n n ℂ) :
      shift z = Matrix.compactPart ε' ((↑(h : GL n ℂ)⁻¹ : Matrix n n ℂ) * z *
        (↑(b : GL n ℂ)⁻¹ : Matrix n n ℂ)) := by
    ext i j; simp [shift]
  obtain ⟨hshift_y, hfac⟩ :=
    eventually_local_chart_factor hchart hy shift.continuous hshift_apply
  let inChart (Z : Matrix n n ℂ) : X :=
    (Matrix.diagChar u (1 + Z) * Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ)) •
      c (h * TauCeti.expU ⟨lowerLiePart ε ε' o 0 Z,
        lowerLiePart_mem_unitaryLieAlgebraOf ε ε' o 0 Z⟩) x
  have hcomp : DifferentiableAt ℂ (inChart ∘ ψ) (shift y) := by
    rw [hshift_y]
    refine .comp 1 ?_ hψ_complex.differentiableAt
    rw [hψ_one]
    have hdiag_diff : DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦ Matrix.diagChar u (1 + Z)) 0 :=
      (Matrix.analyticAt_diagChar (f := fun Z : Matrix n n ℂ ↦ 1 + Z)
        (fun i ↦ analyticAt_const.add
          ((Matrix.entryLinearMap (R := ℂ) (α := ℂ) i i).toContinuousLinearMap.analyticAt 0))
        (fun _ ↦ by simp) u).differentiableAt
    exact (hdiag_diff.mul_const _).smul
      (differentiableAt_coeffMap_expU_lowerLiePart ho hx hc hc_cont h)
  have hdiag (Z : Matrix n n ℂ) (i : n) :
      (1 + (1 - lowerLiePart ε ε' o 0) Z) i i = (1 + Z) i i := by
    simp
  refine ⟨(hcomp.comp y shift.differentiableAt).congr_of_eventuallyEq (hfac.mono fun y' hy' ↦ ?_),
    hfac.mono fun y' ⟨t, _, hbf⟩ ↦ ⟨_, t * b, hbf⟩⟩
  obtain ⟨t, ht_eq, hbf⟩ := hy'
  have hchar_t : Matrix.diagChar u ((t : GL n ℂ) : Matrix n n ℂ) =
      Matrix.diagChar u (1 + ψ (shift y')) := by
    simp only [Matrix.diagChar_def, ht_eq, hdiag]
  have hchar_mul : Matrix.diagChar u (((t * b : TauCeti.blockTriangularGroup ℂ o) : GL n ℂ) :
      Matrix n n ℂ) =
      Matrix.diagChar u (1 + ψ (shift y')) * Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) := by
    rw [Subgroup.coe_mul, Units.val_mul,
      (TauCeti.mem_blockTriangularGroup_iff.1 t.property).diagChar_mul
        (TauCeti.mem_blockTriangularGroup_iff.1 b.property) ho u,
      hchar_t]
  dsimp only [Function.comp_apply, inChart]
  rw [← hchar_mul]
  exact hextend y' _ (t * b) hbf

/-- **Single-place holomorphic extension of a `K`-highest coefficient.** Produces a function
`extend : Matrix n n ℂ → X` agreeing with `Matrix.diagChar u b • c h x` on every `ε'`-block-diagonal
product `h * b`, and complex differentiable on a neighbourhood of every such product. -/
private theorem exists_differentiable_extension_coeffMap {ε ε' : n → ℤˣ} {o : n → ℤ} {u : n → ℤ}
    {M X : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} {x : M}
    {c : TauCeti.Fock.unitaryGroup ε → M →ₗ[ℂ] X} (ho : Function.Injective o)
    (hx : TauCeti.IsKHighest ρ (fun i ↦ decide (ε' i = 1)) (-o) (fun a ↦ (u a : ℂ)) x)
    (hc : IsCoeffMap ρ c)
    (hc_cont : ∀ y : M, Continuous fun h : TauCeti.Fock.unitaryGroup ε ↦ c h y) :
    ∃ extend : Matrix n n ℂ → X,
      (∀ (h : TauCeti.Fock.unitaryGroup ε) (b : TauCeti.blockTriangularGroup ℂ o),
        ((h : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
        ((b : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
        extend (((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ)) =
          Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) • c h x) ∧
      (∀ (h : TauCeti.Fock.unitaryGroup ε) (b : TauCeti.blockTriangularGroup ℂ o),
        ((h : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
        ((b : GL n ℂ) : Matrix n n ℂ) ∈ TauCeti.Fock.blockDiagonalSubalgebra ε' →
        ∀ᶠ w : n → n → ℂ in 𝓝 (fun i j ↦
          (((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ)) i j),
          DifferentiableAt ℂ (fun z : n → n → ℂ ↦ extend (Matrix.of z)) w) := by
  open scoped Matrix.Norms.L2Operator in
  let factors (y : Matrix n n ℂ) :
      Set (TauCeti.Fock.unitaryGroup ε × TauCeti.blockTriangularGroup ℂ o) :=
    {p | IsBlockFactor ε' y p.1 p.2}
  have hwell (y : Matrix n n ℂ) :
      ∃ z : X, ∀ p ∈ factors y,
        Matrix.diagChar u ((p.2 : GL n ℂ) : Matrix n n ℂ) • c p.1 x = z := by
    refine ((factors y).pairwise_eq_iff_exists_eq _).1 ?_
    rintro ⟨h', b'⟩ hp' ⟨h, b⟩ hp -
    exact diagChar_smul_coeffMap_eq ho hx.map_single_self_apply hc (hp'.eq_mul.symm.trans hp.eq_mul)
  choose extend hextend using hwell
  obtain ⟨ψ, ⟨hψ_deriv, hψ_one⟩, hchart⟩ := exists_eventually_eq_mul_blockTriangularGroup ε' o
    (lowerLiePart ε ε' o 0) (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ))
    NormedSpace.exp_zero (exp_lowerLiePart_mem_blockDiagonalSubalgebra ε ε' o 0)
    (lowerMask_lowerLiePart ε ε' o 0)
  have hψ_complex : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [ContinuousLinearMap.id_apply] using
      hasFDerivAt_iff_isLittleO.mp hψ_deriv.hasFDerivAt
  have hext (y : Matrix n n ℂ) (h : TauCeti.Fock.unitaryGroup ε)
      (b : TauCeti.blockTriangularGroup ℂ o) (hbf : IsBlockFactor ε' y h b) :
      extend y = Matrix.diagChar u ((b : GL n ℂ) : Matrix n n ℂ) • c h x :=
    (hextend y (h, b) hbf).symm
  let ofCLM : (n → n → ℂ) →L[ℂ] Matrix n n ℂ :=
    (Matrix.ofLinearEquiv ℂ).toLinearMap.toContinuousLinearMap
  refine ⟨extend, fun h b hh hb ↦
      hext _ h b ⟨hh, hb, Matrix.compactPart_eq_self_of_mem_blockDiagonalSubalgebra
        (mul_mem hh hb)⟩,
    fun h b hh hb ↦ ?_⟩
  have hev : ∀ᶠ y in 𝓝 (((h : GL n ℂ) : Matrix n n ℂ) * ((b : GL n ℂ) : Matrix n n ℂ)),
      DifferentiableAt ℂ extend y :=
    (differentiableAt_extension_at ho hx hc hc_cont hext hψ_complex hψ_one hchart
      ⟨hh, hb, Matrix.compactPart_eq_self_of_mem_blockDiagonalSubalgebra (mul_mem hh hb)⟩).2.mono
      fun y ⟨h', b', hbf'⟩ ↦
        (differentiableAt_extension_at ho hx hc hc_cont hext hψ_complex hψ_one hchart hbf').1
  filter_upwards [ofCLM.continuous.continuousAt.tendsto.eventually hev] with w hw
  exact hw.comp w ofCLM.differentiableAt

/-! ### Holomorphic extension of multilinear pairings of `K`-highest coefficients -/

/-- **Holomorphic extension of coefficients of `K`-highest vectors.** Let `o` be injective. For
each `τ : Φ`, let `x τ` be a `K`-highest vector of weight `u τ` for the sign blocks of `ε'` and
the order `-o` in a `𝔤𝔩_n`-module `ρ τ`, let `c τ` be a continuous coefficient map for `ρ τ` into a
complex Banach space `X τ`, and let `ℓ` be a continuous multilinear form on `Π τ, X τ`. Then
`h ↦ ℓ (fun τ ↦ c τ (h τ) (x τ))` is holomorphic of weight `u` on `U(ε)^Φ`, in the variant with
block-diagonal restriction `ε'`. -/
theorem isHolOfWeight_coeffMap {Φ : Type*} [Fintype Φ] {ε ε' : n → ℤˣ} {o : n → ℤ}
    {u : Φ → n → ℤ} {M X : Φ → Type*} [∀ τ, AddCommGroup (M τ)] [∀ τ, Module ℂ (M τ)]
    [∀ τ, NormedAddCommGroup (X τ)] [∀ τ, NormedSpace ℂ (X τ)] [∀ τ, CompleteSpace (X τ)]
    {ρ : ∀ τ, Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ (M τ)} {x : ∀ τ, M τ}
    {c : ∀ τ, TauCeti.Fock.unitaryGroup ε → M τ →ₗ[ℂ] X τ}
    (ho : Function.Injective o)
    (hx : ∀ τ : Φ, TauCeti.IsKHighest (ρ τ) (fun i ↦ decide (ε' i = 1)) (-o)
      (fun a ↦ (u τ a : ℂ)) (x τ))
    (hc : ∀ τ : Φ, IsCoeffMap (ρ τ) (c τ))
    (hc_cont : ∀ (τ : Φ) (y : M τ), Continuous fun h : TauCeti.Fock.unitaryGroup ε ↦ c τ h y)
    (ℓ : ContinuousMultilinearMap ℂ X ℂ) :
    IsHolOfWeight ε o u (fun h : Φ → TauCeti.Fock.unitaryGroup ε ↦
      ℓ fun τ : Φ ↦ c τ (h τ) (x τ)) ε' := by
  choose extend hextend hdiff using fun τ : Φ ↦
    exists_differentiable_extension_coeffMap ho (hx τ) (hc τ) (hc_cont τ)
  refine isHolOfWeight_iff.2 ⟨fun z ↦ ℓ fun τ ↦ extend τ (z τ), fun h b hmem ↦ ⟨?_, ?_⟩⟩
  · have hev : ∀ᶠ w : Φ → n → n → ℂ in 𝓝 (fun τ i j ↦
        (((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) i j),
        DifferentiableAt ℂ (fun z : Φ → n → n → ℂ ↦ ℓ fun τ ↦ extend τ (Matrix.of (z τ))) w := by
      have hall : ∀ᶠ w : Φ → n → n → ℂ in 𝓝 (fun τ i j ↦
          (((h τ : GL n ℂ) : Matrix n n ℂ) * ((b τ : GL n ℂ) : Matrix n n ℂ)) i j),
          ∀ τ : Φ, DifferentiableAt ℂ (fun z : n → n → ℂ ↦ extend τ (Matrix.of z)) (w τ) :=
        nhds_pi.le (Filter.eventually_pi fun τ ↦ hdiff τ (h τ) (b τ) (hmem τ).1 (hmem τ).2)
      refine hall.mono fun w hw ↦ ℓ.analyticAt.differentiableAt.comp w
        (differentiableAt_pi.2 fun τ ↦
          (hw τ).comp (g := fun z : n → n → ℂ ↦ extend τ (Matrix.of z)) w
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Φ ↦ n → n → ℂ) τ).differentiableAt)
    exact DifferentiableOn.analyticAt_of_finiteDimensional
      (s := {w : Φ → n → n → ℂ |
        DifferentiableAt ℂ (fun z : Φ → n → n → ℂ ↦ ℓ fun τ ↦ extend τ (Matrix.of (z τ))) w})
      (fun _ hw ↦ hw.differentiableWithinAt) hev
  · simp only [hextend _ _ _ (hmem _).1 (hmem _).2, ℓ.map_smul_univ, smul_eq_mul]

end TauCeti.DiscreteSeries

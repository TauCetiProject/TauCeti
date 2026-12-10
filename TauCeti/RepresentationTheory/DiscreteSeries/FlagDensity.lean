/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlagOrbit
public import TauCeti.RepresentationTheory.DiscreteSeries.FlagJacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Densities on flags and the Jacobian of the unitary factor

Let `ε` be a sign vector, `G = U(diag ε)`, `o : n → ℤ` an injective order and
`B = TauCeti.blockTriangularGroup ℂ o`. A function `F` on matrices is a *density on flags*
(`TauCeti.DiscreteSeries.IsFlagDensity o F`) if `F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for
`y` invertible and `b ∈ B`, where `2ρ = twoRhoOn o ⊤`.

Each point of the open orbit `G B` factors as `Φ y * B y` with `Φ y ∈ G` and `B y ∈ B` of positive
diagonal. For a map `c` into a second unitary group `U(diag ε')` and an invertible `x`, this file
computes the logarithmic derivative `(Φ p)ᴴ J d(Φ (x c z))` at `p = x c y`: it is the map
`TauCeti.DiscreteSeries.flagTangentMap ε ε' o (B p)` applied to the logarithmic derivative
`(c y)ᴴ J' dc` of `c`. With `TauCeti.DiscreteSeries.abs_det_flagTangentMap` this gives the Jacobian
of the unitary factor, `|∏ i, (B p) i i ^ (2ρ) i| ^ 2` times that of `c`, the change of variables
behind the integration of flag densities over unitary groups.

## Main definitions and results

* `TauCeti.DiscreteSeries.IsFlagDensity`: the transformation rule under `B`, closed under sums,
  scalar multiples and left translation (`IsFlagDensity.comp_mul_left`).
* `TauCeti.DiscreteSeries.star_mul_mul_fderiv_unitaryFactor_comp`: the logarithmic derivative of
  `z ↦ Φ (x c z)`.
* `TauCeti.DiscreteSeries.abs_det_logDeriv_unitaryFactor_comp`: its Jacobian.

## Attribution

Adapted from `New.IsFlagDensity` and `New.abs_det_logDerivU_unitary_factor` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the logarithmic derivatives are a
fixed operator `New.logDerivU` read in real coordinates; here they are any linear maps into the
skew-Hermitian matrices with the right values, read through any linear equivalence.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε ε' : n → ℤˣ} {o : n → ℤ}

section Density

variable {E : Type*}

variable (o) in
/-- A function `F` on matrices is a **density on the flags** of the order `o` if
`F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRhoOn o ⊤`. -/
def IsFlagDensity [SMul ℝ E] (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ), ∀ b ∈ blockTriangularGroup ℂ o, F ((y * b : GL n ℂ) : Matrix n n ℂ) =
    ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y

/-- The zero function is a density on flags. -/
theorem isFlagDensity_zero [AddCommMonoid E] [Module ℝ E] :
    IsFlagDensity o (0 : Matrix n n ℂ → E) :=
  fun _ _ _ ↦ by simp

/-- A sum of densities on flags is a density on flags. -/
theorem IsFlagDensity.add [AddCommMonoid E] [Module ℝ E] {F F' : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (hF' : IsFlagDensity o F') : IsFlagDensity o (F + F') :=
  fun y b hb ↦ by rw [Pi.add_apply, Pi.add_apply, hF y b hb, hF' y b hb, smul_add]

/-- A scalar multiple of a density on flags is a density on flags. -/
theorem IsFlagDensity.const_smul [AddCommMonoid E] [Module ℝ E] {F : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (a : ℝ) : IsFlagDensity o (a • F) :=
  fun y b hb ↦ by rw [Pi.smul_apply, Pi.smul_apply, hF y b hb, smul_comm]

/-- A left translate `y ↦ F (x y)` of a density on flags is a density on flags. -/
theorem IsFlagDensity.comp_mul_left [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (x : GL n ℂ) : IsFlagDensity o fun y ↦ F ((x : Matrix n n ℂ) * y) :=
  fun y b hb ↦ by simpa [Matrix.mul_assoc] using hF (x * y) b hb

end Density

section Jacobian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ B : Matrix n n ℂ → GL n ℂ}

/-- **The logarithmic derivative of the unitary factor.** Let `o` be injective and write each `y`
of `G B` as `Φ y * B y` with `Φ y ∈ U(diag ε)` and `B y ∈ B` of positive diagonal. Let `c` have
derivative `dc` at `y` with `c y ∈ U(diag ε')`, and let `p = x c y` lie in `G B`. Then
`(Φ p)ᴴ J d(Φ (x c z)) v = J L (B p (J' ((c y)ᴴ J' dc v)) (B p)⁻¹)`, where `J = diag ε`,
`J' = diag ε'` and `L = lowerLiePart ε 1 o 2⁻¹`. -/
theorem star_mul_mul_fderiv_unitaryFactor_comp (ho : o.Injective)
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : GL n ℂ) {c : V → GL n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : c y ∈ Fock.unitaryGroup ε') (hdc : HasFDerivAt (fun z ↦ (c z : Matrix n n ℂ)) dc y)
    (hy : ((x * c y : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o) (v : V) :
    star (Φ ((x * c y : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ ((x * c z : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ)) y v =
      Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹
        ((B ((x * c y : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ) *
          (Fock.signMatrix ε' * (star (c y : Matrix n n ℂ) * Fock.signMatrix ε' * dc v)) *
            (↑(B ((x * c y : GL n ℂ) : Matrix n n ℂ))⁻¹ : Matrix n n ℂ)) := by
  set p : Matrix n n ℂ := ((x * c y : GL n ℂ) : Matrix n n ℂ)
  set u := Φ p
  set b := B p
  have hcomp : HasFDerivAt (fun z ↦ ((x * c z : GL n ℂ) : Matrix n n ℂ))
      ((x : Matrix n n ℂ) • dc) y := by
    simpa only [Units.val_mul] using hdc.const_mul (x : Matrix n n ℂ)
  have hd : HasFDerivAt (fun z ↦ (Φ ((x * c z : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ)) _ y :=
    HasFDerivAt.comp (f := fun z ↦ ((x * c z : GL n ℂ) : Matrix n n ℂ)) y
      (hasFDerivAt_unitaryFactor ho hΦ hB h_pos h_factor hy) hcomp
  rw [hd.fderiv]
  -- From `u b = x (c y)`: `u⁻¹ x = b (c y)⁻¹`, and `(c y)⁻¹ = J' (c y)ᴴ J'` as `c y ∈ U(J')`.
  have hub : u * b = x * c y := Units.ext (h_factor p hy)
  have hux : (↑u⁻¹ : Matrix n n ℂ) * (x : Matrix n n ℂ) =
      (b : Matrix n n ℂ) * (↑(c y)⁻¹ : Matrix n n ℂ) := by
    have h : u⁻¹ * x = b * (c y)⁻¹ := by
      calc u⁻¹ * x = u⁻¹ * (x * c y) * (c y)⁻¹ := by group
        _ = b * (c y)⁻¹ := by rw [← hub]; group
    simpa only [Units.val_mul] using congrArg Units.val h
  have hinv : (↑(c y)⁻¹ : Matrix n n ℂ) =
      Fock.signMatrix ε' * star (c y : Matrix n n ℂ) * Fock.signMatrix ε' := by
    refine Units.inv_eq_of_mul_eq_one_left ?_
    calc Fock.signMatrix ε' * star (c y : Matrix n n ℂ) * Fock.signMatrix ε' * (c y : Matrix n n ℂ)
        = Fock.signMatrix ε' *
            (star (c y : Matrix n n ℂ) * Fock.signMatrix ε' * (c y : Matrix n n ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mem_unitaryGroupOf_iff.mp hc, Fock.signMatrix_mul_signMatrix]
  have hstar : star (u : Matrix n n ℂ) * Fock.signMatrix ε * u = Fock.signMatrix ε :=
    mem_unitaryGroupOf_iff.mp (hΦ p hy)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc (star (u : Matrix n n ℂ) * Fock.signMatrix ε), hstar,
    ← Matrix.mul_assoc (↑u⁻¹ : Matrix n n ℂ), hux, hinv]
  simp only [Matrix.mul_assoc]
  rfl

/-- **The Jacobian of the unitary factor.** In the setting of
`star_mul_mul_fderiv_unitaryFactor_comp`, let `ℓc` and `ℓΦ` be real linear maps into the
skew-Hermitian matrices giving the logarithmic derivatives `(c y)ᴴ J' dc` of `c` and
`(Φ p)ᴴ J d(Φ (x c z))` of `z ↦ Φ (x c z)`, and read both in coordinates through a linear
equivalence `S`. Then the Jacobian of `z ↦ Φ (x c z)` is `|∏ i, (B p) i i ^ (2ρ) i| ^ 2` times that
of `c`, where `2ρ = twoRhoOn o ⊤`. -/
theorem abs_det_logDeriv_unitaryFactor_comp (ho : o.Injective)
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : GL n ℂ) {c : V → GL n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : c y ∈ Fock.unitaryGroup ε') (hdc : HasFDerivAt (fun z ↦ (c z : Matrix n n ℂ)) dc y)
    (hy : ((x * c y : GL n ℂ) : Matrix n n ℂ) ∈ openFlagOrbit ε o)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] V)
    {ℓc ℓΦ : V →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hℓc : ∀ v, (ℓc v : Matrix n n ℂ) = star (c y : Matrix n n ℂ) * Fock.signMatrix ε' * dc v)
    (hℓΦ : ∀ v, (ℓΦ v : Matrix n n ℂ) =
      star (Φ ((x * c y : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ ((x * c z : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ)) y v) :
    |LinearMap.det (S.toLinearMap ∘ₗ ℓΦ)| =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True)
          (B ((x * c y : GL n ℂ) : Matrix n n ℂ) : Matrix n n ℂ)‖ ^ 2 *
        |LinearMap.det (S.toLinearMap ∘ₗ ℓc)| := by
  set b := B ((x * c y : GL n ℂ) : Matrix n n ℂ)
  -- `ℓΦ` is `flagTangentMap ε ε' o b` after `ℓc`.
  have h : ℓΦ = flagTangentMap ε ε' o b ∘ₗ ℓc := LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [hℓΦ, star_mul_mul_fderiv_unitaryFactor_comp ho hΦ hB h_pos h_factor x hc hdc hy,
      LinearMap.comp_apply, coe_flagTangentMap_apply, hℓc]
  have h_conj : S.toLinearMap ∘ₗ ℓΦ =
      (S.toLinearMap ∘ₗ flagTangentMap ε ε' o b ∘ₗ S.symm.toLinearMap) ∘ₗ
        (S.toLinearMap ∘ₗ ℓc) := by
    ext v
    simp [h]
  rw [h_conj, LinearMap.det_comp, LinearMap.det_conj, abs_mul,
    abs_det_flagTangentMap ho ε ε' (hB _ hy) (h_pos _ hy)]

end Jacobian

end TauCeti.DiscreteSeries

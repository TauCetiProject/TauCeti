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
/-- A function `F` on matrices is a **density on the flags** of the injective order `o` if
`F (y b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for `y` invertible and `b` invertible and upper
triangular for `o`, where `2ρ = twoRhoOn o ⊤`. The matrices `b` are upper triangular in the order
of increasing `o`, so this `2ρ` is minus the sum of the roots of the triangular group. -/
def IsFlagDensity [SMul ℝ E] (F : Matrix n n ℂ → E) : Prop :=
  o.Injective ∧ ∀ (y : GL n ℂ), ∀ b ∈ blockTriangularGroup ℂ o,
    F ((y * b : GL n ℂ) : Matrix n n ℂ) =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y

/-- The order of a density on flags is injective. -/
theorem IsFlagDensity.injective [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F) :
    o.Injective :=
  hF.1

/-- The transformation rule of a density on flags. -/
theorem IsFlagDensity.apply_mul [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (y : GL n ℂ) {b : GL n ℂ} (hb : b ∈ blockTriangularGroup ℂ o) :
    F ((y * b : GL n ℂ) : Matrix n n ℂ) =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True) (b : Matrix n n ℂ)‖ ^ 2 • F y :=
  hF.2 y b hb

/-- For an injective order, the zero function is a density on flags. -/
theorem isFlagDensity_zero [AddCommMonoid E] [Module ℝ E] (ho : o.Injective) :
    IsFlagDensity o (0 : Matrix n n ℂ → E) :=
  ⟨ho, fun _ _ _ ↦ by simp⟩

/-- A sum of densities on flags is a density on flags. -/
theorem IsFlagDensity.add [AddCommMonoid E] [Module ℝ E] {F F' : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (hF' : IsFlagDensity o F') : IsFlagDensity o (F + F') :=
  ⟨hF.1, fun y b hb ↦ by rw [Pi.add_apply, Pi.add_apply, hF.2 y b hb, hF'.2 y b hb, smul_add]⟩

/-- A scalar multiple of a density on flags is a density on flags. -/
theorem IsFlagDensity.const_smul [AddCommMonoid E] [Module ℝ E] {F : Matrix n n ℂ → E}
    (hF : IsFlagDensity o F) (a : ℝ) : IsFlagDensity o (a • F) :=
  ⟨hF.1, fun y b hb ↦ by rw [Pi.smul_apply, Pi.smul_apply, hF.2 y b hb, smul_comm]⟩

/-- A left translate `y ↦ F (x y)` of a density on flags is a density on flags. -/
theorem IsFlagDensity.comp_mul_left [SMul ℝ E] {F : Matrix n n ℂ → E} (hF : IsFlagDensity o F)
    (x : GL n ℂ) : IsFlagDensity o fun y ↦ F ((x : Matrix n n ℂ) * y) :=
  ⟨hF.1, fun y b hb ↦ by simpa [Matrix.mul_assoc] using hF.2 (x * y) b hb⟩

/-- **A nonzero density on flags.** On two indices with the increasing order,
`y ↦ ‖det y‖ ^ 2 / ‖y e₀‖ ^ 4` is a density on flags: for `b` upper triangular,
`det (y b) = det y · b₀₀ b₁₁` and `y b e₀ = b₀₀ y e₀`, while `2ρ = (-1, 1)`. It takes the value `1`
at `y = 1`. -/
theorem isFlagDensity_norm_det_sq_div :
    IsFlagDensity (fun i : Fin 2 ↦ (i : ℤ)) fun y : Matrix (Fin 2) (Fin 2) ℂ ↦
      ‖y.det‖ ^ 2 / ‖y *ᵥ Pi.single 0 1‖ ^ 4 := by
  refine ⟨fun i j h ↦ Fin.ext (by simpa using h), fun y b hb ↦ ?_⟩
  have h10 : (b : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    mem_blockTriangularGroup_iff.1 hb (by decide)
  have hdet : (b : Matrix (Fin 2) (Fin 2) ℂ).det =
      (b : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (b : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    rw [det_fin_two, h10, mul_zero, sub_zero]
  have h00 : (b : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
    have h := ((isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
    rw [hdet] at h
    exact left_ne_zero_of_mul h
  -- `b e₀ = b₀₀ e₀`, as `b` is upper triangular.
  have hv : (b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ Pi.single 0 1 =
      (b : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [mulVec_single, h10]
  have hρ0 : twoRhoOn (fun i : Fin 2 ↦ (i : ℤ)) (fun _ _ ↦ True) 0 = -1 := by
    rw [twoRhoOn_def]
    decide
  have hρ1 : twoRhoOn (fun i : Fin 2 ↦ (i : ℤ)) (fun _ _ ↦ True) 1 = 1 := by
    rw [twoRhoOn_def]
    decide
  simp only [Units.val_mul, det_mul, ← mulVec_mulVec, hv, mulVec_smul, norm_smul, hdet,
    diagChar_def, Fin.prod_univ_two, hρ0, hρ1, _root_.zpow_neg, zpow_one, norm_mul, smul_eq_mul]
  rw [norm_inv]
  have h00' : ‖(b : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ 0 := norm_ne_zero_iff.2 h00
  field_simp

end Density

section Jacobian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ B : Matrix n n ℂ → GL n ℂ}

/-- **The logarithmic derivative of the unitary factor.** Let `o` be injective and write each `y`
of `G B` as `Φ y * B y` with `Φ y ∈ U(diag ε)` and `B y ∈ B` of positive diagonal. Let `c` have
derivative `dc` at `y` with `(c y)ᴴ J' (c y) = J'`, and let `p = x c y` lie in `G B`. Then
`(Φ p)ᴴ J d(Φ (x c z)) v = J L (B p (J' ((c y)ᴴ J' dc v)) (B p)⁻¹)`, where `J = diag ε`,
`J' = diag ε'` and `L = lowerLiePart ε 1 o 2⁻¹`. -/
theorem star_mul_mul_fderiv_unitaryFactor_comp (ho : o.Injective)
    (hΦ : ∀ y ∈ openFlagOrbit ε o, Φ y ∈ Fock.unitaryGroup ε)
    (hB : ∀ y ∈ openFlagOrbit ε o, B y ∈ blockTriangularGroup ℂ o)
    (h_pos : ∀ y ∈ openFlagOrbit ε o, ∀ i, 0 < (B y : Matrix n n ℂ) i i)
    (h_factor : ∀ y ∈ openFlagOrbit ε o, ((Φ y * B y : GL n ℂ) : Matrix n n ℂ) = y)
    (x : GL n ℂ) {c : V → Matrix n n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : star (c y) * Fock.signMatrix ε' * c y = Fock.signMatrix ε')
    (hdc : HasFDerivAt c dc y)
    (hy : ((x : Matrix n n ℂ) * c y) ∈ openFlagOrbit ε o) (v : V) :
    star (Φ ((x : Matrix n n ℂ) * c y) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ ((x : Matrix n n ℂ) * c z) : Matrix n n ℂ)) y v =
      Fock.signMatrix ε * lowerLiePart ε 1 o 2⁻¹
        ((B ((x : Matrix n n ℂ) * c y) : Matrix n n ℂ) *
          (Fock.signMatrix ε' * (star (c y) * Fock.signMatrix ε' * dc v)) *
            (↑(B ((x : Matrix n n ℂ) * c y))⁻¹ : Matrix n n ℂ)) := by
  set p : Matrix n n ℂ := (x : Matrix n n ℂ) * c y
  set u := Φ p
  set b := B p
  set J' := Fock.signMatrix ε'
  have hd : HasFDerivAt (fun z ↦ (Φ ((x : Matrix n n ℂ) * c z) : Matrix n n ℂ)) _ y :=
    HasFDerivAt.comp (f := fun z ↦ (x : Matrix n n ℂ) * c z) y
      (hasFDerivAt_unitaryFactor ho hΦ hB h_pos h_factor hy) (hdc.const_mul (x : Matrix n n ℂ))
  rw [hd.fderiv]
  -- `J' (c y)ᴴ J'` is a left inverse of `c y`, hence a right inverse, so `x = u b J' (c y)ᴴ J'`
  -- from `u b = x (c y)`.
  have hleft : J' * star (c y) * J' * c y = 1 := by
    calc J' * star (c y) * J' * c y = J' * (star (c y) * J' * c y) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hc, Fock.signMatrix_mul_signMatrix]
  have hux : (↑u⁻¹ : Matrix n n ℂ) * (x : Matrix n n ℂ) =
      (b : Matrix n n ℂ) * (J' * star (c y) * J') := by
    have hx : (x : Matrix n n ℂ) = (u : Matrix n n ℂ) * b * (J' * star (c y) * J') := by
      rw [← Units.val_mul, h_factor p hy, Matrix.mul_assoc, mul_eq_one_comm.mp hleft,
        Matrix.mul_one]
    rw [hx]
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hstar : star (u : Matrix n n ℂ) * Fock.signMatrix ε * u = Fock.signMatrix ε :=
    mem_unitaryGroupOf_iff.mp (hΦ p hy)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc (star (u : Matrix n n ℂ) * Fock.signMatrix ε), hstar,
    ← Matrix.mul_assoc (↑u⁻¹ : Matrix n n ℂ), hux]
  simp only [Matrix.mul_assoc]
  rfl -- `b` abbreviates `B p`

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
    (x : GL n ℂ) {c : V → Matrix n n ℂ} {dc : V →L[ℝ] Matrix n n ℂ} {y : V}
    (hc : star (c y) * Fock.signMatrix ε' * c y = Fock.signMatrix ε')
    (hdc : HasFDerivAt c dc y)
    (hy : ((x : Matrix n n ℂ) * c y) ∈ openFlagOrbit ε o)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ) ≃ₗ[ℝ] V)
    {ℓc ℓΦ : V →ₗ[ℝ] skewAdjoint.submodule ℝ (Matrix n n ℂ)}
    (hℓc : ∀ v, (ℓc v : Matrix n n ℂ) = star (c y) * Fock.signMatrix ε' * dc v)
    (hℓΦ : ∀ v, (ℓΦ v : Matrix n n ℂ) =
      star (Φ ((x : Matrix n n ℂ) * c y) : Matrix n n ℂ) * Fock.signMatrix ε *
        fderiv ℝ (fun z ↦ (Φ ((x : Matrix n n ℂ) * c z) : Matrix n n ℂ)) y v) :
    |LinearMap.det (S.toLinearMap ∘ₗ ℓΦ)| =
      ‖diagChar (twoRhoOn o fun _ _ ↦ True)
          (B ((x : Matrix n n ℂ) * c y) : Matrix n n ℂ)‖ ^ 2 *
        |LinearMap.det (S.toLinearMap ∘ₗ ℓc)| := by
  set b := B ((x : Matrix n n ℂ) * c y)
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

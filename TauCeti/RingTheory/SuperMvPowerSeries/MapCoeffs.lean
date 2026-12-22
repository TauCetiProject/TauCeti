/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import TauCeti.RingTheory.SuperMvPowerSeries.CoeffwiseSum
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Coefficientwise linear maps of power series in supercommuting variables

An `R`-linear map `D : Q → Q` of the coefficients acts on power series in the supercommuting
variables `p_γ` coefficient by coefficient,

`∑_J a_J p^J ↦ ∑_J D(a_J) p^J`

(`TauCeti.SuperMvPowerSeries.mapCoeffs`). This commutes with the right partial derivatives in the
variables `p_γ` (`TauCeti.SuperMvPowerSeries.pderiv_mapCoeffs`).

When the coefficients are graded by parity, the variables pass them through the grade involution
and `D` is a derivation of parity `k`, satisfying `D (a b) = D a b + (-1) ^ (k i) a D b` for `a` of
parity `i`, the coefficientwise map is again a derivation of parity `k`
(`TauCeti.SuperMvPowerSeries.mapCoeffs_mul_of_mem`). The sign that `D` picks up on passing the
variables of a monomial `p^K` of `x` is exactly compensated by the sign with which it passes the
twist `σ ^ |K|₁` applied to the coefficients of `y`.

Since the coefficients are written to the left of the monomials, the coefficientwise map of a
derivation `D` of the coefficients is the *left* derivation of the power series it determines. In
rational symplectic field theory the coefficients are polynomials in the variables `q_γ` of the
good Reeb orbits and `D` is the left partial derivative `∂/∂q_γ`. Its coefficientwise map is the
derivative in `q_γ` of a series in the `p`'s and `q`'s, which enters the Poisson bracket
`{p_γ, q_η} = δ_γη κ_γ` (Eliashberg–Givental–Hofer, §2.2; Latschev, §2.1). The construction
follows Mathlib's coefficientwise extension `Derivation.mapCoeffs` of a derivation to polynomials.

## Main definitions

* `TauCeti.SuperMvPowerSeries.mapCoeffs D`: the coefficientwise map of `D`, an `R`-linear map.

## Main results

* `TauCeti.SuperMvPowerSeries.mapCoeffs_monomial`, `TauCeti.SuperMvPowerSeries.mapCoeffs_C`: the
  map on monomials and constants.
* `TauCeti.SuperMvPowerSeries.pderiv_mapCoeffs`: coefficientwise maps commute with the derivatives
  in the variables.
* `TauCeti.SuperMvPowerSeries.mapCoeffs_coeffwiseSum`: coefficientwise maps commute with
  coefficientwise sums, and `TauCeti.SuperMvPowerSeries.coeffwiseSummable_mapCoeffs`: the maps of
  a family `D i` with only finitely many nonzero images `D i a` of each coefficient form a summable
  family.
* `TauCeti.SuperMvPowerSeries.isHomogeneous_mapCoeffs`: a coefficient map of parity `k` has parity
  `k`, and `TauCeti.SuperMvPowerSeries.mapCoeffs_mul_of_mem` is the signed Leibniz rule of the
  coefficientwise map of a derivation.

## References

* Y. Eliashberg, A. Givental and H. Hofer, *Introduction to symplectic field theory*, Geom. Funct.
  Anal. (2000), Special Volume, Part II, 560–673, §2.2.
* J. Latschev, *Remarks on the rational SFT formalism*, arXiv:2212.01814, §2.1.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace SuperMvPowerSeries

variable {Γ : Type*} {par : Γ → ZMod 2} {R Q : Type*} [CommSemiring R] [Ring Q] [Algebra R Q]
  {σ : Q →ₐ[R] Q}

variable (par σ) in
/-- The **coefficientwise map** `∑_J a_J p^J ↦ ∑_J D(a_J) p^J` of an `R`-linear map `D` of the
coefficients. -/
def mapCoeffs (D : Q →ₗ[R] Q) : SuperMvPowerSeries par σ →ₗ[R] SuperMvPowerSeries par σ where
  toFun x := ⟨fun J => D (x.coeff J), fun hJ => by
    rw [x.coeff_eq_zero_of_not_oddSquarefree hJ, map_zero]⟩
  map_add' x y := by
    ext J
    simp
  map_smul' r x := by
    ext J
    simp

@[simp]
theorem coeff_mapCoeffs (D : Q →ₗ[R] Q) (x : SuperMvPowerSeries par σ) (J : Γ →₀ ℕ) :
    (mapCoeffs par σ D x).coeff J = D (x.coeff J) :=
  (rfl)

@[simp]
theorem mapCoeffs_id : mapCoeffs par σ (LinearMap.id : Q →ₗ[R] Q) = LinearMap.id :=
  (rfl)

theorem mapCoeffs_comp (D E : Q →ₗ[R] Q) :
    mapCoeffs par σ (D ∘ₗ E) = mapCoeffs par σ D ∘ₗ mapCoeffs par σ E :=
  (rfl)

theorem mapCoeffs_monomial (D : Q →ₗ[R] Q) (J : Γ →₀ ℕ) (a : Q) :
    mapCoeffs par σ D (monomial par σ J a) = monomial par σ J (D a) := by
  ext K
  rcases eq_or_ne K J with rfl | hK
  · by_cases hsq : OddSquarefree par K
    · simp [coeff_monomial_same hsq]
    · simp [coeff_eq_zero_of_not_oddSquarefree _ hsq]
  · simp [coeff_monomial_ne hK]

/-! ### Coefficientwise sums -/

section Sum

variable {ι : Type*}

/-- A coefficientwise summable family stays summable under a coefficientwise map. -/
protected theorem CoeffwiseSummable.mapCoeffs {x : ι → SuperMvPowerSeries par σ}
    (hx : CoeffwiseSummable x) (D : Q →ₗ[R] Q) :
    CoeffwiseSummable fun i => mapCoeffs par σ D (x i) :=
  coeffwiseSummable_iff.mpr fun J => by
    simpa only [coeff_mapCoeffs] using
      Function.HasFiniteSupport.fun_comp (coeffwiseSummable_iff.mp hx J) (map_zero D)

/-- The coefficientwise maps of a family of linear maps `D i` form a coefficientwise summable
family as soon as every coefficient has only finitely many nonzero images `D i a`. -/
theorem coeffwiseSummable_mapCoeffs {D : ι → Q →ₗ[R] Q}
    (hD : ∀ a, Function.HasFiniteSupport fun i => D i a) (x : SuperMvPowerSeries par σ) :
    CoeffwiseSummable fun i => mapCoeffs par σ (D i) x :=
  coeffwiseSummable_iff.mpr fun J => by simpa only [coeff_mapCoeffs] using hD (x.coeff J)

/-- **Coefficientwise maps commute with coefficientwise sums.** -/
theorem mapCoeffs_coeffwiseSum {x : ι → SuperMvPowerSeries par σ} (hx : CoeffwiseSummable x)
    (D : Q →ₗ[R] Q) :
    mapCoeffs par σ D (coeffwiseSum x) = coeffwiseSum fun i => mapCoeffs par σ D (x i) := by
  ext J
  simpa only [coeff_mapCoeffs, coeff_coeffwiseSum] using
    map_finsum D (coeffwiseSummable_iff.mp hx J)

end Sum

variable [LinearOrder Γ]

@[simp]
theorem mapCoeffs_C (D : Q →ₗ[R] Q) (a : Q) :
    mapCoeffs par σ D (C par σ a) = C par σ (D a) := by
  rw [C_apply, C_apply, mapCoeffs_monomial]

/-- A coefficient map annihilating `1`, such as a derivation, annihilates the variables. -/
theorem mapCoeffs_X {D : Q →ₗ[R] Q} (hD : D 1 = 0) (γ : Γ) : mapCoeffs par σ D (X par σ γ) = 0 := by
  rw [X_def, mapCoeffs_monomial, hD, map_zero]

/-- **Coefficientwise maps commute with the derivatives in the variables.** -/
theorem pderiv_mapCoeffs (γ : Γ) (D : Q →ₗ[R] Q) (x : SuperMvPowerSeries par σ) :
    pderiv par σ γ (mapCoeffs par σ D x) = mapCoeffs par σ D (pderiv par σ γ x) := by
  ext J
  simp only [coeff_pderiv, coeff_mapCoeffs, ← Nat.cast_add_one, ← nsmul_eq_mul, map_nsmul,
    map_zsmul_unit]

/-! ### Coefficient derivations of the parity-graded coefficients -/

section Parity

open DirectSum

variable {𝒬 : ZMod 2 → Submodule R Q} [GradedAlgebra 𝒬] {D : Q →ₗ[R] Q} {k : ZMod 2}

omit [LinearOrder Γ] in
/-- **A coefficient map of parity `k` has parity `k`** on the power series. -/
theorem isHomogeneous_mapCoeffs (hD : LinearMap.IsHomogeneous D 𝒬 𝒬 k) :
    LinearMap.IsHomogeneous (mapCoeffs par (gradeInvolution 𝒬 : Q →ₐ[R] Q) D)
      (parityPiece par 𝒬) (parityPiece par 𝒬) k := by
  refine LinearMap.isHomogeneous_def.mpr fun i x hx =>
    (mem_parityPiece_iff (𝒬 := 𝒬)).mpr fun J => ?_
  rw [coeff_mapCoeffs]
  have h := hD.map_mem (mem_parityPiece_iff.mp hx J)
  rwa [sub_add_eq_add_sub] at h

/-- **The signed Leibniz rule of a coefficient derivation.** If `D` is a derivation of the
coefficients of parity `k`, `D (a b) = D a b + (-1) ^ (k * i) • (a D b)` for `a` of parity `i`,
then so is its coefficientwise map: for a power series `x` of parity `i`,
`D (x y) = D x y + (-1) ^ (k * i) • (x D y)`. -/
theorem mapCoeffs_mul_of_mem (hD : LinearMap.IsHomogeneous D 𝒬 𝒬 k)
    (hleib : ∀ {i : ZMod 2} {a : Q}, a ∈ 𝒬 i → ∀ b : Q,
      D (a * b) = D a * b + ((-1 : ℤˣ) ^ (k * i)) • (a * D b))
    {i : ZMod 2} {x : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)}
    (hx : x ∈ parityPiece par 𝒬 i) (y : SuperMvPowerSeries par (gradeInvolution 𝒬 : Q →ₐ[R] Q)) :
    mapCoeffs par _ D (x * y) =
      mapCoeffs par _ D x * y + ((-1 : ℤˣ) ^ (k * i)) • (x * mapCoeffs par _ D y) := by
  refine ext_of_oddSquarefree fun J hJ => ?_
  rw [coeff_add, coeff_smul, coeff_mapCoeffs, coeff_mul _ _ hJ, coeff_mul _ _ hJ,
    coeff_mul _ _ hJ, map_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  -- The sign `(-1) ^ (k * (i - |K|₁))` of passing the coefficient `x_K` combines with the sign
  -- `(-1) ^ (k * |K|₁)` of passing the twist of `y_L` to `(-1) ^ (k * i)`.
  have hsign : ((-1 : ℤˣ) ^ (k * (i - oddDegree par p.1))) * (-1) ^ (k * oddDegree par p.1) =
      (-1) ^ (k * i) := by
    rw [← uzpow_add, ← mul_add, sub_add_cancel]
  rw [map_zsmul_unit, hleib (mem_parityPiece_iff.mp hx p.1), coeff_mapCoeffs, coeff_mapCoeffs,
    hD.apply_gradeInvolution_pow]
  simp only [smul_add, mul_smul_comm, smul_smul, hsign]
  rw [mul_comm ((-1 : ℤˣ) ^ (k * i))]

end Parity

end SuperMvPowerSeries

end TauCeti

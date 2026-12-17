/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate
public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.PowerSeries.Subst.Inv

/-!
# Lagrange inversion for Laurent series over a commutative ring

For a unit power series `u`, let `f = X u(f)`. Both `f` and its compositional inverse `g = X / u`
are units in the Laurent series ring. Thus we can substitute `f` into a series with poles and
take arbitrary integer powers of `g`.

* `PowerSeries.zsmul_coeff_substOfIsUnit_substInvOfIsUnit` gives the residue formula
  `n [Xⁿ] H(f) = Res(H' g⁻ⁿ)` for the inverse of any formal coordinate `g`.
* `PowerSeries.zsmul_coeff_substOfIsUnit_lagrangeSolution` gives
  `n [Xⁿ] H(f) = [Xⁿ⁻¹] H' uⁿ`.
* `PowerSeries.zsmul_coeff_zpow_lagrangeSolution` specializes this to
  `n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] uⁿ`.

All exponents are integers. Keeping the factor `n` allows torsion in the coefficient ring.
The residue argument follows `PowerSeries.zsmul_coeff_substAlgHom_substInvOfIsUnit` over
fields, using the chain rule and residue invariance for `TauCeti.LaurentSeries.substAlgEquiv`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, 2nd ed., Theorem 5.4.2 and Corollary 5.4.3.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), 212–249,
  Theorem 2.1.1 and the residue proof on pp. 238–239.
* B. Braams, [lean-COMB](https://github.com/bjbraams/lean-COMB),
  `COMB/LagrangeInversion/Basic.lean`, for the field argument adapted in Tau Ceti.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries TauCeti.LaurentSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- For any series with unit linear coefficient, `substInvOfIsUnit` produces a Laurent unit.
Only the interpretation as a compositional inverse requires the constant term to vanish. -/
@[simp]
theorem isUnit_coe_substInvOfIsUnit (g : R⟦X⟧) (hg₁ : IsUnit (coeff 1 g)) :
    IsUnit ((substInvOfIsUnit g hg₁ : R⟦X⟧) : R⸨X⸩) :=
  isUnit_coe_of_isUnit_coeff_one (constantCoeff_substInvOfIsUnit g hg₁) (by simp)

/-- **Lagrange–Bürmann in residue form.** If `g` has zero constant coefficient and unit
linear coefficient, its compositional inverse `f` satisfies `n [Xⁿ] H(f) = Res(H' g⁻ⁿ)`
for every Laurent series `H` and integer `n`. -/
theorem zsmul_coeff_substOfIsUnit_substInvOfIsUnit {g : R⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : IsUnit (coeff 1 g)) (H : R⸨X⸩) (n : ℤ) :
    n • (substOfIsUnit (isUnit_coe_substInvOfIsUnit g hg₁) H).coeff n =
      (LaurentSeries.derivative R H *
        (↑((isUnit_coe_of_isUnit_coeff_one hg hg₁).unit ^ (-n)) : R⸨X⸩)).coeff (-1) := by
  let φ : TauCeti.FormalCoordinate R := ⟨g, hg, hg₁⟩
  have hinv : substAlgEquiv φ (substOfIsUnit (isUnit_coe_substInvOfIsUnit g hg₁) H) = H := by
    have h := substOfIsUnit_eq_substAlgEquiv φ⁻¹ (isUnit_coe_toPowerSeries φ⁻¹) H
    rw [← substAlgEquiv_symm] at h
    simp only [TauCeti.FormalCoordinate.toPowerSeries_inv] at h
    rw [h, AlgEquiv.apply_symm_apply]
  -- Pull back the residue of X⁻ⁿ D(H(f)) along g. The chain rule gives D(H(f)(g)) = DH.
  rw [← LaurentSeries.coeff_neg_one_single_neg_mul_derivative,
    ← coeff_neg_one_substAlgEquiv_mul_derivative φ]
  rw [map_mul, mul_assoc, ← derivative_substAlgEquiv, hinv]
  simp [substAlgEquiv_single, mul_comm]

/-- The solution of `f = X u(f)` for a unit power series `u` is a unit in the Laurent ring. -/
@[simp]
theorem isUnit_coe_lagrangeSolution (u : R⟦X⟧ˣ) :
    IsUnit ((lagrangeSolution (u : R⟦X⟧) : R⟦X⟧) : R⸨X⸩) :=
  isUnit_coe_of_isUnit_coeff_one (constantCoeff_lagrangeSolution _)
    (by simpa using isUnit_iff_constantCoeff.mp u.isUnit)

/-- **Laurent Lagrange inversion.** For a unit power series `u` and `f = X u(f)`, the identity
`n [Xⁿ] H(f) = [Xⁿ⁻¹] H' uⁿ` holds even for negative `n` and for `H` with poles. -/
theorem zsmul_coeff_substOfIsUnit_lagrangeSolution (u : R⟦X⟧ˣ) (H : R⸨X⸩) (n : ℤ) :
    n • (substOfIsUnit (isUnit_coe_lagrangeSolution u) H).coeff n =
      (LaurentSeries.derivative R H * ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩)).coeff (n - 1) := by
  let φ := TauCeti.FormalCoordinate.unitsEquiv.symm u⁻¹
  have hφ : φ.toPowerSeries = X * (↑u⁻¹ : R⟦X⟧) :=
    TauCeti.FormalCoordinate.toPowerSeries_unitsEquiv_symm u⁻¹
  have hf : lagrangeSolution (u : R⟦X⟧) = substInvOfIsUnit φ.toPowerSeries φ.isUnit_coeff_one := by
    have h₁ := hφ ▸ φ.isUnit_coeff_one
    rw [substInvOfIsUnit_congr hφ _ h₁]
    exact lagrangeSolution_eq_substInvOfIsUnit (Units.mul_inv u) h₁
  have h := zsmul_coeff_substOfIsUnit_substInvOfIsUnit φ.constantCoeff_toPowerSeries
    φ.isUnit_coeff_one H n
  -- Expand g⁻ⁿ as X⁻ⁿ uⁿ using the action of the coordinate g = X / u on monomials.
  have hpow := substAlgEquiv_single_of_eq_X_mul φ hφ (-n) 1
  rw [substAlgEquiv_single, HahnSeries.C_one, one_mul, inv_zpow', neg_neg] at hpow
  simp only [← hf, hpow] at h
  rwa [mul_left_comm, coeff_single_mul, one_mul, neg_sub_neg] at h

/-- **Integer powers of the Lagrange solution.** For `f = X u(f)` with `u` a unit,
`n [Xⁿ] fᵏ = k [Xⁿ⁻ᵏ] uⁿ` for all integers `k` and `n`. -/
theorem zsmul_coeff_zpow_lagrangeSolution (u : R⟦X⟧ˣ) (k n : ℤ) :
    n • (↑((isUnit_coe_lagrangeSolution u).unit ^ k) : R⸨X⸩).coeff n =
      k • ((↑(u ^ n) : R⟦X⟧) : R⸨X⸩).coeff (n - k) := by
  have h := zsmul_coeff_substOfIsUnit_lagrangeSolution u (single k 1) n
  rw [substOfIsUnit_single _ (.lagrangeSolution _), one_smul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_single, coeff_single_mul] at h
  simpa [zsmul_eq_mul, sub_sub_sub_cancel_right] using h

end PowerSeries

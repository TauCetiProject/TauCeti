/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Order

/-!
# The Lagrange–Bürmann formula in residue form

Let `R` be a commutative ring and `g ∈ R⟦X⟧` a power series with `g(0) = 0` and unit linear
coefficient, with compositional inverse `ψ` (Mathlib's `PowerSeries.substInvOfIsUnit`). For every
Laurent series `H` and every integer `n`,

`n [Xⁿ] H(ψ) = [X⁻¹] H′ g⁻ⁿ`,

where `H(ψ)` is the Laurent substitution `TauCeti.LaurentSeries.substOfIsUnit`. Over a field,
a nonzero linear coefficient suffices and the substitution agrees with
`TauCeti.LaurentSeries.substAlgHom`.

## Main results

* `PowerSeries.isUnit_coe_substInvOfIsUnit` shows that `ψ` is a Laurent unit.
* `PowerSeries.zsmul_coeff_substOfIsUnit_substInvOfIsUnit` proves the formula above.

Over a field we also have

* `PowerSeries.substAlgHom_substAlgHom_substInvOfIsUnit`: substituting `ψ` and then `g` into `H`
  gives back `H`.
* `PowerSeries.coeff_substAlgHom_substInvOfIsUnit`: `[Xⁿ] H(ψ) = [X⁻¹] g⁻ⁿ⁻¹ g′ H`.
* `PowerSeries.zsmul_coeff_substAlgHom_substInvOfIsUnit`: the field specialization.

The proof writes `n [Xⁿ] F` as the residue of `X⁻ⁿ F′` for `F = H(ψ)` and substitutes `g`:
substitution of a formal coordinate preserves residues after multiplication by `g′`, the chain
rule gives `F′(g) g′ = (F(g))′ = H′` since `F(g) = H`, and `X⁻ⁿ` becomes `g⁻ⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Theorem 5.4.2, (5.53), p. 39, and Corollary 5.4.3, (5.64), p. 43.
* I. M. Gessel, *Lagrange inversion*, J. Combin. Theory Ser. A 144 (2016), 212–249, (2.1.7) and
  (2.1.9), p. 215, and the residue proof on pp. 238–239.

The proofs are adapted from B. Braams, `lean-COMB`, `COMB/LagrangeInversion/Basic.lean`
(<https://github.com/bjbraams/lean-COMB>).
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries TauCeti.LaurentSeries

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

variable {K : Type*} [Field K]

/-- Substituting the compositional inverse `ψ` of `g` and then `g` into a Laurent series `H` gives
back `H`, since `ψ(g) = X`. -/
theorem substAlgHom_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (hg₀ : g ≠ 0) (H : K⸨X⸩) :
    TauCeti.LaurentSeries.substAlgHom hg hg₀
        (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
          (substInvOfIsUnit_ne_zero g hg₁.isUnit) H) = H := by
  rw [TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply]
  simp only [subst_substInvOfIsUnit_left g hg hg₁.isUnit, TauCeti.LaurentSeries.substAlgHom_X,
    AlgHom.id_apply]

/-- The coefficient of `Xⁿ` in the Laurent substitution `H(ψ)` of the compositional inverse `ψ` of
`g` is the residue of `g⁻ⁿ⁻¹ g′ H`, for every Laurent series `H` and every integer `n`
(Gessel, the residue proof on pp. 238–239). -/
theorem coeff_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      ((g : K⸨X⸩) ^ (-n - 1) * _root_.LaurentSeries.derivative K (g : K⸨X⸩) * H).coeff (-1) := by
  have hg₀ : g ≠ 0 := fun h => hg₁ (by rw [h, map_zero])
  set F := TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
    (substInvOfIsUnit_ne_zero g hg₁.isUnit) H
  -- `[Xⁿ] F` is the residue of `X⁻ⁿ⁻¹ F`, which the substitution `X ↦ g` preserves
  have hres : F.coeff n = (single (-n - 1) 1 * F).coeff (-1) := by
    rw [coeff_single_mul, one_mul]
    congr 1
    ring
  rw [hres, ← TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hg hg₀
    (order_eq_one_iff.2 ⟨hg₁, hg⟩), map_mul, substAlgHom_substAlgHom_substInvOfIsUnit hg hg₁ hg₀,
    TauCeti.LaurentSeries.substAlgHom_single, HahnSeries.C_one, one_mul, mul_right_comm]

/-- **The Lagrange–Bürmann formula over a field** (Stanley, EC2, Theorem 5.4.2 and
Corollary 5.4.3; Gessel, (2.1.7) and (2.1.9)): if `g(0) = 0` and `[X¹] g ≠ 0`, with
compositional inverse `ψ`, then for every Laurent series `H` and every integer `n`,
`n [Xⁿ] H(ψ) = [X⁻¹] H′ g⁻ⁿ`. -/
theorem zsmul_coeff_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      (_root_.LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) := by
  rw [← substOfIsUnit_eq_substAlgHom (isUnit_coe_substInvOfIsUnit g hg₁.isUnit)]
  simpa only [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec] using
    zsmul_coeff_substOfIsUnit_substInvOfIsUnit hg hg₁.isUnit H n

end PowerSeries

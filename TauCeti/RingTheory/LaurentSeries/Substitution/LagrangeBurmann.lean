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

Let `K` be a field and `g ∈ K⟦X⟧` a power series with `g(0) = 0` and `[X¹] g ≠ 0`, and let `f` be
its compositional inverse (`PowerSeries.substInvOfIsUnit`). For every Laurent series `H ∈ K⸨X⸩`
and every integer `n`, the Lagrange–Bürmann formula

`n [Xⁿ] H(f) = [X⁻¹] H' g⁻ⁿ`

holds, where `H(f)` is the Laurent substitution `TauCeti.LaurentSeries.substAlgHom` and `g⁻ⁿ` is
taken in the field `K⸨X⸩`. There is no hypothesis on the characteristic of `K`; the natural
multiple `n` on the left replaces the division by `n` of the classical statement, and at `n = 0`
both sides vanish.

The formula rests on two facts of the residue calculus: the coordinate change `X ↦ g`, of order
one, preserves residues after multiplication by `g'`, which gives
`[Xⁿ] H(f) = [X⁻¹] g⁻ⁿ⁻¹ g' H` (`PowerSeries.coeff_substAlgHom_substInvOfIsUnit`); and residues of
derivatives vanish, which turns this into the formula by integration by parts.

For power series `H` and the solution `T` of `T = X Φ(T)`, the companion formula over every
commutative ring is
`PowerSeries.natCast_mul_coeff_subst_eq_coeff_derivative_mul_pow_of_eq_X_mul_subst`.

## Main results

* `PowerSeries.coeff_substAlgHom_substInvOfIsUnit`: `[Xⁿ] H(f) = [X⁻¹] g⁻ⁿ⁻¹ g' H`.
* `PowerSeries.zsmul_coeff_substAlgHom_substInvOfIsUnit`: the Lagrange–Bürmann formula
  `n [Xⁿ] H(f) = [X⁻¹] H' g⁻ⁿ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, 2nd ed., Cambridge University Press, 2024,
  Theorem 5.4.2, (5.53), and Corollary 5.4.3, (5.64).
* I. M. Gessel, Lagrange inversion, *J. Combin. Theory Ser. A* 144 (2016), (2.1.7) and (2.1.9),
  with the residue proof on pp. 238–239.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace PowerSeries

variable {K : Type*} [Field K] {g : K⟦X⟧}

/-- The coefficient of `Xⁿ` in the Laurent substitution `H(f)` of the compositional inverse `f` of
`g` is the residue of `g⁻ⁿ⁻¹ g' H`, for every Laurent series `H` and every integer `n`. -/
theorem coeff_substAlgHom_substInvOfIsUnit (hg : constantCoeff g = 0) (hg₁ : coeff 1 g ≠ 0)
    (H : K⸨X⸩) (n : ℤ) :
    (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      ((g : K⸨X⸩) ^ (-n - 1) * LaurentSeries.derivative K (g : K⸨X⸩) * H).coeff (-1) := by
  have hg₀ : g ≠ 0 := fun h ↦ hg₁ (by simp [h])
  -- substituting `f` and then `g` is substituting `f(g) = X`
  have hX : ∀ {φ : K⟦X⟧} (h₀ : constantCoeff φ = 0) (h₁ : φ ≠ 0), φ = X →
      TauCeti.LaurentSeries.substAlgHom h₀ h₁ H = H := by
    rintro φ h₀ h₁ rfl
    simp
  set F := TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
    (substInvOfIsUnit_ne_zero g hg₁.isUnit) H
  have hF : TauCeti.LaurentSeries.substAlgHom hg hg₀ F = H := by
    rw [TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply]
    exact hX _ _ (subst_substInvOfIsUnit_left g hg hg₁.isUnit)
  -- `[Xⁿ] F` is the residue of `X⁻ⁿ⁻¹ F`, which the substitution `X ↦ g` preserves
  have hres : F.coeff n = (single (-n - 1) 1 * F).coeff (-1) := by
    rw [coeff_single_mul, one_mul]
    congr 1
    ring
  rw [hres, ← TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hg hg₀
    (order_eq_one_iff.mpr ⟨hg₁, hg⟩), map_mul, hF, TauCeti.LaurentSeries.substAlgHom_single,
    HahnSeries.C_one, one_mul, mul_right_comm]

/-- **Lagrange–Bürmann formula over a field.** Let `g` have `g(0) = 0` and `[X¹] g ≠ 0`, with
compositional inverse `f`. For every Laurent series `H` and every integer `n`,
`n [Xⁿ] H(f) = [X⁻¹] H' g⁻ⁿ`, where `H(f)` is the Laurent substitution. -/
theorem zsmul_coeff_substAlgHom_substInvOfIsUnit (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      (LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) := by
  -- integration by parts: the residue of `D(g⁻ⁿ H)` vanishes
  have hD := LaurentSeries.coeff_neg_one_derivative (R := K) ((g : K⸨X⸩) ^ (-n) * H)
  rw [LaurentSeries.derivative_mul, ← TauCeti.laurentSeriesDerivation_apply,
    Derivation.leibniz_zpow, TauCeti.laurentSeriesDerivation_apply, coeff_add] at hD
  simp only [smul_eq_mul, ← Int.cast_smul_eq_zsmul K, smul_mul_assoc, HahnSeries.coeff_smul,
    Int.cast_neg] at hD
  rw [coeff_substAlgHom_substInvOfIsUnit hg hg₁, zsmul_eq_mul,
    mul_comm (LaurentSeries.derivative K H)]
  linear_combination -hD

end PowerSeries

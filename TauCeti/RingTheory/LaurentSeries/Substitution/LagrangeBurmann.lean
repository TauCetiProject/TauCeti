/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import TauCeti.RingTheory.PowerSeries.Subst.Inv

/-!
# The Lagrange–Bürmann formula in residue form

Let `K` be a field and `g ∈ K⟦X⟧` a power series with `g(0) = 0` and `[X¹] g ≠ 0`, with
compositional inverse `ψ` (Mathlib's `PowerSeries.substInvOfIsUnit`). For every Laurent series
`H` and every integer `n`,

`n [Xⁿ] H(ψ) = [X⁻¹] H′ g⁻ⁿ`,

where `H(ψ)` is the Laurent substitution `TauCeti.LaurentSeries.substAlgHom`. No hypothesis on the
characteristic of `K` is needed.

## Main results

* `PowerSeries.zsmul_coeff_substAlgHom_substInvOfIsUnit`: the Lagrange–Bürmann formula above.

The proof writes `n [Xⁿ] F` as the residue of `X⁻ⁿ F′` for `F = H(ψ)` and substitutes `g`:
substitution of a series of order one preserves residues after multiplication by `g′`, the chain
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
open HahnSeries PowerSeries

namespace PowerSeries

variable {K : Type*} [Field K]

/-- **The Lagrange–Bürmann formula over a field** (Stanley, EC2, Theorem 5.4.2 and
Corollary 5.4.3; Gessel, (2.1.7) and (2.1.9)): if `g(0) = 0` and `[X¹] g ≠ 0`, with
compositional inverse `ψ`, then for every Laurent series `H` and every integer `n`,
`n [Xⁿ] H(ψ) = [X⁻¹] H′ g⁻ⁿ`. -/
theorem zsmul_coeff_substAlgHom_substInvOfIsUnit {g : K⟦X⟧} (hg : constantCoeff g = 0)
    (hg₁ : coeff 1 g ≠ 0) (H : K⸨X⸩) (n : ℤ) :
    n • (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H).coeff n =
      (_root_.LaurentSeries.derivative K H * (g : K⸨X⸩) ^ (-n)).coeff (-1) := by
  have hg₀ : g ≠ 0 := fun h => hg₁ (by rw [h, map_zero])
  have hord : g.order = 1 := by
    have h := (order_eq_nat (φ := g) (n := 1)).2 ⟨hg₁, fun i hi => by
      obtain rfl : i = 0 := by omega
      rwa [coeff_zero_eq_constantCoeff_apply]⟩
    exact_mod_cast h
  -- substituting `g` into `H(ψ)` gives back `H`, since `ψ(g) = X`
  have hgF : TauCeti.LaurentSeries.substAlgHom hg hg₀
      (TauCeti.LaurentSeries.substAlgHom (constantCoeff_substInvOfIsUnit g hg₁.isUnit)
        (substInvOfIsUnit_ne_zero g hg₁.isUnit) H) = H := by
    rw [TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply]
    simp only [subst_substInvOfIsUnit_left g hg hg₁.isUnit, TauCeti.LaurentSeries.substAlgHom_X,
      AlgHom.id_apply]
  -- `n [Xⁿ] F` is the residue `[X⁻¹] X⁻ⁿ F′`
  have hres : ∀ F : K⸨X⸩,
      n • F.coeff n = (single (-n) (1 : K) * LaurentSeries.derivative K F).coeff (-1) :=
    fun F => by
      rw [coeff_single_mul, one_mul, show (-1 : ℤ) - -n = n - 1 by ring,
        LaurentSeries.coeff_derivative_sub_one]
  rw [hres, ← TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative hg hg₀ hord,
    map_mul, mul_assoc, ← TauCeti.LaurentSeries.derivative_substAlgHom, hgF,
    TauCeti.LaurentSeries.substAlgHom_single, HahnSeries.C_one, one_mul, mul_comm]

end PowerSeries

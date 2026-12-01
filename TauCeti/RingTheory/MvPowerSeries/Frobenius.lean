/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import TauCeti.RingTheory.RingHom.Free

import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.MvPowerSeries.Expand

/-!
# Power series in finitely many variables are free over their Frobenius

Let `R` be a commutative ring and `σ` a finite type. Through the expansion
`f(X) ↦ f(X ^ p)`, the power series ring `R⟦X_σ⟧` is a free module over itself, with basis the
monomials `X ^ ν` whose exponents satisfy `ν i < p`: every power series is uniquely
`∑ X ^ ν g_ν(X ^ p)`, where `g_ν` collects the coefficients of `f` at the exponents
`p • μ + ν`. If moreover `R` is a perfect ring of characteristic `p`, the Frobenius `f ↦ f ^ p`
of `R⟦X_σ⟧` is the expansion followed by the coefficientwise Frobenius, which is a ring
automorphism, so `R⟦X_σ⟧` is free over its Frobenius. For a perfect field `k` this is the
statement that `k⟦X₁, …, X_n⟧` is free of rank `p ^ n` over `k⟦X₁ ^ p, …, X_n ^ p⟧`, which is the
input to Hochster's Frobenius criterion for splittings.

## Main results

* `MvPowerSeries.instCharP`, `MvPowerSeries.instExpChar`: `R⟦X_σ⟧` has the characteristic and
  the exponential characteristic of `R`.
* `MvPowerSeries.free_expand`: in finitely many variables, the expansion `f(X) ↦ f(X ^ p)` is
  free.
* `MvPowerSeries.free_frobenius`: over a perfect ring, the Frobenius of `R⟦X_σ⟧` is free.

## References

* E. Kunz, *Characterizations of regular local rings of characteristic `p`*, Amer. J. Math. 91
  (1969), 772–784.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Power series over a ring of characteristic `p` have characteristic `p`, since the constants
embed. -/
instance instCharP (p : ℕ) [CharP R p] : CharP (MvPowerSeries σ R) p :=
  charP_of_injective_ringHom C_injective p

/-- Power series over a ring of exponential characteristic `p` have exponential characteristic
`p`, since the constants embed. -/
instance instExpChar (p : ℕ) [ExpChar R p] : ExpChar (MvPowerSeries σ R) p :=
  expChar_of_injective_ringHom C_injective p

variable (p : ℕ)

/-- The Frobenius of `R⟦X_σ⟧` is the expansion `f(X) ↦ f(X ^ p)` followed by the Frobenius of the
coefficients. -/
theorem frobenius_eq_map_comp_expand [ExpChar R p] :
    frobenius (MvPowerSeries σ R) p =
      (map (frobenius R p)).comp (expand p (expChar_ne_zero R p)).toRingHom := by
  ext f : 1
  exact (map_frobenius_expand p (expChar_ne_zero R p)).symm

variable [Finite σ]

/-- **Power series are free over their expansion.** In finitely many variables, `R⟦X_σ⟧` is a
free module over itself through `f(X) ↦ f(X ^ p)`, with basis the monomials `X ^ ν` with
`ν i < p` for all `i`. -/
theorem free_expand (hp : p ≠ 0) :
    (expand p hp : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R).toRingHom.Free := by
  classical
  have := Fintype.ofFinite σ
  -- The monomials `X ^ ν` with exponents `ν i < p`.
  refine RingHom.Free.of_bijective_sum_mul
    (fun ν : σ → Fin p ↦ monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) (1 : R))
    ⟨fun g g' h ↦ funext fun ν ↦ ext fun μ ↦ ?_, fun f ↦ ?_⟩
  · simpa using (coeff_sum_monomial_mul_expand p hp g μ ν).symm.trans
      (congr(coeff _ $h).trans (coeff_sum_monomial_mul_expand p hp g' μ ν))
  -- The component `g ν` collects the coefficients of `f` at the exponents `p • μ + ν`. A power
  -- series is by definition its coefficient function, so `g ν` is given as one, and
  -- `coeff_apply` reads its coefficients back.
  let g (ν : σ → Fin p) : MvPowerSeries σ R := fun μ ↦
    coeff (p • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f
  refine ⟨g, ext fun α ↦ ?_⟩
  let μ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ α i / p
  let ν (i : σ) : Fin p := ⟨α i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  have hα : α = p • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν) := by
    ext i
    simp [μ, ν, Nat.div_add_mod]
  rw [hα]
  exact (coeff_sum_monomial_mul_expand p hp g μ ν).trans (coeff_apply (g ν) μ)

/-- **Power series over a perfect ring are free over their Frobenius.** If `R` is a perfect ring of
characteristic `p`, then `R⟦X_σ⟧` is a free module over itself through `f ↦ f ^ p`. -/
theorem free_frobenius [ExpChar R p] [PerfectRing R p] :
    (frobenius (MvPowerSeries σ R) p).Free := by
  rw [frobenius_eq_map_comp_expand]
  refine (free_expand p _).comp (RingHom.Free.of_bijective ⟨fun f g h ↦ ?_, fun f ↦ ?_⟩)
  · ext n
    exact (bijective_frobenius R p).injective (by simpa using congr(coeff n $h))
  · refine ⟨map (frobeniusEquiv R p).symm f, ?_⟩
    ext n
    simp

end MvPowerSeries

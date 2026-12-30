/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.RingTheory.PowerSeries.Frobenius.Norm
public import TauCeti.RingTheory.PowerSeries.MahlerDerivation
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Coleman's norm and trace under logarithmic differentiation

Write `Y = 1 + X`, let `φ` substitute `Y ^ p - 1` for `X` in `R⟦X⟧`, and let `N` and `τ` be the
norm and trace of `R⟦X⟧` as an algebra over itself through `φ`. Let `∂ = Y d/dX` be the Mahler
derivation and `Δ u = ∂ u / u` the Mahler logarithmic derivative of a unit `u`.

Since `∂ (Y ^ p - 1) = p Y ^ p`, the chain rule gives `∂ (φ f) = p φ (∂ f)`: the derivation `∂` of
the receiving copy of `R⟦X⟧` extends the derivation `p ∂` of the base. A derivation extending one
of the base differentiates the norm through the trace (`Derivation.leibniz_norm`), so

`τ (Δ u) = p Δ (N u)`

for every unit `u` and every `p`, over any commutative ring `R`. In particular `τ (Δ u) = p Δ u`
when `u` is norm-fixed. Over `ℤ_p`, where `τ = p ψ`, this says that the logarithmic derivative of
a norm-fixed unit is fixed by the bounded averaging operator `ψ`; this is the first step from
Coleman power series to measures.

## Main results

* `PowerSeries.mahlerDerivation_frobeniusSubst`: `∂ (φ f) = p φ (∂ f)`.
* `PowerSeries.trace_frobeniusAlgebra_mahlerLogDeriv`: `τ (Δ u) = p Δ (N u)`.
* `PowerSeries.trace_frobeniusAlgebra_mahlerLogDeriv_of_mem`: `τ (Δ u) = p Δ u` for a norm-fixed
  unit `u`.

## References

* R. F. Coleman, *Division values in local fields*, Invent. Math. 53 (1979), 91–116, §2.
* J. Coates and R. Sujatha, *Cyclotomic Fields and Zeta Values*, Lemma 2.4.5.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Definition 12.8
  and Lemma 12.10.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ)

-- Keep the Frobenius algebra explicit throughout, since the ordinary self-algebra has rank one.
local notation "N" => @Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)
local notation "τ" => @Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p)

/-- **The Mahler derivation of a Frobenius substitution.** `∂ (φ f) = p φ (∂ f)`, where
`∂ = (1 + X) d/dX` and `φ` substitutes `(1 + X) ^ p - 1` for `X`. -/
theorem mahlerDerivation_frobeniusSubst (f : R⟦X⟧) :
    mahlerDerivation R (frobeniusSubst R p f) = p * frobeniusSubst R p (mahlerDerivation R f) := by
  -- `∂ (Y ^ p - 1) = p Y ^ p`, and `∂ (φ f) = φ (f') * ∂ (Y ^ p - 1)` by the chain rule.
  have hg : (1 + X : R⟦X⟧) * d⁄dX ((1 + X : R⟦X⟧) ^ p - 1) =
      (p : R⟦X⟧) * (1 + X : R⟦X⟧) ^ p := by
    rw [← mahlerDerivation_apply, map_sub, Derivation.map_one_eq_zero, sub_zero,
      mahlerDerivation_one_add_X_pow, nsmul_eq_mul]
  have hd : d⁄dX (frobeniusSubst R p f) =
      frobeniusSubst R p (d⁄dX f) * d⁄dX ((1 + X : R⟦X⟧) ^ p - 1) := by
    simpa only [frobeniusSubst_apply] using derivative_subst (hasSubst_one_add_X_pow_sub_one p)
  rw [mahlerDerivation_apply, mahlerDerivation_apply, hd, map_mul, frobeniusSubst_one_add_X]
  linear_combination frobeniusSubst R p (d⁄dX f) * hg

/-- **The trace of a logarithmic derivative.** For every unit `u` of `R⟦X⟧`, Coleman's trace of
the Mahler logarithmic derivative `Δ u` is `p` times the logarithmic derivative of Coleman's norm
of `u`: `τ (Δ u) = p Δ (N u)`. Here `N` and `τ` are the norm and trace of `R⟦X⟧` over itself
through `φ`, with values in the base copy of `R⟦X⟧`. -/
theorem trace_frobeniusAlgebra_mahlerLogDeriv (u : R⟦X⟧ˣ) :
    τ (mahlerLogDeriv u) = p * mahlerLogDeriv (Units.map N u) := by
  -- The Mahler derivation of the receiving copy extends `p ∂` on the base copy, so the
  -- logarithmic derivative of the norm is the trace of the logarithmic derivative.
  have h : (p : R⟦X⟧) * mahlerDerivation R (N u) = N u * τ (mahlerLogDeriv u) := by
    let := frobeniusAlgebra R p
    have := (p • mahlerDerivation R).leibniz_norm (mahlerDerivation R) (fun a ↦ by
      rw [algebraMap_frobeniusAlgebra_apply, algebraMap_frobeniusAlgebra_apply,
        mahlerDerivation_frobeniusSubst, smul_apply, map_nsmul, nsmul_eq_mul]) u
    rwa [smul_apply, nsmul_eq_mul, mul_comm (↑u⁻¹ : R⟦X⟧), ← mahlerLogDeriv_def] at this
  -- Multiply by `N u⁻¹`.
  have hinv : N ↑u⁻¹ * N ↑u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [mahlerLogDeriv_def (Units.map N u), Units.coe_map, Units.coe_map_inv]
  linear_combination -N ↑u⁻¹ * h - τ (mahlerLogDeriv u) * hinv

/-- For a norm-fixed unit `u`, Coleman's trace multiplies the Mahler logarithmic derivative by
`p`: `τ (Δ u) = p Δ u`. -/
theorem trace_frobeniusAlgebra_mahlerLogDeriv_of_mem {u : R⟦X⟧ˣ}
    (hu : u ∈ frobeniusNormFixedUnits R p) : τ (mahlerLogDeriv u) = p * mahlerLogDeriv u := by
  rw [trace_frobeniusAlgebra_mahlerLogDeriv, show Units.map N u = u from Units.ext
    ((Units.coe_map N u).trans ((mem_frobeniusNormFixedUnits p).mp hu))]

end PowerSeries

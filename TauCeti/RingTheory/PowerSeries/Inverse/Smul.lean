/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Dividing a vector-valued polynomial identity by a polynomial

Let `K` be an infinite integral domain, `V` a torsion-free `K`-module (for instance a vector space
over an infinite field) and `Q` a polynomial over a ring `R` with `Algebra R K` and `Q(0)` a unit.
If `∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for every `U ∈ K`, then each `a r`
with `r ∈ s` is a combination of the `b i`, with coefficients the coefficients of degree `r` of the
power series `Q⁻¹ X ^ i`. These coefficients lie in `R` and depend only on `Q`, `r` and `i`.

Reading off coefficients this way embeds `V` in the vector space `Frac(K) ⊗ V`, where linear
forms separate points, and uses that a polynomial over `Frac(K)` is determined by its values on the
infinite set `K`. The
comparison step for power sums over an infinite integral domain and a torsion-free module is in
the section "Recovering the coefficients" of `TauCeti.LinearAlgebra.PolynomialFamily`.

## Main results

* `TauCeti.sum_coeff_invOfUnit_smul_eq`: `∑_{i ∈ t} [X ^ r](Q⁻¹ X ^ i) • b i = a r`.

## References

Ported from `sum_coeff_invOfUnit_smul_eq` in `grh/src/Lib/Weil/Unramified/SplitHecke.lean` of
grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), stated there for `K = ℂ`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace TauCeti

/-- **Dividing a vector-valued polynomial identity by `Q`.** Let `K` be an infinite integral
domain and `V` a torsion-free `K`-module. If `Q : R[X]` has a unit constant coefficient `u` and
`∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for every `U ∈ K`, then for `r ∈ s`, `a r`
is `∑_{i ∈ t} c_i • b i`, where `c_i ∈ R` is the coefficient of `X ^ r` in `Q⁻¹ X ^ i`. -/
theorem sum_coeff_invOfUnit_smul_eq {R K V : Type*} [CommRing R] [CommRing K] [IsDomain K]
    [Infinite K] [Algebra R K] [AddCommGroup V] [Module K V] [Module.IsTorsionFree K V]
    {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ} {Q : R[X]} {u : Rˣ} (hQ : Q.coeff 0 = u) (hr : r ∈ s)
    (h_rel : ∀ U : K, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t, algebraMap R K (PowerSeries.coeff r
      (PowerSeries.invOfUnit (Q : R⟦X⟧) u * PowerSeries.X ^ i)) • b i = a r := by
  -- Pass to `W = F ⊗ V` over the fraction field `F` of `K`, a vector space; as `V` is
  -- torsion-free, `V → W` is injective.
  let F := FractionRing K
  let ι := LocalizedModule.mkLinearMap (nonZeroDivisors K) V
  have hι : Function.Injective ι := fun x y hxy ↦ by
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors K) ι).mp hxy
    exact (smul_right_inj (nonZeroDivisors.coe_ne_zero c)).mp hc
  refine hι (Module.eval_apply_injective F (LinearMap.ext fun f ↦ ?_))
  -- Test with a linear form `f` on `W`: the relation becomes an identity of polynomials over `F`,
  -- since it holds at the infinitely many points of `K`.
  let g : V →ₗ[K] F := (f.restrictScalars K).comp ι
  have hg (k : K) (v : V) : g (k • v) = algebraMap K F k * g v := by
    simp [g, Algebra.smul_def]
  have h_poly : (∑ i ∈ t, g (b i) • X ^ i : F[X]) =
      Q.map (algebraMap R F) * ∑ i ∈ s, g (a i) • X ^ i := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (IsFractionRing.injective K F) fun U ↦ ?_)
    have h := congrArg g (h_rel U)
    simp only [map_sum, hg, map_pow] at h
    simpa [Polynomial.eval_finsetSum, mul_comm, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply] using h
  -- Multiply by the inverse of `Q` as a power series and read the coefficient of `X ^ r`.
  set Q' := PowerSeries.invOfUnit (Q : R⟦X⟧) u
  have h_inv : PowerSeries.map (algebraMap R F) Q' *
      PowerSeries.map (algebraMap R F) (Q : R⟦X⟧) = 1 := by
    rw [← map_mul, PowerSeries.invOfUnit_mul (Q : R⟦X⟧) u (by simpa using hQ), map_one]
  have h_eq : ∑ i ∈ t, algebraMap R F (PowerSeries.coeff r (Q' * PowerSeries.X ^ i)) * g (b i) =
      g (a r) :=
    calc _ = PowerSeries.coeff r (PowerSeries.map (algebraMap R F) Q' *
          coeToPowerSeries.ringHom (∑ i ∈ t, g (b i) • X ^ i : F[X])) := by
          simp [mul_sum, mul_comm (g _), ← PowerSeries.coeff_map]
      _ = PowerSeries.coeff r (PowerSeries.map (algebraMap R F) Q' *
          coeToPowerSeries.ringHom (Q.map (algebraMap R F) * ∑ i ∈ s, g (a i) • X ^ i)) := by
          rw [h_poly]
      _ = g (a r) := by simp [← mul_assoc, h_inv, hr]
  change g _ = g _
  simpa [map_sum, hg, ← IsScalarTower.algebraMap_apply] using h_eq

end TauCeti

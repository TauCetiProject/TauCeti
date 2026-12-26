/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Descent of the coefficients of a differential equation

Let `L / k` be an extension of fields and let `f` be a power series with coefficients in `k`. If
`f` satisfies a linear differential equation with coefficients in `L[X]`, then it satisfies one
with coefficients in `k[X]`, of the same order and with the same bounds for the degrees of the
coefficients (`PowerSeries.exists_equation_of_equation_map`): apply a `k`-linear functional on `L`
to all the coefficients. Hence `f` is D-finite over `k` if and only if it is D-finite over `L`
(`PowerSeries.isDFinite_map_algebraMap_iff`).

It matters that the coefficients of `f` lie in `k`. The series `exp(√2 X)` satisfies an equation of
order one over `ℚ(√2)`, but none over `ℚ`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4, pp. 635–636.
-/

public section

open Polynomial

namespace PowerSeries

section Equation

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- Apply a linear functional to each coefficient of a polynomial. -/
private noncomputable def mapFunctional (l : L →ₗ[k] k) (P : L[X]) : k[X] :=
  AddMonoidAlgebra.ofCoeff (P.coeff.mapRange l l.map_zero)

private theorem coeff_mapFunctional (l : L →ₗ[k] k) (P : L[X]) (j : ℕ) :
    (mapFunctional l P).coeff j = l (P.coeff j) := by
  rw [mapFunctional, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply]

/-- Applying a linear functional to the coefficients commutes with multiplication by series over
the smaller field. -/
private theorem coeff_mapFunctional_smul (l : L →ₗ[k] k) (P : L[X]) (g : k⟦X⟧) (N : ℕ) :
    coeff N (mapFunctional l P • g) = l (coeff N (P • map (algebraMap k L) g)) := by
  simp only [Algebra.smul_def, algebraMap_apply', coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  simp only [coeff_map, Polynomial.coeff_coe, coeff_mapFunctional, Algebra.algebraMap_self_apply]
  rw [mul_comm (P.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Coefficient descent.** If a power series over `k` satisfies a linear differential equation of
order `n` with polynomial coefficients over an extension `L` that is projective over `k`, for
instance an extension of fields, then it satisfies an equation of the same order over `k`, whose
coefficients have at most the same degrees. -/
theorem exists_equation_of_equation_map [Module.Projective k L] {f : k⟦X⟧} {n : ℕ}
    {p : Fin (n + 1) → L[X]} (hp : p (Fin.last n) ≠ 0)
    (hpf : ∑ i, p i • (d⁄dX)^[i] (map (algebraMap k L) f) = 0) :
    ∃ q : Fin (n + 1) → k[X], q (Fin.last n) ≠ 0 ∧ (∀ i, (q i).degree ≤ (p i).degree) ∧
      ∑ i, q i • (d⁄dX)^[i] f = 0 := by
  -- Choose a functional that does not kill the leading coefficient of `pₙ`.
  obtain ⟨l, hl⟩ :=
    Module.Projective.exists_dual_ne_zero k (Polynomial.leadingCoeff_ne_zero.2 hp)
  refine ⟨fun i ↦ mapFunctional l (p i), fun h ↦ hl ?_, fun i ↦ ?_, ?_⟩
  · simpa [coeff_mapFunctional] using congrArg (fun P : k[X] ↦ P.coeff (p (Fin.last n)).natDegree) h
  · refine Polynomial.degree_le_iff_coeff_zero _ _ |>.2 fun m hm ↦ ?_
    rw [coeff_mapFunctional, Polynomial.coeff_eq_zero_of_degree_lt hm, map_zero]
  · ext N
    have hiter (i : ℕ) : (d⁄dX)^[i] (map (algebraMap k L) f) =
        map (algebraMap k L) ((d⁄dX)^[i] f) :=
      ((Function.Semiconj.iterate_right (f := map (algebraMap k L)) (ga := d⁄dX) (gb := d⁄dX)
        (fun g ↦ (derivative_map g _).symm) i) f).symm
    simp only [hiter] at hpf
    simp only [map_sum, coeff_mapFunctional_smul, map_zero]
    rw [← map_sum, ← map_sum, hpf, map_zero, map_zero]

end Equation

/-- A power series over `k` is D-finite over an extension field `L` of `k` if and only if it is
D-finite over `k`. -/
@[simp]
theorem isDFinite_map_algebraMap_iff {k L : Type*} [Field k] [Field L] [Algebra k L] {f : k⟦X⟧} :
    IsDFinite L (map (algebraMap k L) f) ↔ IsDFinite k f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (algebraMap k L) _ fun _ ↦ rfl⟩
  obtain ⟨n, p, hp, hpf⟩ := isDFinite_def.1 h
  obtain ⟨q, hq, -, hqf⟩ := exists_equation_of_equation_map hp hpf
  exact isDFinite_def.2 ⟨n, q, hq, hqf⟩

end PowerSeries

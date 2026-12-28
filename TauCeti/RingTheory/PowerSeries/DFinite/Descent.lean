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
order one over `ℚ(√2)`, but none of order one over `ℚ`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4, pp. 635–636.
-/

public section

open Polynomial

namespace PowerSeries

section Equation

variable {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]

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
  refine ⟨fun i ↦ AddMonoidAlgebra.map (l : L →+ k) (p i), fun h ↦ hl ?_, fun i ↦ ?_, ?_⟩
  · simpa using congrArg (fun P : k[X] ↦ P.coeff (p (Fin.last n)).natDegree) h
  · refine Polynomial.degree_le_iff_coeff_zero _ _ |>.2 fun m hm ↦ ?_
    simp [Polynomial.coeff_eq_zero_of_degree_lt hm]
  · ext N
    simp only [iterate_derivative_map] at hpf
    simp only [map_sum, coeff_addMonoidAlgebraMap_smul, map_zero]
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

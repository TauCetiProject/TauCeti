/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan
import TauCeti.RingTheory.Algebraic.LinearIndependent
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra

/-!
# Algebraic power series are D-finite

Let `R` be a commutative ring and `K` a commutative domain that is an `R`-algebra. A series
`f ∈ K⟦X⟧` is algebraic over `R[X]` if `P(X, f) = 0` for a nonzero `P ∈ R[X][Y]`. Such a series
satisfies a linear differential equation `∑ i ≤ n, cᵢ f⁽ⁱ⁾ = 0` with `cᵢ ∈ R[X]`, `cₙ ≠ 0` and
order `n` at most the degree of `P` in `Y` (`PowerSeries.exists_equation_le_natDegree`). In
particular, over a field `k`, every series algebraic over `k[X]` is D-finite over `k`
(`PowerSeries.isDFinite_of_isAlgebraic`).

The proof follows Stanley. If some `p` with `1 ≤ p ≤ deg P` vanishes in `R`, then `f⁽ᵖ⁾ = 0`.
Otherwise take `Q` of least degree with `Q(X, f) = 0`; its derivative `Q_Y` in `Y` is nonzero of
smaller degree, so `Q_Y(X, f) ≠ 0`. Differentiating `Q(X, f) = 0` gives
`Q_Y(X, f) f′ ∈ R[X][f]` (`PowerSeries.derivative_aeval_polynomial`), and since `Q_Y(X, f)` is a
nonzero algebraic element of `R[X][f]`, a nonzero `r ∈ R[X]` has `r f′ ∈ R[X][f]`
(`PowerSeries.exists_smul_derivative_mem_adjoin`). Then `R[X][f]` is stable under `r • d⁄dX`, so
every derivative of `f` has a nonzero multiple in `R[X][f]`
(`PowerSeries.exists_smul_iterate_derivative_mem_adjoin`), hence in the span of
`1, f, …, f^(d-1)`, `d = deg P` (`TauCeti.adjoin_singleton_le_saturation_span_pow`); `d + 1` such
derivatives are linearly dependent over `R[X]`.

## Main results

* `PowerSeries.exists_equation_le_natDegree`: a root `f` of a nonzero `P ∈ R[X][Y]` satisfies an
  equation of order at most the degree of `P` in `Y`.
* `PowerSeries.isDFinite_of_isAlgebraic`: algebraic series are D-finite.

The proof is adapted from B. Braams, `lean-COMB`, file `COMB/DFinite/Algebraic.lean`
(<https://github.com/bjbraams/lean-COMB>), there in characteristic zero over a field.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2024,
  Theorem 6.4.6, p. 205, and the Note on p. 206.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note B.12, p. 749.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 2.14, p. 60.
-/

public section

open Polynomial

namespace PowerSeries

section Domain

variable {R K : Type*} [CommRing R] [CommRing K] [IsDomain K] [Algebra R K]

/-- **The order of an algebraic series.** If `R` is a commutative ring, `K` a domain that is an
`R`-algebra, and `f ∈ K⟦X⟧` is a root of a nonzero `P ∈ R[X][Y]`, then `f` satisfies a linear
differential equation `∑ i ≤ n, cᵢ f⁽ⁱ⁾ = 0` with `cᵢ ∈ R[X]`, `cₙ ≠ 0` and `n` at most the degree
of `P` in `Y`. No hypothesis on the characteristic is needed. -/
theorem exists_equation_le_natDegree {f : K⟦X⟧} {P : R[X][X]} (hP : P ≠ 0)
    (hPf : Polynomial.aeval f P = 0) :
    ∃ n ≤ P.natDegree, ∃ c : Fin (n + 1) → R[X], c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] f = 0 := by
  classical
  -- If `R → K` is not injective, a nonzero constant in its kernel kills `f`.
  by_cases hinj : Function.Injective (algebraMap R K)
  swap
  · obtain ⟨a, ha, ha0⟩ : ∃ a, algebraMap R K a = 0 ∧ a ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using hinj
    refine ⟨0, Nat.zero_le _, fun _ ↦ Polynomial.C a, by simpa using ha0, ?_⟩
    simp [Algebra.smul_def, algebraMap_apply', ha]
  have : IsDomain R := hinj.isDomain (algebraMap R K)
  -- If some `p` with `1 ≤ p ≤ deg P` vanishes in `R`, then `f⁽ᵖ⁾ = 0`.
  by_cases hchar : ∃ p : ℕ, p ≠ 0 ∧ p ≤ P.natDegree ∧ (p : R) = 0
  · obtain ⟨p, hp0, hpd, hp⟩ := hchar
    obtain ⟨c, hc, h⟩ := exists_equation_of_natCast_eq_zero hp0 hp f
    exact ⟨p, hpd, c, hc, h⟩
  simp only [not_exists, not_and] at hchar
  obtain ⟨r, hr, hrf⟩ := exists_smul_derivative_mem_adjoin hP hPf hinj hchar
  -- Every derivative of `f` has a nonzero multiple in `R[X][f]`, hence in the span `N`.
  set N := Submodule.span R[X] (Set.range fun i : Fin P.natDegree ↦ f ^ (i : ℕ))
  have hAN := TauCeti.adjoin_singleton_le_saturation_span_pow hPf
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hP))
  have hder (m : ℕ) : ∃ s : R[X], s ≠ 0 ∧ s • (d⁄dX)^[m] f ∈ N := by
    obtain ⟨s, hs, h⟩ := exists_smul_iterate_derivative_mem_adjoin hr hrf m
    obtain ⟨t, ht, h'⟩ := Submodule.mem_saturation_iff.mp (hAN h)
    exact ⟨t * s, mul_ne_zero (nonZeroDivisors.ne_zero ht) hs, by rwa [mul_smul]⟩
  -- The first `d + 1` derivatives, times a common factor, lie in a span of `d` series.
  set s := Finset.univ.image fun i : Fin P.natDegree ↦ f ^ (i : ℕ)
  have hsN : Submodule.span R[X] (s : Set K⟦X⟧) = N := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hcard : s.card ≤ P.natDegree := Finset.card_image_le.trans (by simp)
  obtain ⟨c, hc, hcN⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem N
    (Finset.range (s.card + 1)) fun m _ ↦ hder m
  obtain ⟨n, hn, p, hp, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span s
    (v := fun i ↦ (d⁄dX)^[i] f) hc fun i hi ↦
      hsN ▸ hcN i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact ⟨n, hn.trans hcard, p, hp, hsum⟩

end Domain

variable {k K : Type*} [Field k] [CommRing K] [IsDomain K] [Algebra k K]

/-- **Algebraic series are D-finite.** Over a field `k`, every series `f` over a domain `K` that
is a `k`-algebra with `P(X, f) = 0` for a nonzero `P ∈ k[X][Y]` is D-finite over `k`, in every
characteristic. -/
theorem isDFinite_of_isAlgebraic {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) : IsDFinite k f := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨n, -, c, hc, h⟩ := exists_equation_le_natDegree hP hPf
  exact isDFinite_def.mpr ⟨n, c, hc, h⟩

end PowerSeries

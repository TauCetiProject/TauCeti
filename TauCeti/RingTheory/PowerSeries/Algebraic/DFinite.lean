/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
public import TauCeti.RingTheory.PowerSeries.Algebraic.Degree
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
public import TauCeti.RingTheory.PowerSeries.Rational
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Data.Fin.LastNeZero
import TauCeti.LinearAlgebra.LinearIndependent.FiniteSpan
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.PowerSeries.Basic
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

If the coefficient map has a nonzero kernel, a constant kills the series. Otherwise the proof
follows Stanley. If some `p` with `1 ≤ p ≤ deg P` vanishes in `R`, then `f⁽ᵖ⁾ = 0`.
Otherwise take `Q` of least degree with `Q(X, f) = 0`; its derivative `Q_Y` in `Y` is nonzero of
smaller degree, so `Q_Y(X, f) ≠ 0`. Differentiating `Q(X, f) = 0` gives
`Q_Y(X, f) f′ ∈ R[X][f]` (`PowerSeries.derivative_aeval_polynomial`), and since `Q_Y(X, f)` is a
nonzero algebraic element of `R[X][f]`, a nonzero `r ∈ R[X]` has `r f′ ∈ R[X][f]`
(`PowerSeries.exists_smul_derivative_mem_adjoin`). Then `R[X][f]` is stable under `r • d⁄dX`, so
every derivative of `f` has a nonzero multiple in `R[X][f]`
(`PowerSeries.exists_smul_iterate_derivative_mem_adjoin`), hence in the span of
`1, f, …, f^(d-1)`, `d = deg P` (`Submodule.adjoin_le_saturation_span_range_natDegree`).
Any `d + 1` such derivatives are linearly dependent over `R[X]`.

Allowing a polynomial right side lowers the order by one
(`PowerSeries.exists_inhomogeneous_equation_lt_algDegree`): the series `1, f, f', …, f⁽ᵈ⁻¹⁾` all lie
in the field `K(X)(f)`, whose dimension over `K(X)` is the degree `d` of `f`, so they are linearly
dependent. For instance the Catalan series `C` satisfies `X (1 − 4X) C' + (1 − 2X) C = 1`.

## Main results

* `PowerSeries.exists_smul_iterate_derivative_mem_span_pow`: for a root with regular `P_Y(X, f)`,
  every derivative has a nonzero polynomial multiple in the span of the powers below the degree.
* `PowerSeries.IsRational.isDFinite`: rational series are D-finite.
* `PowerSeries.exists_equation_le_natDegree`: a root `f` of a nonzero `P ∈ R[X][Y]` satisfies an
  equation of order at most the degree of `P` in `Y`.
* `PowerSeries.isDFinite_of_isAlgebraic`: algebraic series are D-finite.
* `PowerSeries.exists_inhomogeneous_equation_lt_algDegree`,
  `PowerSeries.exists_inhomogeneous_equation_lt_natDegree`: over every field, an algebraic series of
  degree `d` satisfies an equation with polynomial right side of order less than `d`.

The proof is adapted from B. Braams, `lean-COMB`, file `COMB/DFinite/Algebraic.lean`
(<https://github.com/bjbraams/lean-COMB>), there in characteristic zero over a field.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2024,
  Theorem 6.4.6, p. 205, and the Note on p. 206.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Note B.12, p. 749.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 2.14, p. 60.

The inhomogeneous bound is adapted from C. Defant's formalization in
AxiomMath/EnumerativeCombinatorics (<https://github.com/AxiomMath/EnumerativeCombinatorics>,
Apache-2.0, commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa),
`EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean`.
-/

public section

open Polynomial

namespace PowerSeries

section Domain

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- If `P(X, f) = 0` and `P_Y(X, f)` is a nonzerodivisor, then every derivative of `f` has a nonzero
`R[X]`-multiple in the `R[X]`-span of `1, f, …, f ^ (d - 1)`, where `d` is the degree of `P` in
`Y`. A nonzero scalar in `R[X]` can act as zero when `R → K` is not injective. -/
theorem exists_smul_iterate_derivative_mem_span_pow [IsDomain R] {f : K⟦X⟧} {P : R[X][X]}
    (hPf : Polynomial.aeval f P = 0)
    (hP' : Polynomial.aeval f (Polynomial.derivative P) ∈ nonZeroDivisors K⟦X⟧)
    (m : ℕ) :
    ∃ r : R[X], r ≠ 0 ∧ r • (d⁄dX)^[m] f ∈
      Submodule.span R[X] (Set.range fun i : Fin P.natDegree ↦ f ^ (i : ℕ)) := by
  cases subsingleton_or_nontrivial K
  · exact ⟨1, one_ne_zero, by rw [Subsingleton.elim (1 • _) 0]; exact zero_mem _⟩
  have hP : P ≠ 0 := by
    rintro rfl
    simpa using nonZeroDivisors.ne_zero hP'
  have hAN := Submodule.adjoin_le_saturation_span_range_natDegree hPf
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hP))
  obtain ⟨r, hr, hrf⟩ := exists_smul_derivative_mem_adjoin hPf hP'
  obtain ⟨s, hs, h⟩ := exists_smul_iterate_derivative_mem_adjoin hr hrf m
  simpa only [Submodule.mem_saturation_iff, mem_nonZeroDivisors_iff_ne_zero] using
    Submodule.mem_saturation_of_smul_mem (dvd_refl s) (mem_nonZeroDivisors_of_ne_zero hs) (hAN h)

variable [IsDomain K]

/-- **The order of an algebraic series.** If `R` is a commutative ring, `K` a domain that is an
`R`-algebra, and `f ∈ K⟦X⟧` is a root of a nonzero `P ∈ R[X][Y]`, then `f` satisfies a linear
differential equation `∑ i ≤ n, cᵢ f⁽ⁱ⁾ = 0` with `cᵢ ∈ R[X]`, `cₙ ≠ 0` and `n` at most the degree
of `P` in `Y`. If `R → K` is not injective, a nonzero constant in the kernel gives a trivial
equation of order zero. -/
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
  have hinjX : Function.Injective (algebraMap R[X] K⟦X⟧) := fun p q h ↦ by
    rw [algebraMap_apply', algebraMap_apply'] at h
    exact Polynomial.coe_injective R (map_injective _ hinj h)
  obtain ⟨P₀, hle, hP₀f, hP₀'⟩ := Polynomial.exists_aeval_eq_zero_and_aeval_derivative_ne_zero
    hP hPf ((injective_iff_map_eq_zero _).mp hinjX) (fun n hn hle ↦ by
      apply isRegular_natCast.mp
      apply IsRegular.of_ne_zero
      rw [← map_natCast Polynomial.C]
      exact Polynomial.C_ne_zero.mpr (hchar n hn hle))
  -- Nonzero multiples of all derivatives lie in the span of the `d` powers `f ^ i`, `i < d`.
  let s : Finset K⟦X⟧ := Finset.univ.image fun i : Fin P₀.natDegree ↦ f ^ (i : ℕ)
  have hs : (s : Set K⟦X⟧) = Set.range fun i : Fin P₀.natDegree ↦ f ^ (i : ℕ) := by simp [s]
  obtain ⟨a, ha, h⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
    (Submodule.span R[X] (s : Set K⟦X⟧)) (Finset.range (s.card + 1)) fun i _ ↦ by
      simpa [hs] using
        exists_smul_iterate_derivative_mem_span_pow hP₀f (mem_nonZeroDivisors_of_ne_zero hP₀') i
  obtain ⟨n, hn, c, hc, hsum⟩ := TauCeti.exists_sum_smul_eq_zero_of_smul_mem_span s ha
    fun i hi ↦ h i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hcard : s.card ≤ P₀.natDegree := Finset.card_image_le.trans (by simp)
  exact ⟨n, hn.trans (hcard.trans hle), c, hc, hsum⟩

end Domain

section

variable {k K : Type*} [Field k] [CommRing K] [IsDomain K] [Algebra k K]

/-- **Algebraic series are D-finite.** Over a field `k`, every series `f` over a domain `K` that
is a `k`-algebra with `P(X, f) = 0` for a nonzero `P ∈ k[X][Y]` is D-finite over `k`, in every
characteristic. -/
theorem isDFinite_of_isAlgebraic {f : K⟦X⟧} (hf : IsAlgebraic k[X] f) : IsDFinite k f := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨n, -, c, hc, h⟩ := exists_equation_le_natDegree hP hPf
  exact isDFinite_def.mpr ⟨n, c, hc, h⟩

end

variable {K : Type*} [Field K]

/-- **Inhomogeneous order bound for algebraic series** (Stanley, proof of Theorem 6.4.6): over every
field, an algebraic series `f` of degree `d` satisfies a linear differential equation with
coefficients in `K[X]`, nonzero leading coefficient, polynomial right side and order less than
`d`. -/
theorem exists_inhomogeneous_equation_lt_algDegree {f : K⟦X⟧} (hf : IsAlgebraic K[X] f) :
    ∃ n < algDegree f, ∃ (c : Fin (n + 1) → K[X]) (p : K[X]), c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] f = (p : K⟦X⟧) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (algDegree_pos_iff.mpr hf)
  -- The `m + 2` series `1, f, …, f⁽ᵐ⁾` lie in `K(X)(f)`, which has dimension `m + 1`.
  have hdep := not_linearIndependent_of_coe_mem_adjoin hf (ι := Fin (m + 2)) (by simp [hm])
    (v := Fin.cons 1 fun i : Fin (m + 1) ↦ (d⁄dX)^[i] f) <| by
      refine Fin.cases ?_ fun i ↦ ?_
      · simp
      · simpa using iterate_derivative_mem_adjoin hf i
  obtain ⟨g, hg, hne⟩ := Fintype.not_linearIndependent_iff.mp hdep
  simp only [Fin.sum_univ_succ (n := m + 1), Fin.cons_zero, Fin.cons_succ] at hg
  have hg0 : g 0 • (1 : K⟦X⟧) = (g 0 : K⟦X⟧) := by
    rw [Algebra.smul_def, mul_one, algebraMap_polynomial_powerSeries]
  rw [hg0] at hg
  -- A derivative occurs in the relation, since `1 ≠ 0`.
  have hc : (fun i : Fin (m + 1) ↦ g i.succ) ≠ 0 := fun h0 ↦ by
    have hsucc (i : Fin (m + 1)) : g i.succ = 0 := congrFun h0 i
    simp only [hsucc, zero_smul, Finset.sum_const_zero, add_zero, Polynomial.coe_eq_zero_iff] at hg
    obtain ⟨i, hi⟩ := hne
    exact hi (Fin.cases hg hsucc i)
  obtain ⟨n, c, hcn, hn, hsum⟩ := TauCeti.exists_last_ne_zero_of_ne_zero
    (P := fun N (c : Fin (N + 1) → K[X]) ↦
      N ≤ m ∧ ∑ i, c i • (d⁄dX)^[i] f = ((-g 0 : K[X]) : K⟦X⟧))
    (fun N c hlast ⟨_, h⟩ ↦ ⟨by omega, by simpa [Fin.sum_univ_castSucc, hlast] using h⟩)
    hc ⟨le_rfl, by rw [Polynomial.coe_neg]; exact eq_neg_of_add_eq_zero_right hg⟩
  exact ⟨n, by omega, c, -g 0, hcn, hsum⟩

/-- Over every field, if `P(X, f) = 0` for a nonzero `P` of degree `d` in `Y`, then `f` satisfies a
linear differential equation with coefficients in `K[X]`, nonzero leading coefficient, polynomial
right side and order less than `d`. -/
theorem exists_inhomogeneous_equation_lt_natDegree {f : K⟦X⟧} {P : K[X][X]} (hP : P ≠ 0)
    (hPf : Polynomial.aeval f P = 0) :
    ∃ n < P.natDegree, ∃ (c : Fin (n + 1) → K[X]) (p : K[X]), c (Fin.last n) ≠ 0 ∧
      ∑ i, c i • (d⁄dX)^[i] f = (p : K⟦X⟧) := by
  obtain ⟨n, hn, h⟩ := exists_inhomogeneous_equation_lt_algDegree ⟨P, hP, hPf⟩
  exact ⟨n, hn.trans_le (algDegree_le_natDegree hP hPf), h⟩

/-- Over every field, rational power series are D-finite. -/
theorem IsRational.isDFinite {f : K⟦X⟧} (hf : IsRational f) : IsDFinite K f :=
  isDFinite_of_isAlgebraic hf.isAlgebraic

end PowerSeries

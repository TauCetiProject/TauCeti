/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.Algebraic.DFinite
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.DFinite.Subalgebra
import TauCeti.RingTheory.PowerSeries.Eisenstein
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Substituting an algebraic series into a D-finite series

If `f` is a D-finite power series over a field `K` and `g` is an algebraic one with zero constant
coefficient, then the composite `f(g)` is D-finite (`PowerSeries.IsDFinite.subst`). For instance
`exp(X / (1 - X))` is D-finite. The inner series has to be algebraic, not merely D-finite: over
`ℂ`, substituting the D-finite series `1 - cos X` into `(1 - X)⁻¹` gives `1 / cos X`, which is not
D-finite.

The proof bounds the module of derivatives of `f(g)`. Let `f` satisfy an equation of order `n`, let
`P(X, g) = 0` with `P` of degree `d` in `Y`, and suppose that `g'` has a nonzero polynomial multiple
in `K[X][g]`, which holds for algebraic `g` in characteristic `0`. By the chain rule every
derivative of `f(g)` is a combination of the series `f⁽ʲ⁾(g)` with coefficients polynomial in
`g, g', g'', …`. Substituting `g` into the equation of `f` expresses all `f⁽ʲ⁾(g)`, up to polynomial
multiples, through those with `j < n`; its leading coefficient does not vanish at `g`, because a
nonzero series without constant term is transcendental over `K`. So every derivative of `f(g)` has a
nonzero `K[X]`-multiple in the span of the `d n` series `gⁱ f⁽ʲ⁾(g)`, `i < d`, `j < n`
(`PowerSeries.exists_smul_iterate_derivative_subst_mem_span`). In characteristic `p` every series is
D-finite.

## Main results

* `PowerSeries.exists_smul_iterate_derivative_subst_mem_span`: the derivatives of `f(g)` have
  nonzero polynomial multiples in the span of the `d n` series `gⁱ f⁽ʲ⁾(g)`. Here the equations of
  `f` and `g` may have coefficients in a smaller field `k`, and `K` need only be a domain.
* `PowerSeries.IsDFinite.subst`: `f(g)` is D-finite if `f` is D-finite and `g` is algebraic with
  zero constant coefficient, over every field.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  Theorem 6.4.10.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem B.2 and Appendix B.4.

The statement and the plan of the proof are ported from
`EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean` by Colin Defant, in
[AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
(Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: declarations
`iterate_derivative_subst_mem_span`, `finiteDimensional_span_subst` and `IsDFinite.subst`. There
finiteness is that of vector spaces over the subfield `K(X)(g)` of `K⸨X⸩`; here it is that of
`K[X]`-modules, up to nonzero polynomial multiples.
-/

public section

open Polynomial
open scoped LaurentSeries nonZeroDivisors RatFunc

namespace PowerSeries

section Algebra

variable {k K : Type*} [Field k] [CommRing K] [Algebra k K]

/-- For a subalgebra `A` of `K⟦X⟧`, the series with a nonzero `k[X]`-multiple in an `A`-submodule
are stable under multiplication by `A`. -/
private theorem mul_mem_saturation {A : Subalgebra k[X] K⟦X⟧} {N : Submodule A K⟦X⟧} {a y : K⟦X⟧}
    (ha : a ∈ A) (hy : y ∈ Submodule.saturation k[X]⁰ (N.restrictScalars k[X])) :
    a * y ∈ Submodule.saturation k[X]⁰ (N.restrictScalars k[X]) :=
  Submodule.map_mem_saturation_of_dvd (LinearMap.mulLeft k[X] a)
    (fun _ hx ↦ N.smul_mem ⟨a, ha⟩ hx) (fun r hr ↦ ⟨r, hr, dvd_rfl⟩) hy

/-- Let `A = k[X][g]`, and let `N` be the `A`-span of a family of series. If some nonzero
`k[X]`-multiple of `g'` lies in `A`, and the derivatives of the generators of `N` have nonzero
`k[X]`-multiples in `N`, then the derivative of every element of `N` has one. -/
private theorem derivative_mem_saturation_span_adjoin {ι : Type*} {g : K⟦X⟧} {v : ι → K⟦X⟧}
    {c : k[X]} (hc : c ≠ 0) (hcg : c • d⁄dX g ∈ Algebra.adjoin k[X] {g})
    (hv : ∀ i, d⁄dX (v i) ∈ Submodule.saturation k[X]⁰
      ((Submodule.span (Algebra.adjoin k[X] {g}) (Set.range v)).restrictScalars k[X]))
    (y : K⟦X⟧) (hy : y ∈ Submodule.span (Algebra.adjoin k[X] {g}) (Set.range v)) :
    d⁄dX y ∈ Submodule.saturation k[X]⁰
      ((Submodule.span (Algebra.adjoin k[X] {g}) (Set.range v)).restrictScalars k[X]) := by
  set A := Algebra.adjoin k[X] {g}
  set N := Submodule.span A (Set.range v)
  set T := Submodule.saturation k[X]⁰ (N.restrictScalars k[X])
  -- `A` is stable under `c • d⁄dX`, by the Leibniz rule.
  have hA {a : K⟦X⟧} (ha : a ∈ A) : c • d⁄dX a ∈ A := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => rwa [Set.mem_singleton_iff.mp ha]
    | algebraMap q =>
      rw [derivative_algebraMap_polynomial]
      exact A.smul_mem (A.algebraMap_mem _) c
    | add a b _ _ ha hb => rw [map_add, smul_add]; exact A.add_mem ha hb
    | mul a b ha hb ha' hb' =>
      rw [Derivation.leibniz, smul_add, smul_eq_mul, smul_eq_mul, ← mul_smul_comm, ← mul_smul_comm]
      exact A.add_mem (A.mul_mem ha hb') (A.mul_mem hb ha')
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hv i
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact T.add_mem hy hz
  | smul a y hy hy' =>
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y]
    refine T.add_mem (mul_mem_saturation a.property hy') (Submodule.mem_saturation_iff.mpr
      ⟨c, mem_nonZeroDivisors_of_ne_zero hc, ?_⟩)
    rw [← smul_mul_assoc]
    exact N.smul_mem ⟨_, hA a.property⟩ hy

variable [IsDomain K]

/-- If `f` satisfies an equation of order `n` over `k[X]`, and `g ≠ 0` is algebraic over `k[X]` with
zero constant coefficient, then every `f⁽ʲ⁾(g)` has a nonzero `k[X]`-multiple in the
`k[X][g]`-span of the series `f⁽ⁱ⁾(g)`, `i < n`. -/
private theorem subst_iterate_derivative_mem_saturation {f g : K⟦X⟧} {n : ℕ}
    {p : Fin (n + 1) → k[X]} (hp : p (Fin.last n) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    (hg : IsAlgebraic k[X] g) (hg₀ : constantCoeff g = 0) (hg0 : g ≠ 0) (j : ℕ) :
    ((d⁄dX)^[j] f).subst g ∈ Submodule.saturation k[X]⁰
      ((Submodule.span (Algebra.adjoin k[X] {g})
        (Set.range fun i : Fin n ↦ ((d⁄dX)^[i] f).subst g)).restrictScalars k[X]) := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg₀
  set A := Algebra.adjoin k[X] {g}
  set N := Submodule.span A (Set.range fun i : Fin n ↦ ((d⁄dX)^[i] f).subst g)
  have haeval (q : k[X]) : Polynomial.aeval g q ∈ A := by
    rw [← Polynomial.aeval_map_algebraMap k[X]]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  -- Substituting `g` maps the `k[X]`-span of the `f⁽ⁱ⁾` into `N`.
  have hsub {y : K⟦X⟧} (hy : y ∈ Submodule.span k[X] (Set.range fun i : Fin n ↦ (d⁄dX)^[i] f)) :
      y.subst g ∈ N := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [subst_add hs]; exact N.add_mem hy hz
    | smul q y _ hy => rw [subst_polynomial_smul hs]; exact N.smul_mem ⟨_, haeval q⟩ hy
  obtain ⟨a, ha0, ha⟩ := exists_smul_iterate_derivative_mem_span hp hpf j
  -- `a(g)` is a nonzero element of `k[X][g]`, so it divides a nonzero polynomial there.
  have hag : Polynomial.aeval g a ≠ 0 := by
    rw [← Polynomial.aeval_map_algebraMap K]
    exact fun h ↦ transcendental_of_constantCoeff_eq_zero hg₀ hg0
      ⟨_, (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr ha0, h⟩
  have hle : A ≤ Subalgebra.algebraicClosure k[X] K⟦X⟧ :=
    Algebra.adjoin_singleton_le hg
  obtain ⟨t, ht, r, hr, htr⟩ := IsAlgebraic.exists_ne_zero_eq_adjoin_mul (hle (haeval a))
    (mem_nonZeroDivisors_of_ne_zero hag)
  have htA : t ∈ A := Algebra.adjoin_singleton_le (haeval a) ht
  refine Submodule.mem_saturation_iff.mpr ⟨r, mem_nonZeroDivisors_of_ne_zero hr, ?_⟩
  rw [Algebra.smul_def, ← htr, mul_comm _ t, mul_assoc, ← subst_polynomial_smul hs]
  exact N.smul_mem ⟨t, htA⟩ (hsub ha)

/-- **The derivatives of a composite.** Let `f` satisfy an equation of order `n` over `k[X]`, let
`g ≠ 0` have zero constant coefficient and be a root of a nonzero polynomial `P` over `k[X]`, and
let some nonzero `k[X]`-multiple of `g'` lie in `k[X][g]`. Then every derivative of `f(g)` has a
nonzero `k[X]`-multiple in the `k[X]`-span of the series `gⁱ f⁽ʲ⁾(g)` with `i < P.natDegree` and
`j < n`. -/
theorem exists_smul_iterate_derivative_subst_mem_span {f g : K⟦X⟧} {n : ℕ}
    {p : Fin (n + 1) → k[X]} (hp : p (Fin.last n) ≠ 0) (hpf : ∑ i, p i • (d⁄dX)^[i] f = 0)
    {P : k[X][X]} (hP : P ≠ 0) (hPg : Polynomial.aeval g P = 0) {c : k[X]} (hc : c ≠ 0)
    (hcg : c • d⁄dX g ∈ Algebra.adjoin k[X] {g}) (hg₀ : constantCoeff g = 0) (hg0 : g ≠ 0)
    (m : ℕ) :
    ∃ r : k[X], r ≠ 0 ∧ r • (d⁄dX)^[m] (f.subst g) ∈ Submodule.span k[X]
      (Set.range fun ij : Fin P.natDegree × Fin n ↦
        g ^ (ij.1 : ℕ) * ((d⁄dX)^[ij.2] f).subst g) := by
  -- Every `f⁽ʲ⁾(g)` has a nonzero multiple in the `k[X][g]`-span `N` of those with `j < n`.
  have hT := subst_iterate_derivative_mem_saturation hp hpf ⟨P, hP, hPg⟩ hg₀ hg0
  -- By the chain rule, so does every derivative of an element of `N`.
  have hN := derivative_mem_saturation_span_adjoin
    (v := fun i : Fin n ↦ ((d⁄dX)^[i] f).subst g) hc hcg fun i ↦ by
      refine Submodule.mem_saturation_of_smul_mem dvd_rfl (mem_nonZeroDivisors_of_ne_zero hc) ?_
      rw [derivative_subst (.of_constantCoeff_zero' hg₀), ← Function.iterate_succ_apply' (d⁄dX),
        mul_comm, ← smul_mul_assoc]
      exact mul_mem_saturation hcg (hT _)
  -- Finally, `N` lies in the saturation of the span of the products `gⁱ f⁽ʲ⁾(g)`.
  have hNS := Submodule.span_adjoin_le_saturation_span_range_natDegree
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hP)) hPg
    fun i : Fin n ↦ ((d⁄dX)^[i] f).subst g
  obtain ⟨r, hr, hrm⟩ := Submodule.mem_saturation_iff.mp <|
    (Submodule.saturation k[X]⁰).closure_min hNS ((Submodule.saturation k[X]⁰).isClosed_closure _)
      (iterate_derivative_mem_saturation hN (hT 0) m)
  exact ⟨r, nonZeroDivisors.ne_zero hr, hrm⟩

end Algebra

/-- **Algebraic substitution** (Stanley, Theorem 6.4.10): over every field, if `f` is D-finite and
`g` is algebraic with zero constant coefficient, then `f(g)` is D-finite. -/
protected theorem IsDFinite.subst {K : Type*} [Field K] {f g : K⟦X⟧} (hf : IsDFinite K f)
    (hg : IsAlgebraic K[X] g) (hg₀ : constantCoeff g = 0) : IsDFinite K (f.subst g) := by
  classical
  obtain ⟨q, hq⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K q with hprime | rfl
  · have := Fact.mk hprime
    exact isDFinite_of_charP q _
  have := CharP.charP_to_charZero K
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [subst_zero_eq_C_constantCoeff]
    simpa [C_apply] using isDFinite_polynomial K (Polynomial.C (constantCoeff f))
  obtain ⟨n, p, hp, hpf⟩ := isDFinite_def.mp hf
  obtain ⟨P, hP, hPg⟩ := hg
  -- Some equation `Q` for `g` has `Q_Y(X, g) ≠ 0`, and so `g'` has a nonzero multiple in `K[X][g]`.
  have hgL : IsAlgebraic K[X] (g : K⸨X⸩) :=
    ⟨P, hP, by rw [← coe_aeval_polynomial_powerSeries, hPg, map_zero]⟩
  obtain ⟨Q, hQg, hQ'⟩ := exists_aeval_eq_zero_aeval_derivative_ne_zero_of_isAlgebraic
    ((IsFractionRing.isAlgebraic_iff K[X] K⟮X⟯ K⸨X⸩).mp hgL)
  obtain ⟨c, hc, hcg⟩ := exists_smul_derivative_mem_adjoin hQg hQ'
  refine isDFinite_iff_exists_smul_iterate_mem_span.mpr
    ⟨Finset.univ.image fun ij : Fin P.natDegree × Fin n ↦
      g ^ (ij.1 : ℕ) * ((d⁄dX)^[ij.2] f).subst g, fun m ↦ ?_⟩
  simpa using exists_smul_iterate_derivative_subst_mem_span hp hpf hP hPg hc hcg hg₀ hg0 m

end PowerSeries

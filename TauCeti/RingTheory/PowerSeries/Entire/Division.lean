/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.PowerSeries.Entire.Eval
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Div
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Inverse.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Division of entire power series by polynomials with invertible leading coefficient

Let `p` be a monic polynomial of degree `d` over a complete normed commutative ring `R`, and let
`∑ bₖ Xᵏ` be the inverse of its reverse `Xᵈ p(1/X)`, a power series with constant coefficient
`1`. For an entire series `f = ∑ aₙ Xⁿ`, the series

```text
q = ∑ₙ (∑ₖ a_{n+d+k} bₖ) Xⁿ
```

converges coefficientwise, is again entire, and satisfies `f = p * q + r` for a polynomial `r` of
degree less than `d`. The coefficients `bₖ` grow at most geometrically, which is what makes the
inner sums converge however fast the radius of `f` is tested
(`PowerSeries.norm_coeff_invOfUnit_coe_le`). When `f` is a polynomial, `q` and `r` are the
quotient and remainder of ordinary polynomial division. Over an ultrametric ring with `‖1‖ = 1`,
a monic polynomial is distinguished of its degree at every large radius, so the Weierstrass
division estimate makes `q` and `r` unique among divisions with entire quotient.
At every radius at which `p` is distinguished of its degree, the same estimate gives the norm
identity `‖f‖ = max (‖p‖ * ‖q‖) ‖r‖` for the Gauss norm, which bounds the quotient and the
remainder by the dividend.

Normalising a polynomial with invertible leading coefficient reduces division to the monic
case. The resulting entire quotient and polynomial remainder of smaller degree exist without
an ultrametric hypothesis and are unique over an ultrametric ring with `‖1‖ = 1`. The
coefficient norm need not be multiplicative, and the coefficient ring may have nilpotents.

This is the division of entire series by polynomials used in the Fredholm theory of compact
operators, whose Fredholm determinants are entire series.

## Main definitions

* `PowerSeries.divByMonic`: the quotient `q` above, given by the explicit coefficient formula.
* `PowerSeries.modByMonic`: the remainder `f - p * q`, truncated to a polynomial of degree less
  than `d`.
* `PowerSeries.IsEntire.mkAdjoinRoot`: over an ultrametric ring with `‖1‖ = 1`, reduction of entire
  series modulo `p`, as a surjective ring homomorphism to `AdjoinRoot p` whose kernel consists of
  the multiples of `p` by entire series.

## Main results

* `PowerSeries.hasSum_coeff_divByMonic`: for entire `f`, the coefficients of `q` are the sums
  `∑ₖ a_{n+d+k} bₖ`.
* `PowerSeries.IsEntire.divByMonic`: the quotient of an entire series is entire.
* `PowerSeries.IsEntire.modByMonic_add_divByMonic`: the division identity `r + p * q = f`.
* `PowerSeries.IsEntire.add_divByMonic` and `PowerSeries.IsEntire.smul_divByMonic`, with their
  `modByMonic` companions: on entire series, quotient and remainder are additive and
  `R`-linear.
* `PowerSeries.IsEntire.tendsto_coeff_divByMonic_trunc` and
  `PowerSeries.IsEntire.tendsto_coeff_modByMonic_trunc`: the quotients and remainders of the
  polynomial truncations converge coefficientwise.
* `PowerSeries.IsEntire.map_divByMonic` and `PowerSeries.IsEntire.map_modByMonic`: continuous
  coefficient homomorphisms commute with quotient and remainder.
* `PowerSeries.divByMonic_coe` and `PowerSeries.modByMonic_coe`: on polynomials, these are
  `Polynomial.divByMonic` and `Polynomial.modByMonic`.
* `PowerSeries.IsEntire.evalAt_eq_eval_modByMonic`: at a root of `p`, an entire series takes the
  value of its remainder.
* `PowerSeries.IsEntire.evalAt_eq_zero_iff`: the factor theorem; an entire series vanishes at
  `a` exactly when it is `X - a` times an entire series.
* `PowerSeries.IsEntire.exists_eq_X_sub_C_pow_mul`: if the Hasse derivatives of order less than
  `h` of an entire series vanish at `a`, then it is `(X - a)ʰ` times an entire series.
* `PowerSeries.IsEntire.evalAt_hasseDeriv_mul_of_forall_lt`: if the Hasse derivatives of order
  less than `k` of an entire series `f` vanish at `a`, then `(Δᵏ (f g))(a) = (Δᵏ f)(a) g(a)`.
* `PowerSeries.divByMonic_modByMonic_unique`: over an ultrametric ring with `‖1‖ = 1`, a division
  with entire quotient and remainder of degree less than `d` is this one.
* `PowerSeries.IsEntire.coe_mul_divByMonic_cancel_left`: over an ultrametric ring with
  `‖1‖ = 1`, dividing `p * q` by `p` returns `q` for entire `q`.
* `PowerSeries.IsEntire.modByMonic_coe_add_coe_mul`: over an ultrametric ring with `‖1‖ = 1`,
  the remainder of `g + p * q`, for a polynomial `g` and entire `q`, is `g %ₘ p`.
* `PowerSeries.IsEntire.modByMonic_eq_zero_iff`: over an ultrametric ring with `‖1‖ = 1`, the
  remainder vanishes exactly when `p` divides `f` with entire quotient.
* `PowerSeries.IsEntire.ker_mkAdjoinRoot`: reduction modulo `p` has kernel the ideal generated
  by `p`.
* `PowerSeries.IsEntire.isCoprime_polynomialHom_iff_isUnit_mkAdjoinRoot`: a monic `p` and an
  entire `F` are coprime among entire series exactly when `F` reduces to a unit of
  `AdjoinRoot p`.
* `TauCeti.PowerSeries.exists_entire_mul_add_eq`: division by a polynomial with invertible
  leading coefficient, with entire quotient and polynomial remainder of smaller degree.
* `TauCeti.PowerSeries.IsMulDistinguished.isEntire_of_isEntire_coe_mul`: over an ultrametric
  ring, a series restricted at `c` whose product with a Weierstrass polynomial at `c` is entire
  is itself entire.
* `TauCeti.PowerSeries.eq_and_eq_of_entire_mul_add_eq` and
  `TauCeti.PowerSeries.existsUnique_entire_mul_add_eq`: uniqueness over an ultrametric ring
  with `‖1‖ = 1`.
* `TauCeti.PowerSeries.IsMulDistinguished.gaussNorm_eq_max_of_entire_mul_add_eq` and
  `PowerSeries.IsEntire.gaussNorm_eq_max_divByMonic_modByMonic`: the norm identity
  `‖f‖ = max (‖p‖ * ‖q‖) ‖r‖` for the Gauss norm at every radius at which `p` is
  multiplicatively distinguished of its degree, with the quotient and remainder bounds
  `PowerSeries.IsEntire.gaussNorm_divByMonic_le` and `PowerSeries.IsEntire.gaussNorm_modByMonic_le`.
* `TauCeti.PowerSeries.eq_and_eq_map_of_entire_mul_add_eq`: bounded coefficient homomorphisms
  into a complete ultrametric ring with `‖1‖ = 1` carry entire division by a polynomial with
  invertible leading coefficient to the entire division by its image.
* `TauCeti.PowerSeries.eq_of_coe_mul_eq_coe_mul_of_isEntire`,
  `TauCeti.PowerSeries.coe_subring_dvd_iff`, and
  `TauCeti.PowerSeries.eq_of_coe_dvd_of_natDegree_le`: left cancellation of polynomials with
  invertible leading coefficient against entire series, equivalence of polynomial divisibility with
  divisibility in entire series, and equality of polynomials of bounded degree agreeing at a
  left-regular coefficient.

## References

* R. F. Coleman, *p-adic Banach spaces and families of modular forms*, Invent. Math. 127 (1997),
  Appendix A3.
-/

public section

namespace PowerSeries

open Filter Finset
open scoped Topology

section TopologicalRing

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- The quotient of a power series `f` on division by a monic polynomial `p` of degree `d`: its
coefficient in degree `n` is `∑ₖ a_{n+d+k} bₖ`, where `aₘ` are the coefficients of `f` and `bₖ`
those of the inverse of the reverse of `p`. For entire `f` these sums converge
(`PowerSeries.hasSum_coeff_divByMonic`) and give the quotient of a division with polynomial
remainder (`PowerSeries.IsEntire.modByMonic_add_divByMonic`). Otherwise the value is not
meaningful. -/
noncomputable def divByMonic (f : R⟦X⟧) (p : Polynomial R) : R⟦X⟧ :=
  mk fun n ↦ ∑' k, coeff (n + p.natDegree + k) f * coeff k (invOfUnit (p.reverse : R⟦X⟧) 1)

/-- The remainder of a power series `f` on division by a monic polynomial `p`: the polynomial of
degree less than `natDegree p` given by the coefficients of `f - p * f.divByMonic p` in those
degrees. For entire `f`, `f - p * f.divByMonic p` is this polynomial
(`PowerSeries.IsEntire.modByMonic_add_divByMonic`). -/
noncomputable def modByMonic (f : R⟦X⟧) (p : Polynomial R) : Polynomial R :=
  trunc p.natDegree (f - (p : R⟦X⟧) * f.divByMonic p)

variable {p : Polynomial R}

/-- The coefficients of `f.divByMonic p`, as the defining sums. -/
theorem coeff_divByMonic (f : R⟦X⟧) (p : Polynomial R) (n : ℕ) :
    coeff n (f.divByMonic p) =
      ∑' k, coeff (n + p.natDegree + k) f * coeff k (invOfUnit (p.reverse : R⟦X⟧) 1) := by
  rw [divByMonic, coeff_mk]

/-- The coefficients of `f.modByMonic p` are those of `f - p * f.divByMonic p` in degrees less
than `natDegree p`. -/
theorem coeff_modByMonic (f : R⟦X⟧) (p : Polynomial R) (n : ℕ) :
    (f.modByMonic p).coeff n =
      if n < p.natDegree then coeff n (f - (p : R⟦X⟧) * f.divByMonic p) else 0 := by
  rw [modByMonic, coeff_trunc]

/-- The remainder has degree less than the divisor. -/
theorem degree_modByMonic_lt (f : R⟦X⟧) (hp : p ≠ 0) : (f.modByMonic p).degree < p.degree := by
  rw [Polynomial.degree_eq_natDegree hp]
  exact degree_trunc_lt _ _

/-- Division by the polynomial `1` returns the series itself. -/
@[simp]
theorem divByMonic_one (f : R⟦X⟧) : f.divByMonic 1 = f := by
  have hinv : invOfUnit (1 : R⟦X⟧) 1 = 1 := by simpa using mul_invOfUnit (1 : R⟦X⟧) 1 (by simp)
  ext n
  rw [coeff_divByMonic, Polynomial.natDegree_one, ← Polynomial.C_1, Polynomial.reverse_C,
    Polynomial.C_1, Polynomial.coe_one,
    hinv, tsum_eq_single 0 fun k hk ↦ by simp [coeff_one, hk]]
  simp

/-- Division by the polynomial `1` leaves no remainder. -/
@[simp]
theorem modByMonic_one (f : R⟦X⟧) : f.modByMonic 1 = 0 := by
  ext n
  simp [coeff_modByMonic]

/-- The quotient of `0` is `0`. -/
@[simp]
theorem zero_divByMonic (p : Polynomial R) : (0 : R⟦X⟧).divByMonic p = 0 := by
  ext n
  simp [coeff_divByMonic]

/-- The remainder of `0` is `0`. -/
@[simp]
theorem zero_modByMonic (p : Polynomial R) : (0 : R⟦X⟧).modByMonic p = 0 := by
  simp [modByMonic]

omit [TopologicalSpace R] in
/-- On a polynomial `g`, the terms of the sums defining the quotient vanish beyond the degree of
`g`. -/
private theorem coeff_mul_invOfUnit_eq_zero_of_natDegree_lt (g p : Polynomial R) (n : ℕ) {k : ℕ}
    (hk : k ∉ range (g.natDegree + 1)) :
    coeff (n + p.natDegree + k) (g : R⟦X⟧) * coeff k (invOfUnit (p.reverse : R⟦X⟧) 1) = 0 := by
  rw [Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hk; omega), zero_mul]

/-- On a polynomial, the sums defining the quotient of entire division are finite, so they do not
depend on the topology. -/
private theorem divByMonic_coe_eq_mk (g : Polynomial R) (p : Polynomial R) :
    (g : R⟦X⟧).divByMonic p = mk fun n ↦ ∑ k ∈ range (g.natDegree + 1),
      coeff (n + p.natDegree + k) (g : R⟦X⟧) * coeff k (invOfUnit (p.reverse : R⟦X⟧) 1) := by
  ext n
  rw [coeff_divByMonic, coeff_mk]
  exact tsum_eq_sum fun k hk ↦ coeff_mul_invOfUnit_eq_zero_of_natDegree_lt g p n hk

/-- A polynomial of degree less than `p` has quotient `0` on division by `p`. -/
theorem divByMonic_coe_of_degree_lt {g : Polynomial R} (hg : g.degree < p.degree) :
    (g : R⟦X⟧).divByMonic p = 0 := by
  ext n
  rw [coeff_divByMonic, map_zero]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_degree_lt, zero_mul]
  exact hg.trans_le (Polynomial.degree_le_natDegree.trans (by exact_mod_cast by omega))

/-- A polynomial of degree less than `p` is its own remainder on division by `p`. -/
theorem modByMonic_coe_of_degree_lt {g : Polynomial R} (hg : g.degree < p.degree) :
    (g : R⟦X⟧).modByMonic p = g := by
  rw [modByMonic, divByMonic_coe_of_degree_lt hg, mul_zero, sub_zero]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · exact trunc_coe_eq_self (Polynomial.natDegree_lt_natDegree hg0 hg)

end TopologicalRing

section HasSum

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  {f : R⟦X⟧} {p : Polynomial R}

/-- In every degree at least `natDegree p`, the product `p * f.divByMonic p` has the same
coefficient as `f`, when the sums defining the quotient converge. -/
private theorem coeff_coe_mul_divByMonic_of_hasSum
    (hsum : ∀ n, HasSum (fun k ↦ coeff (n + p.natDegree + k) f *
      coeff k (invOfUnit (p.reverse : R⟦X⟧) 1)) (coeff n (f.divByMonic p))) (hp : p.Monic) {m : ℕ}
    (hm : p.natDegree ≤ m) : coeff m ((p : R⟦X⟧) * f.divByMonic p) = coeff m f := by
  set G := invOfUnit (p.reverse : R⟦X⟧) 1
  -- Shifting the inverse by `Xᵗ` shifts the defining sum.
  have hshift (t : ℕ) : HasSum (fun l ↦ coeff (m + l) f * coeff l (X ^ t * G))
      (coeff (m - p.natDegree + t) (f.divByMonic p)) := by
    rw [← hasSum_nat_add_iff' t]
    have hzero : ∑ i ∈ range t, coeff (m + i) f * coeff i (X ^ t * G) = 0 :=
      sum_eq_zero fun i hi ↦ by
        rw [coeff_X_pow_mul', ite_eq_right (by simpa using hi), mul_zero]
    rw [hzero, sub_zero]
    convert hsum (m - p.natDegree + t) using 2 with l
    rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left t l), Nat.add_sub_cancel,
      show m - p.natDegree + t + p.natDegree + l = m + (l + t) by omega]
  have hrev : ((p.reverse : R⟦X⟧) * G) = 1 :=
    mul_invOfUnit _ _ (by simp [Polynomial.coeff_zero_reverse, hp.leadingCoeff])
  have hsum := hasSum_sum (s := range (p.natDegree + 1)) fun t _ ↦
    (hshift t).mul_left (p.reverse.coeff t)
  have hfun : (fun l ↦ ∑ t ∈ range (p.natDegree + 1), p.reverse.coeff t *
      (coeff (m + l) f * coeff l (X ^ t * G))) = fun l ↦ coeff (m + l) f * coeff l (1 : R⟦X⟧) := by
    ext l
    rw [← hrev, coeff_coe_mul_eq_sum _ _ (Nat.lt_succ_of_le (p.reverse_natDegree_le)), mul_sum]
    exact sum_congr rfl fun t _ ↦ by ring
  rw [hfun] at hsum
  have hone : HasSum (fun l ↦ coeff (m + l) f * coeff l (1 : R⟦X⟧)) (coeff m f) := by
    convert hasSum_single (f := fun l ↦ coeff (m + l) f * coeff l (1 : R⟦X⟧)) 0
      fun l hl ↦ by simp [coeff_one, hl] using 1
    simp [coeff_one]
  rw [hone.unique hsum, coeff_coe_mul_eq_sum _ _ (Nat.lt_succ_self _),
    ← sum_range_reflect]
  refine sum_congr rfl fun t ht ↦ ?_
  have htd : t ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp ht)
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le htd, coeff_X_pow_mul', ite_eq_left (by omega)]
  rw [show p.natDegree.succ - 1 - t = p.natDegree - t by omega,
    show m - (p.natDegree - t) = m - p.natDegree + t by omega]

/-- The division identity `f = r + p * q`, when the sums defining the quotient converge. -/
private theorem modByMonic_add_divByMonic_of_hasSum
    (hsum : ∀ n, HasSum (fun k ↦ coeff (n + p.natDegree + k) f *
      coeff k (invOfUnit (p.reverse : R⟦X⟧) 1)) (coeff n (f.divByMonic p))) (hp : p.Monic) :
    (f.modByMonic p : R⟦X⟧) + p * f.divByMonic p = f := by
  ext m
  rw [map_add, Polynomial.coeff_coe, coeff_modByMonic]
  split_ifs with hm
  · rw [map_sub, sub_add_cancel]
  · rw [zero_add, coeff_coe_mul_divByMonic_of_hasSum hsum hp (not_lt.mp hm)]

/-- On a polynomial, the quotient of entire division is the quotient of polynomial division. -/
private theorem divByMonic_coe_of_hasSum (g : Polynomial R) (hp : p.Monic) :
    (g : R⟦X⟧).divByMonic p = (g /ₘ p : Polynomial R) := by
  nontriviality R
  set q := (g : R⟦X⟧).divByMonic p with hqdef
  -- The quotient vanishes past the degree of `g`, so the division identity is one of polynomials.
  have hq : q = (trunc (g.natDegree + 1) q : R⟦X⟧) := by
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    rw [coeff_divByMonic]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hsum (n : ℕ) : HasSum (fun k ↦ coeff (n + p.natDegree + k) (g : R⟦X⟧) *
      coeff k (invOfUnit (p.reverse : R⟦X⟧) 1)) (coeff n q) := by
    rw [hqdef, divByMonic_coe_eq_mk, coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦
      coeff_mul_invOfUnit_eq_zero_of_natDegree_lt g p n hk
  have hdiv : ((g : R⟦X⟧).modByMonic p : R⟦X⟧) + p * q = g :=
    modByMonic_add_divByMonic_of_hasSum hsum hp
  rw [hq, ← Polynomial.coe_mul, ← Polynomial.coe_add, Polynomial.coe_inj] at hdiv
  obtain ⟨h₁, -⟩ := Polynomial.div_modByMonic_unique _ _ hp
    ⟨hdiv, degree_modByMonic_lt _ hp.ne_zero⟩
  exact hq.trans (by rw [h₁])

end HasSum

section TopologicalRingCoe

variable {R : Type*} [CommRing R] [TopologicalSpace R] {p : Polynomial R}

/-- On a polynomial, the quotient of entire division is the quotient of polynomial division. The
sums defining the quotient are finite, so this holds in every topology. -/
@[simp]
theorem divByMonic_coe (g : Polynomial R) (hp : p.Monic) :
    (g : R⟦X⟧).divByMonic p = (g /ₘ p : Polynomial R) := by
  -- Compare with the discrete topology, where the division identity is available.
  have e := divByMonic_coe_eq_mk (R := R) g p
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  exact e.trans ((divByMonic_coe_eq_mk (R := R) g p).symm.trans
    (divByMonic_coe_of_hasSum g hp))

/-- On a polynomial, the remainder of entire division is the remainder of polynomial division. -/
@[simp]
theorem modByMonic_coe (g : Polynomial R) (hp : p.Monic) :
    (g : R⟦X⟧).modByMonic p = g %ₘ p := by
  nontriviality R
  rw [modByMonic, divByMonic_coe g hp]
  have h : (g : R⟦X⟧) - (p : R⟦X⟧) * ((g /ₘ p : Polynomial R) : R⟦X⟧) =
      ((g %ₘ p : Polynomial R) : R⟦X⟧) := by
    rw [sub_eq_iff_eq_add, ← Polynomial.coe_mul, ← Polynomial.coe_add, Polynomial.coe_inj]
    exact (Polynomial.modByMonic_add_div g p).symm
  rw [h]
  rcases eq_or_ne (g %ₘ p) 0 with h0 | h0
  · simp [h0]
  · exact trunc_coe_eq_self
      (Polynomial.natDegree_lt_natDegree h0 (Polynomial.degree_modByMonic_lt _ hp))

end TopologicalRingCoe

section NormedCommRing

variable {R : Type*} [NormedCommRing R] {f : R⟦X⟧} {p : Polynomial R}

/-- The terms of the sum defining a coefficient of `f.divByMonic p` are geometrically small
when `f` is bounded at a radius `s` that is large compared with the growth of the inverse of the
reverse of `p`. -/
private theorem norm_coeff_mul_coeff_le {b : ℕ → R} {s M A C : ℝ} (hs : 1 ≤ s) (hCs : 2 * C ≤ s)
    (hA : 0 ≤ A) (hC0 : 0 ≤ C) (hM : ∀ m, ‖coeff m f‖ * s ^ m ≤ M) (hb : ∀ k, ‖b k‖ ≤ A * C ^ k)
    (d n k : ℕ) :
    ‖coeff (n + d + k) f * b k‖ ≤ M * A * (s ^ n)⁻¹ * (1 / 2) ^ k := by
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ ‖coeff 0 f‖ * s ^ 0).trans (hM 0)
  have hC : C ≤ s / 2 := by linarith
  calc ‖coeff (n + d + k) f * b k‖ ≤ ‖coeff (n + d + k) f‖ * (A * (s / 2) ^ k) :=
        (norm_mul_le _ _).trans (by gcongr; exact (hb k).trans (by gcongr))
    _ = ‖coeff (n + d + k) f‖ * s ^ (n + d + k) * A * (s ^ n)⁻¹ * (1 / 2) ^ k * (s ^ d)⁻¹ := by
        field_simp
        ring
    _ ≤ M * A * (s ^ n)⁻¹ * (1 / 2) ^ k * 1 := by
        gcongr
        · exact hM _
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ hs)
    _ = M * A * (s ^ n)⁻¹ * (1 / 2) ^ k := mul_one _

/-- For entire `f`, the terms of the sums defining the coefficients of `f.divByMonic p` are
bounded by `K * (s ^ n)⁻¹ * (1 / 2) ^ k` for some radius `s` exceeding a given `r`. -/
private theorem exists_norm_coeff_mul_coeff_le (hf : f.IsEntire) (p : Polynomial R) (r : ℝ) :
    ∃ K s : ℝ, |r| < s ∧ ∀ n k, ‖coeff (n + p.natDegree + k) f *
      coeff k (invOfUnit (p.reverse : R⟦X⟧) 1)‖ ≤ K * (s ^ n)⁻¹ * (1 / 2) ^ k := by
  set A := ‖(↑(1 : Rˣ)⁻¹ : R)‖
  set C := 1 + A * ∑ i ∈ p.reverse.support, ‖p.reverse.coeff i‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
    (sum_nonneg fun _ _ ↦ norm_nonneg _))
  set s := 2 * (C + |r|)
  obtain ⟨M, hM⟩ := ((isRestricted_iff' s f).mp (hf.isRestricted s)).bddAbove_range
  refine ⟨M * A, s, by dsimp [s]; linarith [abs_nonneg r], fun n k ↦ ?_⟩
  exact norm_coeff_mul_coeff_le (by dsimp [s]; linarith [abs_nonneg r])
    (by dsimp [s]; linarith [abs_nonneg r]) (norm_nonneg _) (by linarith) (fun m ↦ hM ⟨m, rfl⟩)
    (norm_coeff_invOfUnit_coe_le p.reverse 1) p.natDegree n k

/-- The quotient of an entire series on division by a polynomial is entire. -/
theorem IsEntire.divByMonic (hf : f.IsEntire) (p : Polynomial R) : (f.divByMonic p).IsEntire := by
  rw [isEntire_iff]
  intro r
  rw [← isRestricted_abs_iff, isRestricted_iff']
  obtain ⟨K, s, hrs, hK⟩ := exists_norm_coeff_mul_coeff_le hf p r
  have hs : 0 < s := (abs_nonneg r).trans_lt hrs
  have hcoeff (n : ℕ) : ‖coeff n (f.divByMonic p)‖ ≤ K * (s ^ n)⁻¹ * 2 := by
    rw [coeff_divByMonic]
    exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left _) (hK n)
  have hupper : Tendsto (fun n : ℕ ↦ (|r| / s) ^ n * (2 * K)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hs).mpr hrs)).mul_const (2 * K)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hupper
  calc ‖coeff n (f.divByMonic p)‖ * |r| ^ n ≤ K * (s ^ n)⁻¹ * 2 * |r| ^ n := by
        gcongr
        exact hcoeff n
    _ = (|r| / s) ^ n * (2 * K) := by
        rw [div_pow]
        ring

variable [CompleteSpace R]

/-- **The coefficient formula for entire division.** For an entire series `f`, the sums defining
the coefficients of `f.divByMonic p` converge. -/
theorem hasSum_coeff_divByMonic (hf : f.IsEntire) (p : Polynomial R) (n : ℕ) :
    HasSum (fun k ↦ coeff (n + p.natDegree + k) f * coeff k (invOfUnit (p.reverse : R⟦X⟧) 1))
      (coeff n (f.divByMonic p)) := by
  obtain ⟨K, s, -, hK⟩ := exists_norm_coeff_mul_coeff_le hf p 0
  rw [coeff_divByMonic]
  exact (Summable.of_norm_bounded (summable_geometric_two.mul_left (K * (s ^ n)⁻¹))
    (hK n)).hasSum

/-- **Division of an entire series by a monic polynomial.** An entire series `f` is
`r + p * q`, with `q = f.divByMonic p` entire and `r = f.modByMonic p` of degree less than `p`. -/
theorem IsEntire.modByMonic_add_divByMonic (hf : f.IsEntire) (hp : p.Monic) :
    (f.modByMonic p : R⟦X⟧) + p * f.divByMonic p = f :=
  modByMonic_add_divByMonic_of_hasSum (hasSum_coeff_divByMonic hf p) hp

/-- On entire series, the quotient is additive. -/
theorem IsEntire.add_divByMonic {g : R⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    (p : Polynomial R) : (f + g).divByMonic p = f.divByMonic p + g.divByMonic p := by
  ext n
  rw [map_add, coeff_divByMonic]
  simp_rw [map_add, add_mul]
  exact ((hasSum_coeff_divByMonic hf p n).add (hasSum_coeff_divByMonic hg p n)).tsum_eq

/-- On entire series, the remainder is additive. -/
theorem IsEntire.add_modByMonic {g : R⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    (p : Polynomial R) : (f + g).modByMonic p = f.modByMonic p + g.modByMonic p := by
  rw [modByMonic, modByMonic, modByMonic, hf.add_divByMonic hg, ← map_add]
  congr 1
  ring

/-- On entire series, the quotient commutes with scalar multiplication. -/
theorem IsEntire.smul_divByMonic (hf : f.IsEntire) (a : R) (p : Polynomial R) :
    (a • f).divByMonic p = a • f.divByMonic p := by
  ext n
  rw [coeff_smul, coeff_divByMonic]
  simp_rw [coeff_smul, smul_eq_mul, mul_assoc]
  exact ((hasSum_coeff_divByMonic hf p n).mul_left a).tsum_eq

/-- On entire series, the remainder commutes with scalar multiplication. -/
theorem IsEntire.smul_modByMonic (hf : f.IsEntire) (a : R) (p : Polynomial R) :
    (a • f).modByMonic p = a • f.modByMonic p := by
  rw [modByMonic, modByMonic, hf.smul_divByMonic, ← map_smul, mul_smul_comm, smul_sub]

/-- The quotients of the polynomial truncations of an entire series converge coefficientwise to
its quotient: each coefficient of the quotient of `trunc N f` is a partial sum of the series
defining that of `f`. -/
theorem IsEntire.tendsto_coeff_divByMonic_trunc (hf : f.IsEntire) (p : Polynomial R) (n : ℕ) :
    Tendsto (fun N ↦ coeff n ((trunc N f : R⟦X⟧).divByMonic p)) atTop
      (𝓝 (coeff n (f.divByMonic p))) := by
  refine ((hasSum_coeff_divByMonic hf p n).tendsto_sum_nat.comp
    (tendsto_sub_atTop_nat (n + p.natDegree))).congr fun N ↦ ?_
  have hcoeff (k : ℕ) : coeff (n + p.natDegree + k) (trunc N f : R⟦X⟧) =
      if k < N - (n + p.natDegree) then coeff (n + p.natDegree + k) f else 0 := by
    rw [Polynomial.coeff_coe, coeff_trunc]
    exact if_congr (by omega) rfl rfl
  rw [Function.comp_apply, coeff_divByMonic, tsum_eq_sum (s := range (N - (n + p.natDegree)))
    fun k hk ↦ by rw [hcoeff, ite_eq_right (by simpa using hk), zero_mul]]
  exact sum_congr rfl fun k hk ↦ by rw [hcoeff, ite_eq_left (by simpa using hk)]

/-- The remainders of the polynomial truncations of an entire series converge coefficientwise to
its remainder. -/
theorem IsEntire.tendsto_coeff_modByMonic_trunc (hf : f.IsEntire) (p : Polynomial R) (n : ℕ) :
    Tendsto (fun N ↦ ((trunc N f : R⟦X⟧).modByMonic p).coeff n) atTop
      (𝓝 ((f.modByMonic p).coeff n)) := by
  simp only [coeff_modByMonic]
  split_ifs
  · simp only [map_sub, coeff_mul, Polynomial.coeff_coe]
    refine Tendsto.sub (tendsto_const_nhds.congr' ?_) (tendsto_finsetSum _ fun x _ ↦
      (hf.tendsto_coeff_divByMonic_trunc p x.2).const_mul _)
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [coeff_trunc, ite_eq_left hN]
  · exact tendsto_const_nhds

section Map

variable {S : Type*} [CommRing S] [TopologicalSpace S] [T2Space S]

/-- A continuous coefficient homomorphism commutes with the quotient of entire division by a
monic polynomial. -/
theorem IsEntire.map_divByMonic (hf : f.IsEntire) (hp : p.Monic) (φ : R →+* S)
    (hφ : Continuous φ) :
    (PowerSeries.map φ f).divByMonic (p.map φ) = PowerSeries.map φ (f.divByMonic p) := by
  ext n
  nontriviality S
  -- The inverse of the reverse of `p.map φ` is the image of the inverse of the reverse of `p`.
  have hinv : invOfUnit ((p.map φ).reverse : S⟦X⟧) 1 =
      PowerSeries.map φ (invOfUnit (p.reverse : R⟦X⟧) 1) := by
    rw [map_invOfUnit_ringHom, map_one, Polynomial.reverse, Polynomial.reverse, hp.natDegree_map,
      Polynomial.reflect_map, Polynomial.polynomial_map_coe]
  rw [coeff_divByMonic, coeff_map, hinv, hp.natDegree_map]
  simp only [coeff_map]
  simpa only [Function.comp_def, map_mul] using
    ((hasSum_coeff_divByMonic hf p n).map φ hφ).tsum_eq

/-- A continuous coefficient homomorphism commutes with the remainder of entire division by a
monic polynomial. -/
theorem IsEntire.map_modByMonic (hf : f.IsEntire) (hp : p.Monic) (φ : R →+* S)
    (hφ : Continuous φ) : (PowerSeries.map φ f).modByMonic (p.map φ) = (f.modByMonic p).map φ := by
  nontriviality S
  rw [modByMonic, modByMonic, hf.map_divByMonic hp φ hφ, hp.natDegree_map,
    Polynomial.polynomial_map_coe, ← map_mul, ← map_sub, trunc_map]

end Map

/-- At a root `a` of the monic polynomial `p`, an entire series takes the value of its remainder
on division by `p`. -/
theorem IsEntire.evalAt_eq_eval_modByMonic (hf : f.IsEntire) (hp : p.Monic) {a : R}
    (ha : p.eval a = 0) : f.evalAt a = (f.modByMonic p).eval a := by
  conv_lhs => rw [← hf.modByMonic_add_divByMonic hp]
  rw [(isEntire_coe _).evalAt_add ((isEntire_coe _).mul (hf.divByMonic _)),
    (isEntire_coe _).evalAt_mul (hf.divByMonic _), evalAt_coe, evalAt_coe]
  simp [ha]

/-- **Factor theorem for entire series.** An entire series vanishes at `a` exactly when it is
`X - a` times an entire series. -/
theorem IsEntire.evalAt_eq_zero_iff (hf : f.IsEntire) {a : R} :
    f.evalAt a = 0 ↔ ∃ q : R⟦X⟧, q.IsEntire ∧ f = (X - C a) * q := by
  refine ⟨fun ha ↦ ⟨f.divByMonic (Polynomial.X - Polynomial.C a), hf.divByMonic _, ?_⟩, ?_⟩
  · nontriviality R
    have hp := Polynomial.monic_X_sub_C a
    have hdiv := hf.modByMonic_add_divByMonic hp
    -- the remainder `r` has degree less than `1`, and its value at `a` is `f(a) = 0`
    set r := f.modByMonic (Polynomial.X - Polynomial.C a)
    have hr : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_degree_le_zero <|
      Nat.WithBot.lt_one_iff_le_zero.mp
        ((degree_modByMonic_lt f hp.ne_zero).trans_le (Polynomial.degree_X_sub_C_le a))
    have h0 : r.coeff 0 = 0 := by
      have := congrArg (evalAt · a) hdiv
      rw [(isEntire_coe r).evalAt_add ((isEntire_coe _).mul (hf.divByMonic _)),
        (isEntire_coe _).evalAt_mul (hf.divByMonic _), evalAt_coe, evalAt_coe, hr] at this
      simpa [ha] using this
    rw [hr, h0] at hdiv
    simpa using hdiv.symm
  · rintro ⟨q, hq, rfl⟩
    rw [(isEntire_X.sub (isEntire_C a)).evalAt_mul hq, isEntire_X.evalAt_sub (isEntire_C a)]
    simp

/-- If the Hasse derivatives of order less than `h` of an entire series `f` vanish at `a`, then
`f = (X - a)ʰ g` for an entire series `g`. -/
theorem IsEntire.exists_eq_X_sub_C_pow_mul (hf : f.IsEntire)
    {a : R} {h : ℕ} (hzero : ∀ j < h, (PowerSeries.hasseDeriv j f).evalAt a = 0) :
    ∃ g : R⟦X⟧, g.IsEntire ∧ f = (X - C a) ^ h * g := by
  induction h with
  | zero => exact ⟨f, hf, by simp⟩
  | succ h ih =>
    obtain ⟨g, hg, rfl⟩ := ih fun j hj ↦ hzero j (by omega)
    have hga : g.evalAt a = 0 := by
      simpa [hg.evalAt_hasseDeriv_X_sub_C_pow_mul, hasseDeriv_zero] using hzero h h.lt_succ_self
    obtain ⟨q, hq, rfl⟩ := (hg.evalAt_eq_zero_iff).mp hga
    exact ⟨q, hq, by ring⟩

/-- If the Hasse derivatives of order less than `k` of an entire series `f` vanish at `a`, then
the Hasse derivative of order `k` of `f * g` at `a` is that of `f` times `g(a)`. -/
theorem IsEntire.evalAt_hasseDeriv_mul_of_forall_lt {g : R⟦X⟧} (hf : f.IsEntire) (hg : g.IsEntire)
    {a : R} {k : ℕ} (hk : ∀ j < k, (PowerSeries.hasseDeriv j f).evalAt a = 0) :
    (PowerSeries.hasseDeriv k (f * g)).evalAt a =
      (PowerSeries.hasseDeriv k f).evalAt a * g.evalAt a := by
  obtain ⟨f₁, hf₁, rfl⟩ := hf.exists_eq_X_sub_C_pow_mul hk
  rw [mul_assoc, (hf₁.mul hg).evalAt_hasseDeriv_X_sub_C_pow_mul,
    hf₁.evalAt_hasseDeriv_X_sub_C_pow_mul]
  simp [hf₁.evalAt_mul hg]

section Ultrametric

variable [IsUltrametricDist R] [NormOneClass R]

/-- **Uniqueness of entire division.** Over an ultrametric ring with `‖1‖ = 1`, if
`f = r + p * q` with `q` entire and `r` of degree less than the monic polynomial `p`, then `q`
and `r` are the quotient and remainder of `f` on division by `p`. -/
theorem divByMonic_modByMonic_unique (q : R⟦X⟧) (r : Polynomial R) (hp : p.Monic)
    (hq : q.IsEntire) (h : (r : R⟦X⟧) + p * q = f ∧ r.degree < p.degree) :
    f.divByMonic p = q ∧ f.modByMonic p = r := by
  obtain ⟨rfl, hr⟩ := h
  have hf : ((r : R⟦X⟧) + p * q).IsEntire := (isEntire_coe r).add ((isEntire_coe p).mul hq)
  have : Nontrivial R := NormOneClass.nontrivial
  have hdist := hp.isDistinguished_one_add_sum_norm_coeff
  set c := 1 + ∑ i ∈ p.support, ‖p.coeff i‖
  have hc0 : 0 < c := by positivity
  have hrem (r' : Polynomial R) (hr' : r'.degree < p.degree) :
      ∀ m, p.natDegree ≤ m → coeff m (r' : R⟦X⟧) = 0 := fun _ ↦
    Polynomial.coeff_coe_eq_zero_of_degree_lt (hr'.trans_le Polynomial.degree_le_natDegree)
  have hmul : ∀ x, ‖x * coeff p.natDegree (p : R⟦X⟧)‖ = ‖x‖ * ‖coeff p.natDegree (p : R⟦X⟧)‖ := by
    simp [hp.coeff_natDegree]
  have hdiv := hf.modByMonic_add_divByMonic hp
  obtain ⟨hq', hr'⟩ := TauCeti.PowerSeries.IsDistinguished.eq_and_eq_of_mul_add_eq_mul_add hdist
    hc0 hmul ((hf.divByMonic p).isRestricted c) (hq.isRestricted c)
    (hrem _ (degree_modByMonic_lt _ hp.ne_zero)) (hrem r hr) (by linear_combination hdiv)
  exact ⟨hq', Polynomial.coe_inj.mp hr'⟩

/-- Dividing `p * q` by `p`, for entire `q`, gives quotient `q` and remainder `0`. -/
private theorem IsEntire.coe_mul_divByMonic_and_modByMonic {q : R⟦X⟧} (hq : q.IsEntire)
    (hp : p.Monic) :
    ((p : R⟦X⟧) * q).divByMonic p = q ∧ ((p : R⟦X⟧) * q).modByMonic p = 0 := by
  have : Nontrivial R := NormOneClass.nontrivial
  refine divByMonic_modByMonic_unique q 0 hp hq ⟨by simp, ?_⟩
  rw [Polynomial.degree_zero, bot_lt_iff_ne_bot, Ne, Polynomial.degree_eq_bot]
  exact hp.ne_zero

/-- Over an ultrametric ring with `‖1‖ = 1`, dividing `p * q` by the monic polynomial `p`, for
entire `q`, returns `q`. -/
theorem IsEntire.coe_mul_divByMonic_cancel_left {q : R⟦X⟧} (hq : q.IsEntire) (hp : p.Monic) :
    ((p : R⟦X⟧) * q).divByMonic p = q :=
  (hq.coe_mul_divByMonic_and_modByMonic hp).1

/-- Over an ultrametric ring with `‖1‖ = 1`, `p * q` leaves no remainder on division by the
monic polynomial `p`, for entire `q`. -/
theorem IsEntire.coe_mul_modByMonic {q : R⟦X⟧} (hq : q.IsEntire) (hp : p.Monic) :
    ((p : R⟦X⟧) * q).modByMonic p = 0 :=
  (hq.coe_mul_divByMonic_and_modByMonic hp).2

/-- Over an ultrametric ring with `‖1‖ = 1`, adding `p * q` to a polynomial `g`, for entire `q`,
does not change its remainder on division by the monic polynomial `p`. -/
theorem IsEntire.modByMonic_coe_add_coe_mul {q : R⟦X⟧} (hq : q.IsEntire) (hp : p.Monic)
    (g : Polynomial R) : ((g : R⟦X⟧) + p * q).modByMonic p = g %ₘ p := by
  rw [(isEntire_coe g).add_modByMonic ((isEntire_coe p).mul hq), modByMonic_coe g hp,
    hq.coe_mul_modByMonic hp, add_zero]

/-- Over an ultrametric ring with `‖1‖ = 1`, an entire series leaves no remainder on division by
a monic polynomial `p` exactly when it is `p` times an entire series. -/
theorem IsEntire.modByMonic_eq_zero_iff (hf : f.IsEntire) (hp : p.Monic) :
    f.modByMonic p = 0 ↔ ∃ q : R⟦X⟧, q.IsEntire ∧ f = p * q := by
  refine ⟨fun h ↦ ⟨f.divByMonic p, hf.divByMonic p, ?_⟩, fun ⟨q, hq, hfq⟩ ↦ ?_⟩
  · simpa [h] using (hf.modByMonic_add_divByMonic hp).symm
  · rw [hfq]
    exact hq.coe_mul_modByMonic hp

/-- **Reduction of entire series modulo a monic polynomial.** Over a complete ultrametric ring
with `‖1‖ = 1`, sending an entire series `F` to the class of its remainder `F.modByMonic p` in
`AdjoinRoot p` is a ring homomorphism. It is surjective, with kernel the multiples of `p` by entire
series. -/
noncomputable def IsEntire.mkAdjoinRoot (hp : p.Monic) : IsEntire.subring R →+* AdjoinRoot p where
  toFun F := AdjoinRoot.mk p ((F : R⟦X⟧).modByMonic p)
  map_one' := by
    rw [Subring.coe_one, ← Polynomial.coe_one, modByMonic_coe _ hp, AdjoinRoot.mk_modByMonic,
      map_one]
  map_mul' F G := by
    have hF := IsEntire.mem_subring.mp F.property
    have hG := IsEntire.mem_subring.mp G.property
    -- Write `F = r + p * q` and `G = r' + p * q'`; then `F * G = r * r' + p * Q` with `Q` entire.
    have hdivF := hF.modByMonic_add_divByMonic hp
    have hdivG := hG.modByMonic_add_divByMonic hp
    set r := (F : R⟦X⟧).modByMonic p
    set r' := (G : R⟦X⟧).modByMonic p
    set q := (F : R⟦X⟧).divByMonic p
    set q' := (G : R⟦X⟧).divByMonic p
    have hQ : (q * r' + r * q' + p * q * q' : R⟦X⟧).IsEntire :=
      (((hF.divByMonic p).mul (isEntire_coe r')).add
        ((isEntire_coe r).mul (hG.divByMonic p))).add
        (((isEntire_coe p).mul (hF.divByMonic p)).mul (hG.divByMonic p))
    have hFG : ((F * G : IsEntire.subring R) : R⟦X⟧) =
        ((r * r' : Polynomial R) : R⟦X⟧) + p * (q * r' + r * q' + p * q * q') := by
      rw [Subring.coe_mul, ← hdivF, ← hdivG, Polynomial.coe_mul]
      ring
    rw [hFG, hQ.modByMonic_coe_add_coe_mul hp, AdjoinRoot.mk_modByMonic, map_mul]
  map_zero' := by simp
  map_add' F G := by
    rw [Subring.coe_add, (IsEntire.mem_subring.mp F.property).add_modByMonic
      (IsEntire.mem_subring.mp G.property), map_add]

/-- Reduction modulo `p` sends an entire series to the class of its remainder. -/
@[simp]
theorem IsEntire.mkAdjoinRoot_apply (hp : p.Monic) (F : IsEntire.subring R) :
    IsEntire.mkAdjoinRoot hp F = AdjoinRoot.mk p ((F : R⟦X⟧).modByMonic p) :=
  (rfl)

/-- On polynomials, reduction modulo `p` is `AdjoinRoot.mk p`. -/
@[simp high]
theorem IsEntire.mkAdjoinRoot_coe (hp : p.Monic) (g : Polynomial R) :
    IsEntire.mkAdjoinRoot hp (IsEntire.polynomialHom g) = AdjoinRoot.mk p g := by
  rw [IsEntire.mkAdjoinRoot_apply, IsEntire.coe_polynomialHom, modByMonic_coe _ hp,
    AdjoinRoot.mk_modByMonic]

/-- Reduction of entire series modulo `p` is surjective: polynomials already reach every class. -/
theorem IsEntire.mkAdjoinRoot_surjective (hp : p.Monic) :
    Function.Surjective (IsEntire.mkAdjoinRoot hp) := fun a ↦ by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  exact ⟨_, IsEntire.mkAdjoinRoot_coe hp g⟩

/-- An entire series reduces to zero modulo `p` exactly when it is `p` times an entire series. -/
theorem IsEntire.mkAdjoinRoot_eq_zero_iff (hp : p.Monic) {F : IsEntire.subring R} :
    IsEntire.mkAdjoinRoot hp F = 0 ↔ ∃ q : R⟦X⟧, q.IsEntire ∧ (F : R⟦X⟧) = p * q := by
  have : Nontrivial R := NormOneClass.nontrivial
  rw [IsEntire.mkAdjoinRoot_apply, AdjoinRoot.mk_eq_zero,
    ← Polynomial.modByMonic_eq_zero_iff_dvd hp,
    (Polynomial.modByMonic_eq_self_iff hp).mpr (degree_modByMonic_lt _ hp.ne_zero),
    (IsEntire.mem_subring.mp F.property).modByMonic_eq_zero_iff hp]

/-- The kernel of reduction modulo `p` is the ideal of entire series generated by `p`. -/
theorem IsEntire.ker_mkAdjoinRoot (hp : p.Monic) :
    RingHom.ker (IsEntire.mkAdjoinRoot hp) = Ideal.span {IsEntire.polynomialHom p} := by
  ext F
  rw [RingHom.mem_ker, IsEntire.mkAdjoinRoot_eq_zero_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨q, hq, hF⟩
    exact ⟨⟨q, IsEntire.mem_subring.mpr hq⟩, Subtype.ext (by simp [hF, mul_comm])⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, IsEntire.mem_subring.mp q.property, by simp [mul_comm]⟩

/-- **Coprimality modulo a monic polynomial.** Over a complete ultrametric ring with `‖1‖ = 1`, a
monic polynomial `p` and an entire series `F` are coprime in the ring of entire series exactly when
the reduction of `F` modulo `p` is a unit of `AdjoinRoot p`. -/
theorem IsEntire.isCoprime_polynomialHom_iff_isUnit_mkAdjoinRoot (hp : p.Monic)
    {F : IsEntire.subring R} :
    IsCoprime (IsEntire.polynomialHom p) F ↔ IsUnit (IsEntire.mkAdjoinRoot hp F) := by
  rw [← Ideal.Quotient.isUnit_mk_span_singleton_iff, Ideal.submodule_span_eq,
    ← IsEntire.ker_mkAdjoinRoot hp,
    ← RingHom.quotientKerEquivOfSurjective_apply_mk (IsEntire.mkAdjoinRoot_surjective hp),
    MulEquiv.isUnit_map]

end Ultrametric

end NormedCommRing

end PowerSeries

namespace TauCeti.PowerSeries

open _root_.PowerSeries

variable {R : Type*} [NormedCommRing R] [CompleteSpace R]
  {f : R⟦X⟧} {p : Polynomial R}

/-- An entire series admits division by a polynomial with invertible leading coefficient,
with entire quotient and polynomial remainder of degree less than the divisor. No ultrametric
hypothesis is needed for existence. -/
theorem exists_entire_mul_add_eq (hf : f.IsEntire) (hp : IsUnit p.leadingCoeff)
    [Nontrivial R] :
    ∃ (q : R⟦X⟧) (b : Polynomial R),
      q.IsEntire ∧ b.degree < p.degree ∧ (p : R⟦X⟧) * q + b = f := by
  let u := hp.unit
  let P : Polynomial R := u⁻¹ • p
  have hP : P.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hp
  have hdeg : P.degree = p.degree :=
    Polynomial.degree_smul_of_smul_regular p (IsSMulRegular.all _)
  have hcoe : (P : R⟦X⟧) = u⁻¹ • (p : R⟦X⟧) := by
    simp [P, Units.smul_def]
  refine ⟨u⁻¹ • f.divByMonic P, f.modByMonic P,
    (hf.divByMonic P).smul _, ?_, ?_⟩
  · rw [← hdeg]
    exact PowerSeries.degree_modByMonic_lt f hP.ne_zero
  · rw [mul_smul_comm, ← smul_mul_assoc, ← hcoe, add_comm]
    exact hf.modByMonic_add_divByMonic hP

/-- **Restricted quotients of entire series by Weierstrass polynomials are entire.** Over a
complete ultrametric normed commutative ring, let `ω` be a monic polynomial of degree `d` which
is multiplicatively distinguished of degree `d` at a positive radius `c`. If `q` is restricted at
`c` and `ω * q` is entire, then `q` is entire: it is the quotient of the entire division of
`ω * q` by `ω`. The hypothesis on `ω` cannot be dropped: `(X - 1) * ∑ Xⁿ = -1` is entire. -/
theorem IsMulDistinguished.isEntire_of_isEntire_coe_mul [IsUltrametricDist R] {c : ℝ} {d : ℕ}
    {ω : Polynomial R} {q : R⟦X⟧} (hω : IsMulDistinguished c d (ω : R⟦X⟧)) (hc : 0 < c)
    (hωm : ω.IsMonicOfDegree d) (hq : q.IsRestricted c) (h : ((ω : R⟦X⟧) * q).IsEntire) :
    q.IsEntire := by
  have hdiv := h.modByMonic_add_divByMonic hωm.monic
  have hr : ∀ m, d ≤ m →
      ((((ω : R⟦X⟧) * q).modByMonic ω : Polynomial R) : R⟦X⟧).coeff m = 0 := fun m hm ↦ by
    rw [Polynomial.coeff_coe, coeff_modByMonic, ite_eq_right (by rw [hωm.natDegree_eq]; omega)]
  obtain ⟨hq', -⟩ := hω.eq_and_eq_of_mul_add_eq_mul_add hc ((h.divByMonic ω).isRestricted c) hq
    hr (fun _ _ ↦ map_zero _) (by rw [add_comm, hdiv, add_zero])
  exact hq' ▸ h.divByMonic ω

variable [IsUltrametricDist R] [NormOneClass R]

/-- Entire quotients and polynomial remainders of degree less than a polynomial with invertible
leading coefficient are unique, over a complete ultrametric norm-one ring. -/
theorem eq_and_eq_of_entire_mul_add_eq (hp : IsUnit p.leadingCoeff)
    {q q' : R⟦X⟧} {b b' : Polynomial R} (hq : q.IsEntire) (hq' : q'.IsEntire)
    (hb : b.degree < p.degree) (hb' : b'.degree < p.degree)
    (h : (p : R⟦X⟧) * q + b = f) (h' : (p : R⟦X⟧) * q' + b' = f) :
    q = q' ∧ b = b' := by
  let u := hp.unit
  let P : Polynomial R := u⁻¹ • p
  have hP : P.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hp
  have hdeg : P.degree = p.degree :=
    Polynomial.degree_smul_of_smul_regular p (IsSMulRegular.all _)
  have hcoe : (P : R⟦X⟧) = u⁻¹ • (p : R⟦X⟧) := by
    simp [P, Units.smul_def]
  have hdiv (x : R⟦X⟧) : (P : R⟦X⟧) * (u • x) = (p : R⟦X⟧) * x := by
    rw [hcoe, smul_mul_smul_comm, inv_mul_cancel, one_smul]
  have h₁ := PowerSeries.divByMonic_modByMonic_unique (f := f) (u • q) b hP (hq.smul _)
    ⟨by rw [hdiv, add_comm]; exact h, hdeg.symm ▸ hb⟩
  have h₂ := PowerSeries.divByMonic_modByMonic_unique (f := f) (u • q') b' hP (hq'.smul _)
    ⟨by rw [hdiv, add_comm]; exact h', hdeg.symm ▸ hb'⟩
  exact ⟨(MulAction.injective u) (h₁.1.symm.trans h₂.1), h₁.2.symm.trans h₂.2⟩

/-- **Entire division by a polynomial with invertible leading coefficient.** Over a complete
ultrametric norm-one ring, every entire series has exactly one decomposition as the divisor
times an entire quotient plus a polynomial remainder of smaller degree. This includes constant
unit divisors, whose remainders are zero. -/
theorem existsUnique_entire_mul_add_eq (hf : f.IsEntire) (hp : IsUnit p.leadingCoeff) :
    ∃! qb : R⟦X⟧ × Polynomial R,
      qb.1.IsEntire ∧ qb.2.degree < p.degree ∧ (p : R⟦X⟧) * qb.1 + qb.2 = f := by
  have : Nontrivial R := NormOneClass.nontrivial
  obtain ⟨q, b, hq, hb, h⟩ := exists_entire_mul_add_eq hf hp
  refine ⟨(q, b), ⟨hq, hb, h⟩, fun qb ⟨hq', hb', h'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_entire_mul_add_eq hp hq' hq hb' hb h' h
  rfl

omit [CompleteSpace R] [NormOneClass R] in
/-- **The norm identity of entire division.** Over an ultrametric ring, let `p` be
multiplicatively distinguished of degree `natDegree p` at a radius `c > 0`; in particular its
leading coefficient is a multiplicative unit. If `f = p * q + b` is the entire division of `f` by
`p`, then `‖f‖ = max (‖p‖ * ‖q‖) ‖b‖` for the Gauss norm at `c`. -/
theorem IsMulDistinguished.gaussNorm_eq_max_of_entire_mul_add_eq {c : ℝ} {q : R⟦X⟧}
    {b : Polynomial R} (hp : IsMulDistinguished c p.natDegree (p : R⟦X⟧)) (hc : 0 < c)
    (hq : q.IsEntire) (hb : b.degree < p.degree) (h : (p : R⟦X⟧) * q + b = f) :
    f.gaussNorm norm c =
      max ((p : R⟦X⟧).gaussNorm norm c * q.gaussNorm norm c) ((b : R⟦X⟧).gaussNorm norm c) := by
  rw [← h]
  exact hp.gaussNorm_mul_add_eq_max hc (hq.isRestricted c) fun _ ↦
    Polynomial.coeff_coe_eq_zero_of_degree_lt (hb.trans_le Polynomial.degree_le_natDegree)

/-- **The norm identity of entire division by a monic polynomial.** At every radius `c > 0` at
which the monic polynomial `p` is distinguished of its degree, the Gauss norm of an entire series
`f` is the larger of `‖p‖ * ‖f.divByMonic p‖` and `‖f.modByMonic p‖`. Every monic polynomial is
distinguished of its degree at all large radii (`Polynomial.Monic.isDistinguished`). -/
theorem _root_.PowerSeries.IsEntire.gaussNorm_eq_max_divByMonic_modByMonic {c : ℝ}
    (hf : f.IsEntire) (hp : p.Monic) (hc : 0 < c)
    (hpc : IsDistinguished c p.natDegree (p : R⟦X⟧)) :
    f.gaussNorm norm c =
      max ((p : R⟦X⟧).gaussNorm norm c * (f.divByMonic p).gaussNorm norm c)
        ((f.modByMonic p : R⟦X⟧).gaussNorm norm c) :=
  have : Nontrivial R := NormOneClass.nontrivial
  IsMulDistinguished.gaussNorm_eq_max_of_entire_mul_add_eq
    ⟨hpc, by simp [Polynomial.coeff_coe, hp.coeff_natDegree]⟩ hc (hf.divByMonic p)
    (degree_modByMonic_lt f hp.ne_zero) (by rw [add_comm]; exact hf.modByMonic_add_divByMonic hp)

/-- **The quotient bound of entire division** `‖f.divByMonic p‖ ≤ ‖f‖ / ‖p‖`, for the Gauss norm
at a radius `c > 0` at which the monic polynomial `p` is distinguished of its degree. -/
theorem _root_.PowerSeries.IsEntire.gaussNorm_divByMonic_le {c : ℝ} (hf : f.IsEntire)
    (hp : p.Monic) (hc : 0 < c) (hpc : IsDistinguished c p.natDegree (p : R⟦X⟧)) :
    (f.divByMonic p).gaussNorm norm c ≤ f.gaussNorm norm c / (p : R⟦X⟧).gaussNorm norm c := by
  rw [le_div_iff₀ hpc.gaussNorm_pos, mul_comm,
    hf.gaussNorm_eq_max_divByMonic_modByMonic hp hc hpc]
  exact le_max_left _ _

/-- **The remainder bound of entire division** `‖f.modByMonic p‖ ≤ ‖f‖`, for the Gauss norm at a
radius `c > 0` at which the monic polynomial `p` is distinguished of its degree. -/
theorem _root_.PowerSeries.IsEntire.gaussNorm_modByMonic_le {c : ℝ} (hf : f.IsEntire)
    (hp : p.Monic) (hc : 0 < c) (hpc : IsDistinguished c p.natDegree (p : R⟦X⟧)) :
    (f.modByMonic p : R⟦X⟧).gaussNorm norm c ≤ f.gaussNorm norm c := by
  rw [hf.gaussNorm_eq_max_divByMonic_modByMonic hp hc hpc]
  exact le_max_right _ _

/-- **Entire division commutes with coefficient maps.** Let `φ : S →+* R` be a bounded ring
homomorphism, `‖φ x‖ ≤ C ‖x‖`, into a complete ultrametric ring with `‖1‖ = 1`, and let `p` have
invertible leading coefficient. If `f = p * q + b` is a division of `f` by `p` with entire
quotient and remainder of smaller degree, then the entire division of the mapped series by the
mapped polynomial has quotient `map φ q` and remainder `b.map φ`. The source ring need be neither
complete nor ultrametric. For monic `p` and the explicit quotient, continuity of `φ` suffices
(`PowerSeries.IsEntire.map_divByMonic`). -/
theorem eq_and_eq_map_of_entire_mul_add_eq {S : Type*} [NormedCommRing S] {f q : S⟦X⟧}
    {p b : Polynomial S} (φ : S →+* R) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C * ‖x‖)
    (hp : IsUnit p.leadingCoeff) (hq : q.IsEntire) (hb : b.degree < p.degree)
    (h : (p : S⟦X⟧) * q + b = f) {q' : R⟦X⟧} {b' : Polynomial R} (hq' : q'.IsEntire)
    (hb' : b'.degree < (p.map φ).degree)
    (h' : ((p.map φ : Polynomial R) : R⟦X⟧) * q' + b' = map φ f) :
    q' = map φ q ∧ b' = b.map φ := by
  have : Nontrivial R := NormOneClass.nontrivial
  have hdeg := Polynomial.degree_map_eq_of_isUnit_leadingCoeff φ hp
  refine eq_and_eq_of_entire_mul_add_eq ?_ hq' (hq.map φ hφ) hb'
    (Polynomial.degree_map_le.trans_lt (hdeg ▸ hb)) h' ?_
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (hp.map φ).ne_zero]
    exact hp.map φ
  · rw [← h, map_add, map_mul, Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe]

/-- A polynomial `Q` with invertible leading coefficient cancels on the left against entire power
series, over a complete ultrametric norm-one ring. -/
theorem eq_of_coe_mul_eq_coe_mul_of_isEntire {Q : Polynomial R} {S S' : R⟦X⟧}
    (hQ : IsUnit Q.leadingCoeff) (hS : S.IsEntire) (hS' : S'.IsEntire)
    (heq : (Q : R⟦X⟧) * S = (Q : R⟦X⟧) * S') : S = S' := by
  have : Nontrivial R := NormOneClass.nontrivial
  have h0 : (0 : Polynomial R).degree < Q.degree := by
    rw [Polynomial.degree_zero, bot_lt_iff_ne_bot, ne_eq, Polynomial.degree_eq_bot]
    exact Polynomial.leadingCoeff_ne_zero.mp hQ.ne_zero
  exact (eq_and_eq_of_entire_mul_add_eq hQ hS hS' h0 h0
    (by rw [Polynomial.coe_zero, add_zero])
    (by rw [Polynomial.coe_zero, add_zero]; exact heq.symm)).1

/-- Over a complete ultrametric norm-one ring, divisibility of a polynomial `P` by a polynomial `Q`
with invertible leading coefficient in the subring of entire power series is equivalent to ordinary
polynomial divisibility `Q ∣ P`. -/
@[simp]
theorem coe_subring_dvd_iff {Q P : Polynomial R} (hQ : IsUnit Q.leadingCoeff) :
    IsEntire.polynomialHom Q ∣ IsEntire.polynomialHom P ↔ Q ∣ P := by
  refine ⟨?_, ?_⟩
  · set c := Ring.inverse Q.leadingCoeff
    have hc : c * Q.leadingCoeff = 1 := Ring.inverse_mul_cancel _ hQ
    set Q₁ : Polynomial R := Polynomial.C c * Q
    have hq₁ : Q₁.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one hc
    rintro ⟨⟨G, hG⟩, hPG⟩
    replace hG : G.IsEntire := IsEntire.mem_subring.mp hG
    have hPG' : (P : R⟦X⟧) = (Q₁ : R⟦X⟧) * (PowerSeries.C Q.leadingCoeff * G) := by
      have h1 : (P : R⟦X⟧) = (Q : R⟦X⟧) * G := by
        simpa only [Subring.coe_mul, IsEntire.coe_polynomialHom] using congrArg Subtype.val hPG
      have h2 : (Q₁ : R⟦X⟧) * PowerSeries.C Q.leadingCoeff = (Q : R⟦X⟧) := by
        calc (Q₁ : R⟦X⟧) * PowerSeries.C Q.leadingCoeff
            = PowerSeries.C (c * Q.leadingCoeff) * (Q : R⟦X⟧) := by
              simp only [Q₁, Polynomial.coe_mul, Polynomial.coe_C, map_mul]; ring
          _ = (Q : R⟦X⟧) := by rw [hc, map_one, one_mul]
      rw [h1, ← h2, mul_assoc]
    have hdiv := congrArg (fun F : R⟦X⟧ ↦ F.divByMonic Q₁) hPG'
    rw [PowerSeries.divByMonic_coe P hq₁,
      ((isEntire_C Q.leadingCoeff).mul hG).coe_mul_divByMonic_cancel_left hq₁] at hdiv
    have hPK : P = Q₁ * (P /ₘ Q₁) :=
      Polynomial.coe_inj.mp (by rw [Polynomial.coe_mul, hdiv, ← hPG'])
    exact ⟨Polynomial.C c * (P /ₘ Q₁), by simpa only [Q₁, mul_assoc, mul_left_comm] using hPK⟩
  · rintro ⟨K, rfl⟩
    exact ⟨IsEntire.polynomialHom K, map_mul IsEntire.polynomialHom Q K⟩

/-- Over a complete ultrametric norm-one ring, if `Q` has invertible leading coefficient, `Q`
divides `P` in the subring of entire power series, `P.natDegree ≤ Q.natDegree`, and `P` and `Q`
share a left-regular coefficient `P.coeff k = Q.coeff k`, then `P = Q`. -/
theorem eq_of_coe_dvd_of_natDegree_le {Q P : Polynomial R} (hQ : IsUnit Q.leadingCoeff)
    (hdvd : IsEntire.polynomialHom Q ∣ IsEntire.polynomialHom P)
    (hdeg : P.natDegree ≤ Q.natDegree) {k : ℕ} (hQk : IsLeftRegular (Q.coeff k))
    (hk : P.coeff k = Q.coeff k) :
    P = Q :=
  Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq hQ ((coe_subring_dvd_iff hQ).mp hdvd) hdeg hQk hk

end TauCeti.PowerSeries

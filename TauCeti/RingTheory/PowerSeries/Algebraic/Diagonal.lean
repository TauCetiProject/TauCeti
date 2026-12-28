/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.PowerSeries.Hadamard
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.Data.Fin.Sum
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.MvPowerSeries.MonomialChart
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne

/-!
# The diagonal of a rational power series in two variables is algebraic

Let `R` be a domain, of any characteristic, and let `F = ∑ a(i, j) xⁱ yʲ` be a power series over `R`
which is rational: `Q * F = P` for polynomials `P` and `Q ≠ 0` in `x` and `y`. This file proves that
the diagonal `∑ₙ a(n, n) Xⁿ` of `F` is algebraic over `R[X]`. For example, the diagonal of
`1 / (1 - x - y)` is the generating series `∑ₙ (2n).choose n Xⁿ` of the central binomial
coefficients. In characteristic `0` this example shows that the diagonal of a rational series need
not be rational; there, with more than two variables, it need not even be algebraic.

Stanley's proof, over a field of characteristic `0`, expands `F(s, t / s)` by partial fractions over
the field of Puiseux series in `t`. Here, over any field `K`, Weierstrass preparation over `K⟦t⟧`
takes the place of Puiseux's theorem. The homomorphism `s ↦ x`, `t ↦ x y` maps `K⟦t⟧⟦s⟧` into
`K⟦x, y⟧`, and the constant coefficient `G(0, t)` in `s` of a series `G(s, t)` is the diagonal of
its image. After multiplication by a power of `x`, the polynomials `P` and `Q` are images of
polynomials in `s` and `t`. Up to a power of `t`, the denominator is a product `g h`, where `g` is
monic in `s` with lower coefficients divisible by `t`, and `h` is a unit of `K⟦t⟧⟦s⟧`. The
coefficients of `g` and `h` are algebraic series in `t`, and `g` and `h` are coprime over the ring
of these series. In the resulting decomposition `c / h + b / g` of `F` with `deg b < deg g`, the
summand `b / g` has no monomials `xⁱ yʲ` with `j ≤ i`, so the diagonal of `F` is
`c(0, t) / h(0, t)`, which is algebraic. A domain is embedded into its fraction field.

## Main results

* `MvPowerSeries.isAlgebraic_diagonal_of_mul_eq`: over a domain, the diagonal of a rational power
  series in two variables is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  Example 6.3.2, pp. 194–195, and Theorem 6.3.3, p. 195.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 3.7, p. 103.

The theorem is also formalized, over a field and by another proof, through series in noncommuting
variables, in `EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean` of
AxiomMath/EnumerativeCombinatorics (<https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0, by Colin Defant). The example of the central
binomial coefficients, with its proof by Pascal's rule, is adapted from that file.
-/

public section

noncomputable section

open scoped Polynomial PowerSeries

namespace MvPowerSeries

/-! ### The chart `s ↦ x`, `t ↦ x y` -/

section Chart

variable {R : Type*} [CommRing R]

/-- The homomorphism `R⟦t⟧⟦s⟧ → R⟦x, y⟧` with `s ↦ x` and `t ↦ x y`. -/
private def chart : R⟦X⟧⟦X⟧ →ₐ[R] MvPowerSeries (Fin 2) R :=
  (TauCeti.monomialChartSubst 0 1).comp <|
    (renameEquiv R TauCeti.unitSumUnitEquivFinTwo).toAlgHom.comp
      (sumAlgEquiv R R Unit Unit).symm.toAlgHom

/-- The coefficient of `xⁱ yʲ` in the image of `G` under `chart` is the coefficient of `sⁱ⁻ʲ tʲ`
in `G` if `j ≤ i`, and `0` otherwise. -/
private theorem coeff_chart (G : R⟦X⟧⟦X⟧) (e : Fin 2 →₀ ℕ) :
    coeff e (chart G) =
      if e 1 ≤ e 0 then PowerSeries.coeff (e 1) (PowerSeries.coeff (e 0 - e 1) G) else 0 := by
  have h : e - Finsupp.single 0 (e 1) = Finsupp.equivMapDomain TauCeti.unitSumUnitEquivFinTwo
      ((Finsupp.single () (e 0 - e 1)).sumElim (Finsupp.single () (e 1))) := by
    ext i
    fin_cases i <;> simp
  have hG : coeff (e - Finsupp.single 0 (e 1))
      (renameEquiv R TauCeti.unitSumUnitEquivFinTwo ((sumAlgEquiv R R Unit Unit).symm G)) =
      PowerSeries.coeff (e 1) (PowerSeries.coeff (e 0 - e 1) G) := by
    rw [h, PowerSeries.coeff_def Finsupp.single_eq_same,
      PowerSeries.coeff_def Finsupp.single_eq_same, ← coeff_sumAlgEquiv_symm (R := R)]
    exact coeff_equivMapDomain_rename _ _ _
  rw [← hG]
  exact TauCeti.coeff_monomialChartSubst zero_ne_one _ e

private theorem chart_X : chart (PowerSeries.X : R⟦X⟧⟦X⟧) = X 0 := by
  have h : (sumAlgEquiv R R Unit Unit).symm (PowerSeries.X : R⟦X⟧⟦X⟧) = X (.inl ()) :=
    sumAlgEquiv_symm_X ()
  simp [chart, h]

private theorem chart_C_X : chart (PowerSeries.C PowerSeries.X : R⟦X⟧⟦X⟧) = X 0 * X 1 := by
  have h : (sumAlgEquiv R R Unit Unit).symm (PowerSeries.C PowerSeries.X : R⟦X⟧⟦X⟧) =
      X (.inr ()) := sumAlgEquiv_symm_C_X ()
  simp [chart, h]

/-- The diagonal of the image of `G(s, t)` under `chart` is `G(0, t)`. -/
private theorem diagonal_chart (G : R⟦X⟧⟦X⟧) :
    diagonal (chart G) = PowerSeries.constantCoeff G := by
  ext n
  simp [coeff_chart, Fin.sum_univ_two]

/-- Let `g` be a polynomial in `s` over `R⟦t⟧`, distinguished at `(t)`, and let `b` be a polynomial
in `s` of smaller degree. If `E * g(x, x y) = b(x, x y)`, then `E` contains no monomial `xⁱ yʲ` with
`j ≤ i`. -/
private theorem coeff_eq_zero_of_mul_chart_eq {g b : R⟦X⟧[X]}
    (hg : g.IsDistinguishedAt (Ideal.span {PowerSeries.X})) (hb : b.degree < g.degree)
    {E : MvPowerSeries (Fin 2) R} (h : E * chart (g : R⟦X⟧⟦X⟧) = chart (b : R⟦X⟧⟦X⟧))
    (e : Fin 2 →₀ ℕ) (he : e 1 ≤ e 0) : coeff e E = 0 := by
  classical
  -- Induct on the exponent of `y`, comparing the coefficients of `e + (deg g, 0)`.
  induction hn : e 1 using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  subst hn
  have key := congrArg (coeff (e + Finsupp.single 0 g.natDegree)) h
  rw [coeff_mul, Finset.sum_eq_single (e, Finsupp.single 0 g.natDegree)] at key
  · rw [coeff_chart, coeff_chart] at key
    have hb0 : b.coeff (e 0 + g.natDegree - e 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt <| hb.trans_le <|
        Polynomial.degree_le_natDegree.trans <| by exact_mod_cast (by lia)
    simpa [hg.monic, hb0] using key
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    dsimp only at huv ⊢
    have h0 : u 0 + v 0 = e 0 + g.natDegree := by simpa using DFunLike.congr_fun huv 0
    have h1 : u 1 + v 1 = e 1 := by simpa using DFunLike.congr_fun huv 1
    rw [coeff_chart, Polynomial.coeff_coe]
    split_ifs with hv
    swap
    · exact mul_zero _
    rcases lt_or_ge g.natDegree (v 0 - v 1) with hgt | hle
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, mul_zero]
    rcases Nat.eq_zero_or_pos (v 1) with hv1 | hv1
    · -- The coefficients of `g` other than the leading one have zero constant coefficient.
      have hlt : v 0 - v 1 < g.natDegree := by
        refine lt_of_le_of_ne hle fun heq ↦ hne ?_
        have hv' : v = Finsupp.single 0 g.natDegree := by
          ext i; fin_cases i <;> simp <;> lia
        rw [hv', add_left_inj] at huv
        rw [huv, hv']
      have := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (hg.mem hlt))
      rw [hv1, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hv1, this, mul_zero]
    · rw [ih (u 1) (by lia) u (by lia) rfl, zero_mul]
  · simp

/-- For a ring `A` of coefficients which are read as series in `t`, such as `R[t]`, the homomorphism
`A[s] → R⟦x, y⟧` with `s ↦ x` and `t ↦ x y`. -/
private def polyChart {A : Type*} [CommRing A] [Algebra A R⟦X⟧] :
    A[X] →+* MvPowerSeries (Fin 2) R :=
  (chart (R := R) : R⟦X⟧⟦X⟧ →+* MvPowerSeries (Fin 2) R).comp <|
    Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (algebraMap A R⟦X⟧))

private theorem polyChart_apply {A : Type*} [CommRing A] [Algebra A R⟦X⟧] (Q : A[X]) :
    polyChart Q = chart ((Q.map (algebraMap A R⟦X⟧) : R⟦X⟧[X]) : R⟦X⟧⟦X⟧) := (rfl)

private theorem polyChart_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra A R⟦X⟧] [Algebra B R⟦X⟧] [IsScalarTower A B R⟦X⟧] (Q : A[X]) :
    polyChart (R := R) (Q.map (algebraMap A B)) = polyChart Q := by
  rw [polyChart_apply, polyChart_apply, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

private theorem polyChart_X : polyChart (R := R) (A := R[X]) Polynomial.X = X 0 := by
  simp [polyChart_apply, chart_X]

private theorem polyChart_C_X :
    polyChart (R := R) (A := R[X]) (Polynomial.C Polynomial.X) = X 0 * X 1 := by
  simp [polyChart_apply, chart_C_X, PowerSeries.algebraMap_polynomial_powerSeries]

private theorem polyChart_C_C (r : R) : polyChart (Polynomial.C (Polynomial.C r)) = C r := by
  have h : (PowerSeries.C (PowerSeries.C r) : R⟦X⟧⟦X⟧) = algebraMap R R⟦X⟧⟦X⟧ r := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply]
  rw [polyChart_apply, Polynomial.map_C, PowerSeries.algebraMap_polynomial_powerSeries,
    Polynomial.coe_C, Polynomial.coe_C, h, AlgHom.commutes, algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- A polynomial `P(x, y)`, multiplied by a large enough power of `x`, is a polynomial in `x` and
`x y`. -/
private theorem exists_polyChart_eq (P : MvPolynomial (Fin 2) R) :
    ∃ (D : ℕ) (Q : R[X][X]), polyChart Q = X 0 ^ D * (P : MvPowerSeries (Fin 2) R) := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨0, .C (.C r), by simp [polyChart_C_C]⟩
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨D₁, Q₁, h₁⟩ := h₁
    obtain ⟨D₂, Q₂, h₂⟩ := h₂
    refine ⟨D₁ + D₂, .X ^ D₂ * Q₁ + .X ^ D₁ * Q₂, ?_⟩
    simp only [map_add, map_mul, map_pow, polyChart_X, h₁, h₂, MvPolynomial.coe_add]
    ring
  | mul_X P i h =>
    obtain ⟨D, Q, h⟩ := h
    fin_cases i
    · refine ⟨D, Q * .X, ?_⟩
      simp [polyChart_X, h, mul_assoc]
    · refine ⟨D + 1, Q * .C .X, ?_⟩
      simp only [map_mul, polyChart_C_X, h, MvPolynomial.coe_mul, MvPolynomial.coe_X]
      simp only [Fin.mk_one]
      ring

end Chart

/-! ### Factorization over the algebraic series -/

section Factorization

variable {K : Type*} [Field K]

variable (K) in
/-- The ring of algebraic power series over `K`. -/
private abbrev AlgSeries : Subalgebra K[X] K⟦X⟧ := Subalgebra.algebraicClosure K[X] K⟦X⟧

private instance : IsLocalHom (algebraMap (AlgSeries K) K⟦X⟧) where
  map_nonunit a ha := .of_mul_eq_one ⟨(a : K⟦X⟧)⁻¹, PowerSeries.isAlgebraic_inv a.property⟩ <|
    Subtype.ext <| PowerSeries.mul_inv_cancel _ (ha.map PowerSeries.constantCoeff).ne_zero

/-- **Weierstrass preparation over the algebraic series.** A polynomial `Q ∈ K[t][s]` with
`Q(s, 0) ≠ 0` is a product `g h` of coprime polynomials in `s` whose coefficients are algebraic
series in `t`, such that `g` is distinguished at `(t)` and `h` is a unit of `K⟦t⟧⟦s⟧`. -/
private theorem exists_isDistinguishedAt_mul_eq {Q : K[X][X]} (hQ : ∃ i, (Q.coeff i).coeff 0 ≠ 0) :
    ∃ g h : (AlgSeries K)[X],
      (g.map (algebraMap (AlgSeries K) K⟦X⟧)).IsDistinguishedAt (Ideal.span {PowerSeries.X}) ∧
      IsUnit ((h.map (algebraMap (AlgSeries K) K⟦X⟧) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧) ∧
      g * h = Q.map (algebraMap K[X] (AlgSeries K)) ∧ IsCoprime g h := by
  set ι := algebraMap (AlgSeries K) K⟦X⟧
  have hι : Function.Injective ι := Subtype.val_injective
  set Q' : K⟦X⟧[X] := Q.map (algebraMap K[X] K⟦X⟧) with hQ'
  have hmap : (Q.map (algebraMap K[X] (AlgSeries K))).map ι = Q' := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have : IsAdicComplete (IsLocalRing.maximalIdeal K⟦X⟧) K⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  have hres : PowerSeries.map (IsLocalRing.residue K⟦X⟧) (Q' : K⟦X⟧⟦X⟧) ≠ 0 := by
    obtain ⟨i, hi⟩ := hQ
    refine fun h ↦ hi ?_
    have := congrArg (PowerSeries.coeff i) h
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, map_zero, IsLocalRing.residue_eq_zero_iff,
      PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at this
    simpa [hQ', PowerSeries.algebraMap_polynomial_powerSeries] using this
  obtain ⟨g, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hres
  have hg := H.isDistinguishedAt
  -- The unit factor `h` is a polynomial.
  obtain ⟨h, rfl⟩ : ∃ h' : K⟦X⟧[X], h = h' := by
    obtain ⟨h', hh'⟩ := hg.coe_dvd_coe_iff.mp ⟨h, H.eq_mul⟩
    refine ⟨h', mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr hg.monic.ne_zero) ?_⟩
    rw [← H.eq_mul, hh', Polynomial.coe_mul]
  have hgh : Q' = g * h := Polynomial.coe_injective _ (by simpa using H.eq_mul)
  -- The coefficients of `g`, and hence those of `h`, are algebraic.
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  obtain ⟨g, rfl, -, hg₀⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ι)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦
      ⟨⟨_, hg.monic.isAlgebraic_coeff_of_dvd hQ0 ⟨h, hgh⟩ i⟩, rfl⟩) hg.monic
  obtain ⟨h₀, hh₀⟩ : g ∣ Q.map (algebraMap K[X] (AlgSeries K)) :=
    (Polynomial.map_dvd_map ι hι hg₀).mp ⟨h, by rw [hmap, hgh]⟩
  obtain rfl : h = h₀.map ι := by
    rw [← hmap, hh₀, Polynomial.map_mul] at hgh
    exact (mul_left_cancel₀ hg.monic.ne_zero hgh).symm
  refine ⟨g, h₀, by rwa [← PowerSeries.maximalIdeal_eq_span_X], H.isUnit, hh₀.symm, ?_⟩
  -- The resultant of `g` and `h` is a unit of `K⟦t⟧`, hence of the ring of algebraic series.
  have hu := hg.isUnit_resultant_of_isUnit_coeff_zero (Q := h₀.map ι)
    (IsAdicComplete.le_jacobson _) (by simpa using H.isUnit.map PowerSeries.constantCoeff)
  rw [← Polynomial.isUnit_resultant_iff_isCoprime hg₀]
  refine IsUnit.of_map ι _ ?_
  rwa [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map] at hu

end Factorization

/-! ### Diagonals of rational series -/

section Field

variable {K : Type*} [Field K]

/-- The diagonal of `F` is algebraic if `F(x, y) Q(x, x y) = P(x, x y)` for polynomials `P(s, t)`
and `Q(s, t)` with `Q(s, 0) ≠ 0`. -/
private theorem isAlgebraic_diagonal_of_polyChart_mul_eq {F : MvPowerSeries (Fin 2) K}
    {P Q : K[X][X]} (hQ : ∃ i, (Q.coeff i).coeff 0 ≠ 0) (hF : polyChart Q * F = polyChart P) :
    IsAlgebraic K[X] (diagonal F) := by
  obtain ⟨g, h, hg, hh, hgh, u, v, huv⟩ := exists_isDistinguishedAt_mul_eq hQ
  set ι := algebraMap (AlgSeries K) K⟦X⟧
  have hι : Function.Injective ι := Subtype.val_injective
  have hg₀ : g.Monic := Polynomial.monic_of_injective hι hg.monic
  obtain ⟨b, c, hb, hP⟩ : ∃ b c : (AlgSeries K)[X],
      b.degree < g.degree ∧ c * g + b * h = P.map (algebraMap K[X] (AlgSeries K)) := by
    set P₀ := P.map (algebraMap K[X] (AlgSeries K))
    exact ⟨(P₀ * v) %ₘ g, P₀ * u + (P₀ * v) /ₘ g * h, Polynomial.degree_modByMonic_lt _ hg₀,
      by linear_combination P₀ * huv + h * (P₀ * v).modByMonic_add_div g⟩
  obtain ⟨w, hw⟩ := hh.exists_right_inv
  have hw' : polyChart h * chart w = 1 := by rw [polyChart_apply, ← map_mul, hw, map_one]
  rw [← polyChart_map (B := AlgSeries K) Q, ← polyChart_map (B := AlgSeries K) P, ← hgh, ← hP,
    map_mul, map_add, map_mul, map_mul] at hF
  -- The series `F - c / h` does not contribute to the diagonal.
  have hE := coeff_eq_zero_of_mul_chart_eq (E := F - polyChart c * chart w) (b := b.map ι) hg
    (by simpa only [Polynomial.degree_map_eq_of_injective hι] using hb) (by
      rw [← polyChart_apply, ← polyChart_apply]
      linear_combination chart w * hF - (polyChart g * F - polyChart b) * hw')
  have hdiag : diagonal F = c.coeff 0 * PowerSeries.constantCoeff w := by
    have h0 : diagonal F = diagonal (chart (((c.map ι : K⟦X⟧[X]) : K⟦X⟧⟦X⟧) * w)) := by
      ext n
      rw [map_mul, ← polyChart_apply, coeff_diagonal, coeff_diagonal, ← sub_eq_zero, ← map_sub]
      exact hE _ (by simp [Fin.sum_univ_two])
    rw [h0, diagonal_chart, map_mul]
    simp [ι]
  have hw0 : PowerSeries.constantCoeff w = (h.coeff 0 : K⟦X⟧)⁻¹ := by
    have h1 : (h.coeff 0 : K⟦X⟧) * PowerSeries.constantCoeff w = 1 := by
      simpa [ι] using congrArg PowerSeries.constantCoeff hw
    have h2 : PowerSeries.constantCoeff (h.coeff 0 : K⟦X⟧) ≠ 0 :=
      ((IsUnit.of_mul_eq_one _ h1).map PowerSeries.constantCoeff).ne_zero
    rw [PowerSeries.eq_inv_iff_mul_eq_one h2, mul_comm, h1]
  rw [hdiag, hw0]
  exact (c.coeff 0).property.mul (PowerSeries.isAlgebraic_inv (h.coeff 0).property)

/-- The diagonal theorem `isAlgebraic_diagonal_of_mul_eq` over a field. -/
private theorem isAlgebraic_diagonal_of_mul_eq_of_field {F : MvPowerSeries (Fin 2) K}
    {P Q : MvPolynomial (Fin 2) K} (hQ : Q ≠ 0) (h : (Q : MvPowerSeries (Fin 2) K) * F = P) :
    IsAlgebraic K[X] (diagonal F) := by
  obtain ⟨D₁, Q₁, hQ₁⟩ := exists_polyChart_eq Q
  obtain ⟨D₂, P₂, hP₂⟩ := exists_polyChart_eq P
  have hQ₁0 : Q₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, mul_eq_zero, MvPolynomial.coe_eq_zero_iff] at hQ₁
    exact hQ₁.elim (pow_ne_zero _ (X_ne_zero _)) hQ
  -- Divide `Q₁` by the largest power of `t`.
  have hprime : Prime (Polynomial.C Polynomial.X : K[X][X]) :=
    Polynomial.prime_C_iff.mpr Polynomial.prime_X
  obtain ⟨S, hS, hXS⟩ :=
    (FiniteMultiplicity.of_prime_left hprime hQ₁0).exists_eq_pow_mul_and_not_dvd
  set m := multiplicity (Polynomial.C Polynomial.X : K[X][X]) Q₁
  rw [Polynomial.C_dvd_iff_dvd_coeff, not_forall] at hXS
  obtain ⟨i, hi⟩ := hXS
  have key := isAlgebraic_diagonal_of_polyChart_mul_eq (F := (∏ i, X i) ^ m * F)
    (P := Polynomial.X ^ D₁ * P₂) (Q := Polynomial.X ^ D₂ * S)
    ⟨i + D₂, by rwa [Polynomial.coeff_X_pow_mul, Ne, ← Polynomial.X_dvd_iff]⟩ (by
      rw [hS, map_mul, map_pow, polyChart_C_X] at hQ₁
      simp only [map_mul, map_pow, polyChart_X, hP₂, Fin.prod_univ_two, ← h]
      linear_combination X 0 ^ D₂ * F * hQ₁)
  rw [diagonal_prod_X_pow_mul] at key
  refine .of_smul (y := (Polynomial.X ^ m : K[X])) (mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero m Polynomial.X_ne_zero)) ?_
  simpa [Algebra.smul_def, PowerSeries.algebraMap_polynomial_powerSeries] using key

end Field

/-- **The diagonal of a rational series in two variables is algebraic.** Let `R` be a domain, of any
characteristic, and let `F` be a power series in two variables over `R` with `Q * F = P` for
polynomials `P` and `Q ≠ 0`. Then the diagonal `∑ₙ a(n, n) Xⁿ` of `F = ∑ a(i, j) xⁱ yʲ` is algebraic
over `R[X]`. The constant coefficient of `Q` may be zero. -/
theorem isAlgebraic_diagonal_of_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {F : MvPowerSeries (Fin 2) R} {P Q : MvPolynomial (Fin 2) R} (hQ : Q ≠ 0)
    (h : (Q : MvPowerSeries (Fin 2) R) * F = P) : IsAlgebraic R[X] (diagonal F) := by
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R (FractionRing R)
  rw [← PowerSeries.isAlgebraic_map_algebraMap_iff (S := FractionRing R), map_diagonal]
  exact isAlgebraic_diagonal_of_mul_eq_of_field (P := P.map φ) (Q := Q.map φ)
    ((MvPolynomial.map_injective φ hφ).ne_iff' (map_zero _) |>.mpr hQ)
    (by rw [MvPolynomial.coe_map, MvPolynomial.coe_map, ← map_mul, h])

/-! ### Example: central binomial coefficients -/

section Example

variable (R : Type*) [CommRing R]

/-- The series `∑ (i + j).choose i xⁱ yʲ`. -/
private def chooseSeries : MvPowerSeries (Fin 2) R := fun e ↦ ((e 0 + e 1).choose (e 0) : R)

private theorem coeff_chooseSeries (e : Fin 2 →₀ ℕ) :
    coeff e (chooseSeries R) = ((e 0 + e 1).choose (e 0) : R) := (rfl)

/-- Pascal's rule says that `(1 - x - y) ∑ (i + j).choose i xⁱ yʲ = 1`. -/
private theorem one_sub_X_sub_X_mul_chooseSeries : (1 - X 0 - X 1) * chooseSeries R = 1 := by
  classical
  ext e
  have he : e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by simp [Finsupp.ext_iff, Fin.forall_fin_two]
  simp only [sub_mul, one_mul, map_sub, X, coeff_monomial_mul, coeff_chooseSeries, coeff_one,
    Finsupp.single_le_iff, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, he]
  rcases e 0 with _ | a <;> rcases e 1 with _ | b
  · simp
  · simp
  · simp
  simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right, one_ne_zero,
    tsub_zero, zero_ne_one, Nat.add_eq_zero_iff, and_false]
  rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by lia, Nat.choose_succ_succ',
    show a + 1 + b = a + (b + 1) by lia]
  push_cast
  ring

/-- The generating series of the central binomial coefficients is the diagonal of
`1 / (1 - x - y)`, so it is algebraic over every domain. -/
example [IsDomain R] : IsAlgebraic R[X] (PowerSeries.mk fun n ↦ (n.centralBinom : R)) := by
  have h : diagonal (chooseSeries R) = PowerSeries.mk fun n ↦ (n.centralBinom : R) := by
    ext n
    simp [coeff_chooseSeries, Fin.sum_univ_two, Nat.centralBinom, two_mul]
  rw [← h]
  refine isAlgebraic_diagonal_of_mul_eq (P := 1) (Q := 1 - .X 0 - .X 1) (fun h0 ↦ ?_) ?_
  · simpa using congrArg MvPolynomial.constantCoeff h0
  · rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_sub]
    simpa using one_sub_X_sub_X_mul_chooseSeries R

end Example

end MvPowerSeries

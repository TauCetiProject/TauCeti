/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.MvPowerSeries.Rational
public import TauCeti.RingTheory.PowerSeries.Hadamard
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.MvPowerSeries.MonomialChart
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.Polynomial.DegreeLT
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Algebraic.Weierstrass
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.CentralBinom

/-!
# The diagonal of a rational power series in two variables is algebraic

Let `R` be a domain, of any characteristic, and let `F = ∑ a(i, j) xⁱ yʲ` be a power series over `R`
which is rational (`MvPowerSeries.IsRational`): `Q * F = P` for polynomials `P` and `Q ≠ 0` in `x`
and `y`. This file proves that the diagonal `∑ₙ a(n, n) Xⁿ` of `F` is algebraic over `R[X]`. For
example, the diagonal of `1 / (1 - x - y)` is the generating series `y = ∑ₙ (2n).choose n Xⁿ` of
the central binomial coefficients (`MvPowerSeries.diagonal_eq_mk_centralBinom_of_mul_eq_one`), which
satisfies `(1 - 4X) y² = 1` (`PowerSeries.one_sub_four_mul_X_mul_mk_centralBinom_sq`). In
characteristic `0` this example shows that the diagonal of a rational series need not be rational;
there, with more than two variables, it need not even be algebraic. In characteristic `2` the same
diagonal is `1`, and in characteristic `3` it satisfies `(1 - X) y² = 1`. The diagonal of
`1 / (1 - x y)` is the rational series `1 / (1 - X)`.

Stanley's proof, over a field of characteristic `0`, expands `F(s, t / s)` by partial fractions over
the field of Puiseux series in `t`. Here, over any field `K`, Weierstrass preparation over `K⟦t⟧`
takes the place of Puiseux's theorem. The homomorphism `s ↦ x`, `t ↦ x y` maps `K⟦t⟧⟦s⟧` into
`K⟦x, y⟧`, and the constant coefficient `G(0, t)` in `s` of a series `G(s, t)` is the diagonal of
its image. After multiplication by a power of `x`, the polynomials `P` and `Q` are images of
polynomials in `s` and `t`. The denominator is `tᵐ g h`, where `g` is monic in `s` with lower
coefficients divisible by `t`, and `h` is a unit of `K⟦t⟧⟦s⟧`. The coefficients of `g` and `h` are
algebraic series in `t`, and `g` and `h` are coprime over the ring of these series
(`PowerSeries.exists_isDistinguishedAt_mul_eq`). This gives a decomposition `c / h + b / g` of
`(x y)ᵐ F` with `deg b < deg g`, in which the summand `b / g` has no monomials `xⁱ yʲ` with `j ≤ i`.
So `tᵐ` times the diagonal of `F`, which is the diagonal of `(x y)ᵐ F`, is `c(0, t) / h(0, t)`. This
is algebraic, and hence so is the diagonal of `F`. A domain is embedded into its fraction field.

## Main results

* `MvPowerSeries.IsRational.isAlgebraic_diagonal`: over a domain, the diagonal of a rational power
  series in two variables is algebraic.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  Example 6.3.2, pp. 194–195, and Theorem 6.3.3, p. 195.
* S. Melczer, *An Invitation to Analytic Combinatorics*, Springer, 2021, Proposition 3.7, p. 103.

The route through Weierstrass preparation is that of B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>, commit `8341dccc7961c058876b8a833a1184b43e45faef`, Apache
2.0), files `COMB/DFinite/Diagonal.lean` and `COMB/DFinite/IteratedPowerSeries.lean`, where the
theorem is proved over a field as `COMB.MvPowerSeries.isAlgebraic_diagonal_of_mul_eq`. That proof
decomposes the numerator as `g c + h b` twice, over `K⟦t⟧` by Weierstrass division and over the
fraction field of the ring of algebraic series by a Bézout identity, and compares the results. Here
`g` and `h` are coprime over the ring of algebraic series itself, since their resultant is a unit,
and there is one decomposition, over that ring.

The theorem is also formalized, over a field and by another proof, through series in noncommuting
variables, in `EnumerativeCombinatorics/AlgebraicSeries/Diagonal.lean` of
AxiomMath/EnumerativeCombinatorics (<https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache 2.0, by Colin Defant). The example of the central
binomial coefficients is taken from that file.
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
  simpa [polyChart_apply, PowerSeries.algebraMap_apply] using
    (chart.commutes r).trans algebraMap_apply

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

/-! ### Diagonals of rational series -/

section Field

variable {K : Type*} [Field K]

variable (K) in
/-- The ring of algebraic power series over `K`. -/
private abbrev AlgSeries : Subalgebra K[X] K⟦X⟧ := Subalgebra.algebraicClosure K[X] K⟦X⟧

/-- The diagonal of `F` is algebraic if `F(x, y) Q(x, x y) = P(x, x y)` for polynomials `P(s, t)`
and `Q(s, t)` with `Q(s, 0) ≠ 0`. -/
private theorem isAlgebraic_diagonal_of_polyChart_mul_eq {F : MvPowerSeries (Fin 2) K}
    {P Q : K[X][X]} (hQ : ∃ i, (Q.coeff i).coeff 0 ≠ 0) (hF : polyChart Q * F = polyChart P) :
    IsAlgebraic K[X] (diagonal F) := by
  obtain ⟨g, h, hg, hh, hgh, u, v, huv⟩ := PowerSeries.exists_isDistinguishedAt_mul_eq
    (Q := Q.map (algebraMap K[X] (AlgSeries K))) <| hQ.imp fun i hi ↦ by
      simpa [PowerSeries.algebraMap_polynomial_powerSeries] using hi
  set ι := algebraMap (AlgSeries K) K⟦X⟧
  have hι : Function.Injective ι := Subtype.val_injective
  have hg₀ : g.Monic := Polynomial.monic_of_injective hι hg.monic
  obtain ⟨b, c, hb, hP⟩ : ∃ b c : (AlgSeries K)[X],
      b.degree < g.degree ∧ g * c + h * b = P.map (algebraMap K[X] (AlgSeries K)) :=
    ⟨_, _, Polynomial.degree_modByMonic_lt _ hg₀,
      (hg₀.mul_add_mul_eq_iff huv (Polynomial.modByMonic_mem_degreeLT hg₀ _)).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨w, hw⟩ := hh.exists_right_inv
  have hw' : polyChart h * chart w = 1 := by rw [polyChart_apply, ← map_mul, hw, map_one]
  rw [← polyChart_map (B := AlgSeries K) Q, ← polyChart_map (B := AlgSeries K) P, ← hgh,
    ← hP] at hF
  simp only [map_mul, map_add] at hF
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

/-- The diagonal theorem `MvPowerSeries.IsRational.isAlgebraic_diagonal` over a field. -/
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
characteristic, and let `F` be a rational power series in two variables over `R`, so that
`Q * F = P` for polynomials `P` and `Q ≠ 0` (`MvPowerSeries.isRational_iff_exists_ne_zero`), where
the constant coefficient of `Q` may be zero. Then the diagonal `∑ₙ a(n, n) Xⁿ` of
`F = ∑ a(i, j) xⁱ yʲ` is algebraic over `R[X]`. -/
theorem IsRational.isAlgebraic_diagonal {R : Type*} [CommRing R] [IsDomain R]
    {F : MvPowerSeries (Fin 2) R} (hF : IsRational F) : IsAlgebraic R[X] (diagonal F) := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_iff_exists_ne_zero.mp hF
  let φ := algebraMap R (FractionRing R)
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R (FractionRing R)
  rw [← PowerSeries.isAlgebraic_map_algebraMap_iff (S := FractionRing R), map_diagonal]
  exact isAlgebraic_diagonal_of_mul_eq_of_field (P := P.map φ) (Q := Q.map φ)
    ((MvPolynomial.map_injective φ hφ).ne_iff' (map_zero _) |>.mpr hQ)
    (by rw [MvPolynomial.coe_map, MvPolynomial.coe_map, ← map_mul, h])

/-! ### Examples -/

section Examples

/-- The diagonal of `(1 - x - y)⁻¹` is algebraic over every domain, by the diagonal theorem. -/
example {R : Type*} [CommRing R] [IsDomain R] {F : MvPowerSeries (Fin 2) R}
    (h : (1 - (X 0 + X 1)) * F = 1) : IsAlgebraic R[X] (diagonal F) := by
  refine IsRational.isAlgebraic_diagonal <| isRational_iff_exists_ne_zero.mpr
    ⟨1, 1 - (.X 0 + .X 1), fun h0 ↦ ?_, by simpa using h⟩
  simpa using congrArg MvPolynomial.constantCoeff h0

/-- Explicitly, the diagonal `y = ∑ₙ (2n).choose n Xⁿ` of `(1 - x - y)⁻¹` satisfies
`(1 - 4X) y² = 1` over every commutative ring; in characteristic `0` it is not rational. -/
example {R : Type*} [CommRing R] {F : MvPowerSeries (Fin 2) R}
    (h : (1 - (X 0 + X 1)) * F = 1) : (1 - 4 * PowerSeries.X) * diagonal F ^ 2 = 1 := by
  rw [diagonal_eq_mk_centralBinom_of_mul_eq_one h]
  exact PowerSeries.one_sub_four_mul_X_mul_mk_centralBinom_sq R

/-- In characteristic `2` the diagonal of `(1 - x - y)⁻¹` is `1`, since `(2n).choose n` is even for
`n ≥ 1`. -/
example {F : MvPowerSeries (Fin 2) (ZMod 2)} (h : (1 - (X 0 + X 1)) * F = 1) :
    diagonal F = 1 := by
  rw [diagonal_eq_mk_centralBinom_of_mul_eq_one h]
  ext (_ | n)
  · simp
  · simpa [ZMod.natCast_eq_zero_iff] using Nat.two_dvd_centralBinom_succ n

/-- In characteristic `3` the diagonal `y` of `(1 - x - y)⁻¹` satisfies `(1 - X) y² = 1`. -/
example {F : MvPowerSeries (Fin 2) (ZMod 3)} (h : (1 - (X 0 + X 1)) * F = 1) :
    (1 - PowerSeries.X) * diagonal F ^ 2 = 1 := by
  have h4 : (4 : (ZMod 3)⟦X⟧) = 1 := by
    rw [← map_ofNat PowerSeries.C 4, show (4 : ZMod 3) = 1 from rfl, map_one]
  rw [diagonal_eq_mk_centralBinom_of_mul_eq_one h]
  simpa [h4] using PowerSeries.one_sub_four_mul_X_mul_mk_centralBinom_sq (ZMod 3)

/-- The diagonal of `(1 - x - y - x y)⁻¹`, the generating series `1 + 3X + 13X² + ⋯` of the
central Delannoy numbers, is algebraic over every domain. -/
example {R : Type*} [CommRing R] [IsDomain R] {F : MvPowerSeries (Fin 2) R}
    (h : (1 - (X 0 + X 1 + X 0 * X 1)) * F = 1) : IsAlgebraic R[X] (diagonal F) := by
  refine IsRational.isAlgebraic_diagonal <| isRational_iff_exists_ne_zero.mpr
    ⟨1, 1 - (.X 0 + .X 1 + .X 0 * .X 1), fun h0 ↦ ?_, by simpa using h⟩
  simpa using congrArg MvPolynomial.constantCoeff h0

/-- A rational diagonal: the diagonal of `(1 - x y)⁻¹` is `(1 - X)⁻¹`. -/
example {R : Type*} [CommRing R] {F : MvPowerSeries (Fin 2) R} (h : (1 - X 0 * X 1) * F = 1) :
    (1 - PowerSeries.X) * diagonal F = 1 := by
  have hs : PowerSeries.HasSubst (X 0 * X 1 : MvPowerSeries (Fin 2) R) :=
    .of_constantCoeff_zero (by simp)
  have hG : (1 - X 0 * X 1) *
      (PowerSeries.mk 1 : R⟦X⟧).subst (X 0 * X 1 : MvPowerSeries (Fin 2) R) = 1 := by
    have := congrArg (PowerSeries.substAlgHom hs) (PowerSeries.mk_one_mul_one_sub_eq_one R)
    rw [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X, PowerSeries.coe_substAlgHom] at this
    simpa [mul_comm] using this
  rw [(IsUnit.of_mul_eq_one _ hG).mul_left_cancel (h.trans hG.symm), diagonal_subst_X_mul_X,
    mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

end Examples

end MvPowerSeries

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Rational
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# The value of a rational power series

A multivariate power series `F` over a commutative ring `R` is rational if `Q * F = P` for
polynomials `P` and `Q` such that `Q` is not a zero divisor. Generating functions of lattice points
in rational cones are of this form. The presentation is not unique, but the fraction `P / Q` is:
it is *the value* of `F` as a rational function, an element of `FractionRing (MvPolynomial σ R)`.
Identities that cannot be stated for the power series themselves, such as reciprocity theorems
relating `F(x)` and `F(1/x)`, are identities between their values. For one variable over a field,
the value is `PowerSeries.IsRational.ratFunc`, an element of `RatFunc K`.

Taking values is compatible with the ring operations. It is injective over a domain and over a
noetherian ring, where a polynomial that is not a zero divisor among polynomials is not one among
power series. Over an arbitrary commutative ring such a polynomial can become a zero divisor, and
then a nonzero rational series has the value `0`.

## Main definitions

* `MvPowerSeries.IsRational.frac`: the value of a rational power series, a rational function.
* `MvPowerSeries.fracAlgHom`: taking values, as a homomorphism of `R`-algebras on the subalgebra of
  rational power series.

## Main results

* `MvPowerSeries.IsRational.algebraMap_mul_frac`: if `Q * F = P` for polynomials `P` and `Q`, then
  `Q` times the value of `F` is `P`.
* `MvPowerSeries.IsRational.frac_eq_div_iff`: over a domain and for `Q ≠ 0`, the value of `F` is
  `P / Q` if and only if `Q * F = P`.
* `MvPowerSeries.IsRational.frac_add`, `MvPowerSeries.IsRational.frac_mul`,
  `MvPowerSeries.IsRational.frac_coe`: the values of sums, products and polynomials.
* `MvPowerSeries.IsRational.frac_inj`, `MvPowerSeries.IsRational.frac_inj_of_isNoetherianRing`: over
  a domain or a noetherian ring, a rational series is determined by its value.
* `MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div`: if `F * B = A` with `B ≠ 0`, then the other
  presentations `F * B' = A'` with `B' ≠ 0` are exactly those with `A' / B' = A / B` in any field
  of fractions of the polynomial ring.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.2 (rational functions and their expansions as power series).
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/PPartition/Reciprocity.lean`: the independence of the presentation and
  the additivity of the value are adapted from `IsPresentation.ratFunc_eq` and
  `IsPresentation.ratFunc_eq_sum` there, which treat denominators with constant coefficient `1`
  over `ℤ`.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] {F G : MvPowerSeries σ R}

/-- **The value of a power series as a rational function does not depend on the presentation**: if
`F * B = A` for polynomials `A` and `B ≠ 0`, then for polynomials `A'` and `B' ≠ 0`, `F * B' = A'`
holds exactly when `A' / B' = A / B` in a field of fractions `K` of the polynomial ring. -/
theorem mul_coe_eq_coe_iff_div_eq_div (K : Type*) [Field K] [Algebra (MvPolynomial σ R) K]
    [IsFractionRing (MvPolynomial σ R) K] {A B A' B' : MvPolynomial σ R}
    (h : F * B = A) (hB : B ≠ 0) (hB' : B' ≠ 0) :
    F * B' = A' ↔
      algebraMap (MvPolynomial σ R) K A' / algebraMap _ K B' =
        algebraMap _ K A / algebraMap _ K B := by
  have hinj := IsFractionRing.injective (MvPolynomial σ R) K
  -- The polynomial ring embeds in a field, and `R` in the polynomial ring, so `R` is a domain.
  have : IsDomain R := Function.Injective.isDomain
    ((algebraMap (MvPolynomial σ R) K).comp MvPolynomial.C)
    (hinj.comp (MvPolynomial.C_injective σ R))
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).2 hB') ((map_ne_zero_iff _ hinj).2 hB),
    ← map_mul, ← map_mul, hinj.eq_iff, ← MvPolynomial.coe_inj, MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, ← h, mul_right_comm,
    mul_left_inj' (MvPolynomial.coe_eq_zero_iff.not.2 hB), eq_comm]

namespace IsRational

/-- All presentations of a rational series `F` have the same fraction. -/
private theorem exists_forall_algebraMap_mul_eq (hF : IsRational F) :
    ∃ x : FractionRing (MvPolynomial σ R), ∀ P Q : MvPolynomial σ R,
      (Q : MvPowerSeries σ R) * F = P → algebraMap _ _ Q * x = algebraMap _ _ P := by
  obtain ⟨P₀, Q₀, hQ₀, h₀⟩ := isRational_def.1 hF
  refine ⟨IsLocalization.mk' _ P₀ ⟨Q₀, hQ₀⟩, fun P Q h ↦ ?_⟩
  have hP : Q * P₀ = P * Q₀ := by
    rw [← MvPolynomial.coe_inj, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← h, ← h₀]
    ring
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, hP]

/-- The value of a rational power series `F`: the fraction `P / Q` for polynomials `P` and `Q` with
`Q * F = P` and `Q` not a zero divisor. It does not depend on the choice of `P` and `Q`
(`MvPowerSeries.IsRational.frac_eq_of_mul_eq`). -/
noncomputable def frac (hF : IsRational F) : FractionRing (MvPolynomial σ R) :=
  (exists_forall_algebraMap_mul_eq hF).choose

/-- If `Q * F = P` for polynomials `P` and `Q`, then `Q` times the value of `F` is `P`. Here `Q`
may be a zero divisor. -/
theorem algebraMap_mul_frac (hF : IsRational F) {P Q : MvPolynomial σ R}
    (h : (Q : MvPowerSeries σ R) * F = P) :
    algebraMap _ (FractionRing (MvPolynomial σ R)) Q * hF.frac = algebraMap _ _ P :=
  (exists_forall_algebraMap_mul_eq hF).choose_spec P Q h

/-- The value of a rational series `F` with `Q * F = P`, where `Q` is not a zero divisor, is the
only rational function `x` with `Q * x = P`. -/
theorem frac_eq_of_mul_eq (hF : IsRational F) {P Q : MvPolynomial σ R}
    (hQ : Q ∈ nonZeroDivisors (MvPolynomial σ R)) (h : (Q : MvPowerSeries σ R) * F = P)
    {x : FractionRing (MvPolynomial σ R)} (hx : algebraMap _ _ Q * x = algebraMap _ _ P) :
    hF.frac = x :=
  (IsLocalization.map_units _ ⟨Q, hQ⟩).mul_left_cancel ((hF.algebraMap_mul_frac h).trans hx.symm)

/-! ### Compatibility with the ring operations

The simp lemmas for sums, products and so on have the rationality of the operands as side
conditions, so `simp` needs the proofs of rationality as arguments. -/

/-- The value of a polynomial is the polynomial. -/
@[simp]
theorem frac_coe {p : MvPolynomial σ R} (hp : IsRational (p : MvPowerSeries σ R)) :
    hp.frac = algebraMap _ _ p :=
  hp.frac_eq_of_mul_eq (P := p) (one_mem _) (by simp) (by simp)

/-- The value of a constant power series is the constant rational function. -/
@[simp]
theorem frac_C {c : R} (hc : IsRational (C c : MvPowerSeries σ R)) :
    hc.frac = algebraMap (MvPolynomial σ R) _ (MvPolynomial.C c) := by
  simp only [← MvPolynomial.coe_C, frac_coe]

/-- The value of a variable is the variable. -/
@[simp]
theorem frac_X {i : σ} (hi : IsRational (X i : MvPowerSeries σ R)) :
    hi.frac = algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i) := by
  simp only [← MvPolynomial.coe_X, frac_coe]

/-- The value of the series `0` is `0`. -/
@[simp]
theorem frac_zero (h : IsRational (0 : MvPowerSeries σ R)) : h.frac = 0 := by
  simp only [← MvPolynomial.coe_zero, frac_coe, map_zero]

/-- The value of the series `1` is `1`. -/
@[simp]
theorem frac_one (h : IsRational (1 : MvPowerSeries σ R)) : h.frac = 1 := by
  simp only [← MvPolynomial.coe_one, frac_coe, map_one]

/-- The value of a sum of rational series is the sum of their values. -/
@[simp]
theorem frac_add (hF : IsRational F) (hG : IsRational G) :
    (hF.add hG).frac = hF.frac + hG.frac := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_def.1 hF
  obtain ⟨P', Q', hQ', h'⟩ := isRational_def.1 hG
  refine frac_eq_of_mul_eq _ (P := P * Q' + Q * P') (mul_mem hQ hQ') ?_ ?_
  · push_cast
    linear_combination (Q' : MvPowerSeries σ R) * h + (Q : MvPowerSeries σ R) * h'
  · simp only [map_add, map_mul]
    linear_combination algebraMap _ _ Q' * hF.algebraMap_mul_frac h +
      algebraMap _ _ Q * hG.algebraMap_mul_frac h'

/-- The value of a product of rational series is the product of their values. -/
@[simp]
theorem frac_mul (hF : IsRational F) (hG : IsRational G) :
    (hF.mul hG).frac = hF.frac * hG.frac := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_def.1 hF
  obtain ⟨P', Q', hQ', h'⟩ := isRational_def.1 hG
  refine frac_eq_of_mul_eq _ (P := P * P') (mul_mem hQ hQ') ?_ ?_
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, mul_mul_mul_comm, h, h']
  · rw [map_mul, map_mul, mul_mul_mul_comm, hF.algebraMap_mul_frac h, hG.algebraMap_mul_frac h']

end IsRational

variable (σ R) in
/-- Taking the value of a rational power series, as a homomorphism of `R`-algebras from the
subalgebra of rational series to the rational functions. -/
noncomputable def fracAlgHom : rationalSubalgebra σ R →ₐ[R] FractionRing (MvPolynomial σ R) where
  toFun F := (mem_rationalSubalgebra.1 F.property).frac
  map_one' := IsRational.frac_one _
  map_mul' F G := IsRational.frac_mul
    (mem_rationalSubalgebra.1 F.property) (mem_rationalSubalgebra.1 G.property)
  map_zero' := IsRational.frac_zero _
  map_add' F G := IsRational.frac_add
    (mem_rationalSubalgebra.1 F.property) (mem_rationalSubalgebra.1 G.property)
  commutes' c := by
    simp [MvPowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))]

/-- `fracAlgHom` takes a rational series to its value. This is not a simp lemma, so that `simp` can
apply the lemmas for homomorphisms to `fracAlgHom`. -/
theorem fracAlgHom_apply (F : rationalSubalgebra σ R) :
    fracAlgHom σ R F = (mem_rationalSubalgebra.1 F.property).frac :=
  (rfl)

namespace IsRational

/-- The value of the negative of a rational series is the negative of its value. -/
@[simp]
theorem frac_neg (hF : IsRational F) : hF.neg.frac = -hF.frac := by
  simpa only [fracAlgHom_apply] using
    map_neg (fracAlgHom σ R) ⟨F, mem_rationalSubalgebra.2 hF⟩

/-- The value of a difference of rational series is the difference of their values. -/
@[simp]
theorem frac_sub (hF : IsRational F) (hG : IsRational G) :
    (hF.sub hG).frac = hF.frac - hG.frac := by
  simpa only [fracAlgHom_apply] using
    map_sub (fracAlgHom σ R) ⟨F, mem_rationalSubalgebra.2 hF⟩ ⟨G, mem_rationalSubalgebra.2 hG⟩

/-- The value of a scalar multiple of a rational series is the scalar multiple of its value. -/
@[simp]
theorem frac_smul (hF : IsRational F) (c : R) : (hF.smul c).frac = c • hF.frac := by
  simpa only [fracAlgHom_apply] using
    map_smul (fracAlgHom σ R) c ⟨F, mem_rationalSubalgebra.2 hF⟩

/-- The value of a power of a rational series is the power of its value. -/
@[simp]
theorem frac_pow (hF : IsRational F) (n : ℕ) : (hF.pow n).frac = hF.frac ^ n := by
  simpa only [fracAlgHom_apply] using
    map_pow (fracAlgHom σ R) ⟨F, mem_rationalSubalgebra.2 hF⟩ n

/-! ### Injectivity, and values over a domain -/

/-- If polynomials that are not zero divisors remain so among power series, then only the series `0`
has the value `0`. -/
private theorem eq_zero_of_frac_eq_zero (hF : IsRational F)
    (hreg : ∀ Q ∈ nonZeroDivisors (MvPolynomial σ R),
      (Q : MvPowerSeries σ R) ∈ nonZeroDivisors (MvPowerSeries σ R)) (h0 : hF.frac = 0) :
    F = 0 := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_def.1 hF
  have hP : P = 0 := by
    rw [← IsFractionRing.to_map_eq_zero_iff (K := FractionRing (MvPolynomial σ R)),
      ← hF.algebraMap_mul_frac h, h0, mul_zero]
  rw [hP, MvPolynomial.coe_zero] at h
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (hreg Q hQ)).1 h

/-- Over a noetherian ring, the value of a rational series vanishes only for the series `0`. -/
theorem frac_eq_zero_iff_of_isNoetherianRing [IsNoetherianRing R] (hF : IsRational F) :
    hF.frac = 0 ↔ F = 0 :=
  ⟨hF.eq_zero_of_frac_eq_zero fun _ ↦ MvPolynomial.coe_mem_nonZeroDivisors, by rintro rfl; simp⟩

/-- Over a noetherian ring, two rational series with the same value are equal. -/
theorem frac_inj_of_isNoetherianRing [IsNoetherianRing R] (hF : IsRational F)
    (hG : IsRational G) : hF.frac = hG.frac ↔ F = G := by
  rw [← sub_eq_zero, ← frac_sub, frac_eq_zero_iff_of_isNoetherianRing, sub_eq_zero]

section Domain

variable [IsDomain R]

/-- Over a domain, the value of a rational series vanishes only for the series `0`. -/
@[simp]
theorem frac_eq_zero_iff (hF : IsRational F) : hF.frac = 0 ↔ F = 0 :=
  ⟨hF.eq_zero_of_frac_eq_zero fun Q hQ ↦ mem_nonZeroDivisors_of_ne_zero
    (MvPolynomial.coe_eq_zero_iff.not.2 (nonZeroDivisors.ne_zero hQ)), by rintro rfl; simp⟩

/-- Over a domain, two rational series with the same value are equal. -/
@[simp]
theorem frac_inj (hF : IsRational F) (hG : IsRational G) : hF.frac = hG.frac ↔ F = G := by
  rw [← sub_eq_zero, ← frac_sub, frac_eq_zero_iff, sub_eq_zero]

/-- Over a domain, the value of a rational series `F` is the quotient `P / Q` of two polynomials,
with `Q ≠ 0`, if and only if `Q * F = P`. -/
theorem frac_eq_div_iff (hF : IsRational F) {P Q : MvPolynomial σ R} (hQ : Q ≠ 0) :
    hF.frac = algebraMap _ _ P / algebraMap _ _ Q ↔ (Q : MvPowerSeries σ R) * F = P := by
  rw [eq_div_iff (by simpa using hQ), mul_comm, ← frac_coe Q.isRational_coe,
    ← frac_coe P.isRational_coe, ← frac_mul, frac_inj]

end Domain

/-- Over a field, the value of the inverse of a rational series with nonzero constant coefficient is
the inverse of its value. -/
@[simp]
theorem frac_inv {K : Type*} [Field K] {F : MvPowerSeries σ K} (hF : IsRational F)
    (h0 : constantCoeff F ≠ 0) : hF.inv.frac = hF.frac⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  simp only [← frac_mul, MvPowerSeries.inv_mul_cancel F h0, frac_one]

end IsRational

end MvPowerSeries

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Rational
import TauCeti.RingTheory.Localization.RegularFraction
import TauCeti.RingTheory.MvPowerSeries.Basic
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

The construction is a case of `RingHom.regularFractionsMap`: the inclusion of the polynomials in the
rational functions extends to the power series that are fractions of polynomials.

## Main definitions

* `MvPowerSeries.IsRational.frac`: the value of a rational power series, a rational function.
* `MvPowerSeries.fracAlgHom`: taking values, as a homomorphism of `R`-algebras on the subalgebra of
  rational power series.

## Main results

* `MvPowerSeries.IsRational.algebraMap_mul_frac`: if `Q * F = P` for polynomials `P` and `Q`, then
  `Q` times the value of `F` is `P`.
* `MvPowerSeries.IsRational.frac_eq_div_iff`: over a domain and for `Q ≠ 0`, the value of `F` is
  `P / Q` if and only if `Q * F = P`.
* `MvPowerSeries.IsRational.frac_add`, `MvPowerSeries.IsRational.frac_sum`,
  `MvPowerSeries.IsRational.frac_mul`, `MvPowerSeries.IsRational.frac_coe`: the values of sums,
  products and polynomials.
* `MvPowerSeries.IsRational.frac_inj`, `MvPowerSeries.IsRational.frac_inj_of_isNoetherianRing`: over
  a domain or a noetherian ring, a rational series is determined by its value. Both are cases of
  `MvPowerSeries.IsRational.frac_inj_of_regular`.
* `MvPowerSeries.mul_coe_eq_coe_iff_div_eq_div`: if `F * B = A` with `B ≠ 0`, then the other
  presentations `F * B' = A'` with `B' ≠ 0` are exactly those with `A' / B' = A / B` in any field
  containing the polynomial ring, such as its field of fractions.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, §4.2 (rational functions and their expansions as power series).
* AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`,
  `EnumerativeCombinatorics/PPartition/Reciprocity.lean`: the independence of the presentation and
  the additivity of the value generalize `IsPresentation.ratFunc_eq` and
  `IsPresentation.ratFunc_eq_sum` there, which treat denominators with constant coefficient `1`
  over `ℤ`. The proofs here use `RingHom.regularFractionsMap` instead.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*}

/-- **The value of a power series as a rational function does not depend on the presentation**: if
`F * B = A` for polynomials `A` and `B ≠ 0`, then for polynomials `A'` and `B' ≠ 0`, `F * B' = A'`
holds exactly when `A' / B' = A / B` in a field `K` that contains the polynomials, such as the field
of fractions of the polynomial ring. The coefficients may form a commutative semiring, such as `ℕ`.
-/
theorem mul_coe_eq_coe_iff_div_eq_div [CommSemiring R] (K : Type*) [Field K]
    [Algebra (MvPolynomial σ R) K] [FaithfulSMul (MvPolynomial σ R) K]
    {F : MvPowerSeries σ R} {A B A' B' : MvPolynomial σ R}
    (h : F * B = A) (hB : B ≠ 0) (hB' : B' ≠ 0) :
    F * B' = A' ↔
      algebraMap (MvPolynomial σ R) K A' / algebraMap _ K B' =
        algebraMap _ K A / algebraMap _ K B := by
  have hinj := FaithfulSMul.algebraMap_injective (MvPolynomial σ R) K
  -- `R` embeds in the field `K`, so power series over `R` embed in the domain of those over `K`.
  have : IsDomain (MvPowerSeries σ R) := Function.Injective.isDomain
    (map ((algebraMap (MvPolynomial σ R) K).comp MvPolynomial.C))
    (map_injective _ (hinj.comp (MvPolynomial.C_injective σ R)))
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).2 hB') ((map_ne_zero_iff _ hinj).2 hB),
    ← map_mul, ← map_mul, hinj.eq_iff, ← MvPolynomial.coe_inj, MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, ← h, mul_right_comm,
    mul_left_inj' (MvPolynomial.coe_eq_zero_iff.not.2 hB), eq_comm]

variable [CommRing R] {F G : MvPowerSeries σ R}

namespace IsRational

/-- A rational series is a fraction of polynomials whose denominator is a unit among the rational
functions, so the inclusion of the polynomials in the rational functions extends to it. -/
private theorem mem_regularFractions (hF : IsRational F) :
    F ∈ (algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))).regularFractions
      MvPolynomial.coeToMvPowerSeries.ringHom (nonZeroDivisors _) := by
  obtain ⟨P, Q, hQ, h⟩ := isRational_def.1 hF
  exact RingHom.mem_regularFractions.2
    ⟨Q, hQ, P, h, (IsLocalization.map_units _ ⟨Q, hQ⟩).dvd⟩

end IsRational

variable (σ R) in
/-- Taking the value of a rational power series, as a homomorphism of `R`-algebras from the
subalgebra of rational series to the rational functions. -/
noncomputable def fracAlgHom : rationalSubalgebra σ R →ₐ[R] FractionRing (MvPolynomial σ R) where
  __ := (RingHom.regularFractionsMap (MvPolynomial.coe_injective σ R)
      (IsLocalization.nonZeroDivisors_le_comap (nonZeroDivisors _) _)).comp
    (Subring.inclusion (S := (rationalSubalgebra σ R).toSubring) fun _ hF ↦
      (mem_rationalSubalgebra.1 hF).mem_regularFractions)
  commutes' c :=
    (RingHom.regularFractionsMap_eq_iff _ _ (a := MvPolynomial.C c) (one_mem _)
      (by simp [MvPowerSeries.algebraMap_apply])).2
      (by simp [IsScalarTower.algebraMap_apply R (MvPolynomial σ R)
        (FractionRing (MvPolynomial σ R)), MvPolynomial.algebraMap_eq])

namespace IsRational

/-- The value of a rational power series `F`: the fraction `P / Q` for polynomials `P` and `Q` with
`Q * F = P` and `Q` not a zero divisor. It does not depend on the choice of `P` and `Q`
(`MvPowerSeries.IsRational.frac_eq_of_mul_eq`). -/
noncomputable def frac (hF : IsRational F) : FractionRing (MvPolynomial σ R) :=
  fracAlgHom σ R ⟨F, mem_rationalSubalgebra.2 hF⟩

/-- If `Q * F = P` for polynomials `P` and `Q`, then `Q` times the value of `F` is `P`. Here `Q`
may be a zero divisor. -/
theorem algebraMap_mul_frac (hF : IsRational F) {P Q : MvPolynomial σ R}
    (h : (Q : MvPowerSeries σ R) * F = P) :
    algebraMap _ (FractionRing (MvPolynomial σ R)) Q * hF.frac = algebraMap _ _ P :=
  -- By definition, the value is that of `RingHom.regularFractionsMap` at `F`.
  RingHom.map_mul_regularFractionsMap _ _ (c := ⟨F, hF.mem_regularFractions⟩) h

/-- The value of a rational series `F` with `Q * F = P`, where `Q` is not a zero divisor, is the
only rational function `x` with `Q * x = P`. -/
theorem frac_eq_of_mul_eq (hF : IsRational F) {P Q : MvPolynomial σ R}
    (hQ : Q ∈ nonZeroDivisors (MvPolynomial σ R)) (h : (Q : MvPowerSeries σ R) * F = P)
    {x : FractionRing (MvPolynomial σ R)} (hx : algebraMap _ _ Q * x = algebraMap _ _ P) :
    hF.frac = x :=
  -- As above, the value is that of `RingHom.regularFractionsMap` at `F`.
  (RingHom.regularFractionsMap_eq_iff _ _ (c := ⟨F, hF.mem_regularFractions⟩) hQ h).2 hx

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

end IsRational

/-- `fracAlgHom` takes a rational series to its value. This is not a simp lemma, so that `simp` can
apply the lemmas for homomorphisms to `fracAlgHom`. -/
theorem fracAlgHom_apply (F : rationalSubalgebra σ R) :
    fracAlgHom σ R F = (mem_rationalSubalgebra.1 F.property).frac :=
  (rfl)

namespace IsRational

/-- The value of a sum of rational series is the sum of their values. -/
@[simp]
theorem frac_add (hF : IsRational F) (hG : IsRational G) :
    (hF.add hG).frac = hF.frac + hG.frac := by
  simpa only [fracAlgHom_apply] using
    map_add (fracAlgHom σ R) ⟨F, mem_rationalSubalgebra.2 hF⟩ ⟨G, mem_rationalSubalgebra.2 hG⟩

/-- The value of a finite sum of rational series is the sum of their values. -/
@[simp]
theorem frac_sum {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ R}
    (h : ∀ i ∈ s, IsRational (f i)) :
    (IsRational.sum h).frac = ∑ i ∈ s.attach, (h i i.property).frac := by
  have hsum : (⟨∑ i ∈ s, f i, mem_rationalSubalgebra.2 (.sum h)⟩ : rationalSubalgebra σ R) =
      ∑ i ∈ s.attach, ⟨f i, mem_rationalSubalgebra.2 (h i i.property)⟩ :=
    Subtype.ext (by simpa using (s.sum_attach f).symm)
  simpa only [map_sum, fracAlgHom_apply] using congrArg (fracAlgHom σ R) hsum

/-- The value of a product of rational series is the product of their values. -/
@[simp]
theorem frac_mul (hF : IsRational F) (hG : IsRational G) :
    (hF.mul hG).frac = hF.frac * hG.frac := by
  simpa only [fracAlgHom_apply] using
    map_mul (fracAlgHom σ R) ⟨F, mem_rationalSubalgebra.2 hF⟩ ⟨G, mem_rationalSubalgebra.2 hG⟩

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

/-- If polynomials that are not zero divisors remain so among power series, then the value of a
rational series vanishes only for the series `0`. -/
theorem frac_eq_zero_iff_of_regular (hF : IsRational F)
    (hreg : ∀ Q ∈ nonZeroDivisors (MvPolynomial σ R),
      (Q : MvPowerSeries σ R) ∈ nonZeroDivisors (MvPowerSeries σ R)) :
    hF.frac = 0 ↔ F = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  obtain ⟨P, Q, hQ, h⟩ := isRational_def.1 hF
  have hP : P = 0 := by
    rw [← IsFractionRing.to_map_eq_zero_iff (K := FractionRing (MvPolynomial σ R)),
      ← hF.algebraMap_mul_frac h, h0, mul_zero]
  rw [hP, MvPolynomial.coe_zero] at h
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (hreg Q hQ)).1 h

/-- If polynomials that are not zero divisors remain so among power series, then two rational series
with the same value are equal. -/
theorem frac_inj_of_regular (hF : IsRational F) (hG : IsRational G)
    (hreg : ∀ Q ∈ nonZeroDivisors (MvPolynomial σ R),
      (Q : MvPowerSeries σ R) ∈ nonZeroDivisors (MvPowerSeries σ R)) :
    hF.frac = hG.frac ↔ F = G := by
  rw [← sub_eq_zero, ← frac_sub, frac_eq_zero_iff_of_regular _ hreg, sub_eq_zero]

/-- Over a noetherian ring, the value of a rational series vanishes only for the series `0`. -/
@[simp]
theorem frac_eq_zero_iff_of_isNoetherianRing [IsNoetherianRing R] (hF : IsRational F) :
    hF.frac = 0 ↔ F = 0 :=
  hF.frac_eq_zero_iff_of_regular fun _ ↦ MvPolynomial.coe_mem_nonZeroDivisors

/-- Over a noetherian ring, two rational series with the same value are equal. -/
@[simp]
theorem frac_inj_of_isNoetherianRing [IsNoetherianRing R] (hF : IsRational F)
    (hG : IsRational G) : hF.frac = hG.frac ↔ F = G :=
  hF.frac_inj_of_regular hG fun _ ↦ MvPolynomial.coe_mem_nonZeroDivisors

section Domain

variable [IsDomain R]

/-- Over a domain, the value of a rational series vanishes only for the series `0`. -/
@[simp]
theorem frac_eq_zero_iff (hF : IsRational F) : hF.frac = 0 ↔ F = 0 :=
  hF.frac_eq_zero_iff_of_regular fun _ ↦
    map_mem_nonZeroDivisors MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.coe_injective σ R)

/-- Over a domain, two rational series with the same value are equal. -/
@[simp]
theorem frac_inj (hF : IsRational F) (hG : IsRational G) : hF.frac = hG.frac ↔ F = G :=
  hF.frac_inj_of_regular hG fun _ ↦
    map_mem_nonZeroDivisors MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.coe_injective σ R)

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

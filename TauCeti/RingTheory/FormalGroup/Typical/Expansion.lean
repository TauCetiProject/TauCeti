/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Curve.Expansion
public import TauCeti.RingTheory.FormalGroup.Typical
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Algebra.NatCast

/-!
# Expansions of curves in the degrees `p ^ i`

Let `F` be a formal group law over a commutative ring `R` and `p ≠ 0`. Every curve `γ` on `F`
has **`p`-typical expansion coefficients** `t_i = γ.pTypicalCoeff hp i`
(`FormalGroup.Curve.pTypicalCoeff`): `t_i` is the coefficient of `X ^ (p ^ i)` in the residual
`γ -_F ∑^F_{j < i} t_j X ^ (p ^ j)`, the differences and sums being taken in `F` (the finite sums
need `F` commutative). For the `p`-series `[p]_F(X)` these are the Araki coefficients
`FormalGroup.arakiCoeff`.

For `p` prime, `F` `p`-typical and every prime `q ≠ p` invertible in `R`, a curve `γ` on `F` is
`p`-typical exactly when it is the formal-group sum `γ = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)` for some
family `t`, and then `t` is its family of `p`-typical expansion coefficients. The infinite sum is
stated coefficientwise: `γ` agrees with `∑^F_{i < n} t_i X ^ (p ^ i)` below degree `p ^ n` for
every `n`. Applied to the inverse series of an isomorphism `f : F ≅ G` out of a `p`-typical law,
this is Ravenel's Lemma A2.1.26: `G` is `p`-typical exactly when
`f⁻¹(X) = ∑^F_{i ≥ 0} t_i X ^ (p ^ i)` with `t_0` a unit, and `t_0 = 1` when the isomorphism is
strict. Ravenel uses these expansions to parametrize strict isomorphisms of `p`-typical laws.

In terms of the full formal-group expansion `γ = ∑^F_{n ≥ 1} c_n X ^ n`
(`FormalGroup.Curve.expansionCoeff`), the same hypotheses make `γ` `p`-typical exactly when
`c_n = 0` for every `n` that is not a power of `p`, and then `t_i = c_(p ^ i)`. This is the
form in which Ravenel proves Lemma A2.1.26.

If `p` is nonzero and not prime, the typicality tests include every prime. Over an additively
torsion-free ring, a `p`-typical curve on a commutative `p`-typical law then equals its first
monomial.

For `p ≠ 0` over a `ℚ`-algebra, write `ℓ_n(F)` for the coefficient of `X ^ (p ^ n)` in `log_F`.
If `e : F ≅ G` is a strict isomorphism of commutative `p`-typical laws and `t_j` are the expansion
coefficients of `e⁻¹` in `F`, then `t_0 = 1` and
`ℓ_n(G) = ∑_{j = 0}^n ℓ_(n-j)(F) t_j ^ (p ^ (n-j))`. In particular, `ℓ_1(G) = ℓ_1(F) + t_1`.
For prime `p` this is Ravenel's right-unit formula evaluated on a strict isomorphism.

## Main definitions

* `FormalGroup.Curve.pTypicalCoeff`: the `p`-typical expansion coefficients of a curve.
* `FormalGroup.pTypicalSumCurve`: the formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` of a family
  `t`, whose `p`-typical expansion coefficients are `t`
  (`FormalGroup.pTypicalCoeff_pTypicalSumCurve`). It is `p`-typical on a `p`-typical law
  (`FormalGroup.IsPTypical.isPTypical_pTypicalSumCurve`), and every `p`-typical curve is the sum
  of its expansion when every prime `q ≠ p` is invertible
  (`FormalGroup.Curve.IsPTypical.pTypicalSumCurve_pTypicalCoeff`).

## Main results

* `FormalGroup.Curve.pTypicalCoeff_eq_coeff_sub_sum`: the defining recursion.
* `FormalGroup.Curve.eq_pTypicalCoeff_of_coeff_eq_coeff_sum`: uniqueness of `p`-typical
  expansions.
* `FormalGroup.Curve.IsPTypical.coeff_eq_coeff_sum_pTypicalCoeff`,
  `FormalGroup.Curve.isPTypical_of_coeff_eq_coeff_sum` and
  `FormalGroup.Curve.isPTypical_iff_exists_coeff_eq_coeff_sum`: a curve on a `p`-typical law is
  `p`-typical exactly when it has a `p`-typical expansion.
* `FormalGroup.Curve.IsPTypical.eq_sum_pTypicalCoeff_of_not_prime`: in the nonprime case above,
  every nonempty partial sum equals the curve.
* `TauCeti.FormalGroupIso.isPTypical_iff_exists_coeff_invHom_eq_coeff_sum` and
  `TauCeti.FormalGroupIso.isPTypical_iff_exists_coeff_invHom_eq_coeff_sum_of_isStrict`:
  Ravenel's Lemma A2.1.26 for isomorphisms out of a `p`-typical law.
* `FormalGroup.Curve.isPTypical_iff_forall_expansionCoeff_eq_zero`,
  `FormalGroup.Curve.IsPTypical.pTypicalCoeff_eq_expansionCoeff` and
  `TauCeti.FormalGroupIso.isPTypical_iff_forall_expansionCoeff_eq_zero`: the same through the
  full formal-group expansion.
* `FormalGroup.Curve.coeff_subst_log_eq_sum_of_coeff_eq_coeff_sum` and
  `FormalGroup.coeff_subst_pTypicalSumCurve_log` compute the degree-`p ^ n` coefficient of
  `log_F(γ(X))` for a curve `γ` known through a formal-group sum of `p`-power monomials.
* `FormalGroup.Curve.IsPTypical.coeff_subst_log_eq_sum_pTypicalCoeff` computes the degree-`p ^ n`
  coefficient of `log_F(γ(X))` for a `p`-typical curve on a commutative `p`-typical law over a
  `ℚ`-algebra for `p ≠ 0`.
* `TauCeti.FormalGroupHom.coeff_one_mul_coeff_log_eq_sum_pTypicalCoeff` applies this formula to
  homomorphisms of such laws. `TauCeti.FormalGroupIso.coeff_log_eq_sum_pTypicalCoeff` gives the
  strict isomorphism formula above.

## References

* P. Cartier, *Modules associés à un groupe formel commutatif. Courbes typiques*, C. R. Acad. Sci.
  Paris Sér. A-B 265 (1967), A129–A132.
* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978], Chapter III, §16.
* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Academic Press (1986),
  Appendix A2, Lemma A2.1.26 and its proof, Theorem A2.1.27(iv) (right unit).
-/

public section

open Finset
open PowerSeries (coeff)

namespace FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S]

namespace Curve

variable {F : FormalGroup R} {p : ℕ}

/-- The `p`-typical expansion coefficients of a curve `γ` on `F`: `γ.pTypicalCoeff hp n` is the
coefficient of `X ^ (p ^ n)` in `γ -_F ∑^F_{j < n} t_j X ^ (p ^ j)`, where `t_j` are the previous
coefficients; these are the expansion coefficients along the degrees `p ^ n`. On a `p`-typical law
with every prime `q ≠ p` invertible, a `p`-typical curve is the formal-group sum
`∑^F_{j ≥ 0} t_j X ^ (p ^ j)` (`FormalGroup.Curve.IsPTypical.coeff_eq_coeff_sum_pTypicalCoeff`). -/
noncomputable def pTypicalCoeff (γ : F.Curve) (hp : p ≠ 0) (n : ℕ) : R :=
  γ.expansionCoeffAlong (p ^ ·) (fun j ↦ pow_ne_zero j hp) n

/-- The first `p`-typical expansion coefficient of a curve is its linear coefficient. -/
@[simp]
theorem pTypicalCoeff_zero (γ : F.Curve) (hp : p ≠ 0) :
    γ.pTypicalCoeff hp 0 = coeff 1 γ.toPowerSeries := by
  simp [pTypicalCoeff]

/-- The `p`-typical expansion coefficients of a curve commute with base change. -/
@[simp]
theorem map_pTypicalCoeff (γ : F.Curve) (hp : p ≠ 0) (φ : R →+* S) (n : ℕ) :
    φ (γ.pTypicalCoeff hp n) = (Curve.map φ γ).pTypicalCoeff hp n := by
  rw [pTypicalCoeff, pTypicalCoeff, map_expansionCoeffAlong]

variable [F.IsComm]

/-- The defining recursion of the `p`-typical expansion coefficients: `t_n` is the coefficient of
`X ^ (p ^ n)` in `γ -_F ∑^F_{j < n} t_j X ^ (p ^ j)`. -/
theorem pTypicalCoeff_eq_coeff_sub_sum (γ : F.Curve) (hp : p ≠ 0) (n : ℕ) :
    γ.pTypicalCoeff hp n = coeff (p ^ n)
      (γ - ∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp)
        (γ.pTypicalCoeff hp j)).toPowerSeries := by
  simp only [pTypicalCoeff]
  exact γ.expansionCoeffAlong_eq_coeff_sub_sum _ _ n

/-- **Uniqueness of `p`-typical expansions.** If `γ` agrees with `∑^F_{j < n} t_j X ^ (p ^ j)`
below degree `p ^ n` for every `n`, then `t` is the family of `p`-typical expansion coefficients
of `γ`. -/
theorem eq_pTypicalCoeff_of_coeff_eq_coeff_sum (γ : F.Curve) (hp : 1 < p) {t : ℕ → R}
    (h : ∀ n k, k < p ^ n → coeff k γ.toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j (Nat.ne_zero_of_lt hp))
        (t j)).toPowerSeries) :
    t = γ.pTypicalCoeff (Nat.ne_zero_of_lt hp) := by
  funext n
  rw [pTypicalCoeff]
  exact congrFun (eq_expansionCoeffAlong_of_coeff_eq_coeff_sum (d := (p ^ ·))
    (pow_right_strictMono₀ hp) h) n

private theorem isPTypical_expansionPartialSumAlong_pow (hF : F.IsPTypical p) (hp : p.Prime)
    (γ : F.Curve) (n : ℕ) :
    (γ.expansionPartialSumAlong (p ^ ·) (fun j ↦ pow_ne_zero j hp.ne_zero) n).IsPTypical p := by
  rw [expansionPartialSumAlong_eq_sum]
  exact hF.sum_monomialCurve_pow hp _ _

private theorem coeff_sub_expansionPartialSumAlong_pow_eq_zero (hF : F.IsPTypical p)
    (hp : p.Prime) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve}
    (hγ : γ.IsPTypical p) (n : ℕ) : ∀ k < p ^ n, coeff k (γ - γ.expansionPartialSumAlong (p ^ ·)
      (fun j ↦ pow_ne_zero j hp.ne_zero) n).toPowerSeries = 0 := by
  induction n with
  | zero =>
    intro k hk
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst k
    exact coeff_zero_toPowerSeries _
  | succ n ih =>
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro hk
      by_cases hle : k ≤ p ^ n
      · exact coeff_sub_expansionPartialSumAlong_succ_eq_zero (d := (p ^ ·)) ih hle
      have hpower (j : ℕ) : k ≠ p ^ j := by
        intro he
        rcases le_or_gt j n with hj | hj
        · exact hle (he.le.trans (Nat.pow_le_pow_right hp.pos hj))
        · exact (not_le_of_gt hk)
            ((Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt hj)).trans he.ge)
      exact IsPTypical.coeff_eq_zero_of_forall_lt ((F.mem_pTypicalCurveSubgroup p _).mp <|
        sub_mem (by simpa using hγ)
          (by simpa using isPTypical_expansionPartialSumAlong_pow hF hp γ (n + 1)))
        hunit hpower fun i hi ↦ ihk i hi (hi.trans hk)

/-- **`p`-typical curves are sums of `p`-power monomials.** On a `p`-typical law over a ring in
which every prime `q ≠ p` is invertible, a `p`-typical curve `γ` agrees below degree `p ^ n` with
`∑^F_{j < n} t_j X ^ (p ^ j)`, where `t` are its `p`-typical expansion coefficients. -/
theorem IsPTypical.coeff_eq_coeff_sum_pTypicalCoeff (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p)
    {n k : ℕ} (hk : k < p ^ n) :
    coeff k γ.toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
        (γ.pTypicalCoeff hp.ne_zero j)).toPowerSeries := by
  simp only [pTypicalCoeff]
  exact coeff_eq_coeff_sum_expansionCoeffAlong (d := (p ^ ·))
    (coeff_sub_expansionPartialSumAlong_pow_eq_zero hF hp hunit hγ n) hk

/-- For nonzero nonprime `p` over an additively torsion-free ring, a `p`-typical curve on a
commutative `p`-typical law equals every nonempty partial sum of its `p`-typical expansion,
even for `p = 1`. -/
theorem IsPTypical.eq_sum_pTypicalCoeff_of_not_prime [HasUniqueDiv R] {γ : F.Curve}
    (hγ : γ.IsPTypical p) (hF : F.IsPTypical p) (hp : p ≠ 0) (hprime : ¬ p.Prime) (n : ℕ) :
    γ = ∑ j ∈ range (n + 1), F.monomialCurve (p ^ j) (pow_ne_zero j hp)
      (γ.pTypicalCoeff hp j) := by
  induction n with
  | zero =>
    rw [sum_range_one]
    -- After rationalization, both logarithms are linear since every prime differs from p.
    let φ := (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R)).toRingHom
    apply Curve.map_injective (φ := φ)
      (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℤ ℚ))
    rw [map_monomialCurve, map_pTypicalCoeff, pTypicalCoeff_zero]
    apply eq_of_coeff_subst_log_eq
    intro k hk
    rw [toPowerSeries_monomialCurve, pow_zero, pow_one, ← PowerSeries.rescale_eq_subst,
      PowerSeries.coeff_rescale]
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [PowerSeries.coeff_one_subst (Curve.map φ γ).constantCoeff_toPowerSeries]
      simp
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hqp : q ≠ p := fun h ↦ hprime (h ▸ hq)
    rw [(isPTypical_iff_coeff_subst_log_eq_zero p _).mp (hγ.map φ) q hq hqp k hk hqk,
      ((F.map φ).isPTypical_iff_coeff_log_eq_zero p).mp (hF.map φ) q hq hqp k hk hqk, mul_zero]
  | succ n ih =>
    rw [sum_range_succ, γ.pTypicalCoeff_eq_coeff_sub_sum hp (n + 1), ← ih]
    simp

open TauCeti in
/-- For `p ≠ 0` and a curve `γ` on a commutative law `F` over a `ℚ`-algebra that agrees with the
finite formal-group sum `∑^F_{j ≤ n} t_j X ^ (p ^ j)` up to degree `p ^ n`, the term
`t_j X ^ (p ^ j)` contributes `ℓ_(n-j)(F) t_j ^ (p ^ (n-j))` to the degree-`p ^ n` coefficient of
`log_F(γ(X))`, where `ℓ_k(F)` is the coefficient of `X ^ (p ^ k)` in `log_F`. -/
theorem coeff_subst_log_eq_sum_of_coeff_eq_coeff_sum [Algebra ℚ R] {γ : F.Curve} (hp : p ≠ 0)
    (t : ℕ → R) {n : ℕ}
    (hγ : ∀ i ≤ p ^ n, coeff i γ.toPowerSeries = coeff i
      (∑ j ∈ range (n + 1), F.monomialCurve (p ^ j) (pow_ne_zero j hp) (t j)).toPowerSeries) :
    coeff (p ^ n) (PowerSeries.subst γ.toPowerSeries F.log) =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log * t j ^ (p ^ (n - j)) := by
  have h := FormalGroupHom.coeff_mapCurve_congr F.logHom hγ
  rw [FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries,
    ← Curve.additiveToPowerSeriesHom_apply] at h
  -- Applying the logarithm to a curve commutes with both changes of parameter,
  -- X ↦ X ^ (p ^ j) and X ↦ t_j X.
  simp only [map_sum, monomialCurve_eq_verschiebungCurve_homothetyCurve,
    FormalGroupHom.mapCurve_verschiebungCurve, FormalGroupHom.mapCurve_homothetyCurve] at h
  refine h.trans (sum_congr rfl fun j hj ↦ ?_)
  rw [← pow_mul_pow_sub p (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  simp [PowerSeries.coeff_rescale, mul_comm]

open TauCeti in
/-- For `p ≠ 0` and a `p`-typical curve `γ` on a commutative `p`-typical law `F` over a
`ℚ`-algebra, the term `t_j X ^ (p ^ j)` of the expansion of `γ` contributes
`ℓ_(n-j)(F) t_j ^ (p ^ (n-j))` to the degree-`p ^ n` coefficient of `log_F(γ(X))` for `j ≤ n`. -/
theorem IsPTypical.coeff_subst_log_eq_sum_pTypicalCoeff [Algebra ℚ R] {γ : F.Curve}
    (hγ : γ.IsPTypical p) (hF : F.IsPTypical p) (hp : p ≠ 0) (n : ℕ) :
    coeff (p ^ n) (PowerSeries.subst γ.toPowerSeries F.log) =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log *
        γ.pTypicalCoeff hp j ^ (p ^ (n - j)) := by
  refine coeff_subst_log_eq_sum_of_coeff_eq_coeff_sum hp _ ?_
  -- Truncating after index n preserves the coefficients up to degree p ^ n.
  by_cases hprime : p.Prime
  · intro i hi
    exact hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hprime
      (fun _ hq _ ↦ isUnit_natCast_of_ne_zero ℚ hq.ne_zero)
      (hi.trans_lt (Nat.pow_lt_pow_right hprime.one_lt (Nat.lt_succ_self n)))
  have : HasUniqueDiv R := .of_module_rat R
  exact fun i _ ↦ congrArg (fun δ : F.Curve ↦ coeff i δ.toPowerSeries)
    (hγ.eq_sum_pTypicalCoeff_of_not_prime hF hp hprime n)

/-- **Sums of `p`-power monomials are `p`-typical.** On a `p`-typical law, a curve that agrees
below degree `p ^ n` with `∑^F_{j < n} t_j X ^ (p ^ j)` for every `n` is `p`-typical. -/
theorem isPTypical_of_coeff_eq_coeff_sum (hF : F.IsPTypical p) (hp : p.Prime) {γ : F.Curve}
    (t : ℕ → R)
    (h : ∀ n k, k < p ^ n → coeff k γ.toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (t j)).toPowerSeries) :
    γ.IsPTypical p := by
  refine (isPTypical_def p γ).mpr fun q hq hqp ↦ ?_
  ext k
  rw [F.coeff_frobeniusCurve_congr hq.ne_zero
      fun i hi ↦ h (k * q) i (hi.trans_lt (Nat.lt_pow_self hp.one_lt)),
    (hF.sum_monomialCurve_pow hp (range (k * q)) t).frobeniusCurve_eq_zero hq hqp]

/-- **Ravenel's Lemma A2.1.26, curve form.** On a `p`-typical law over a ring in which every
prime `q ≠ p` is invertible, a curve `γ` is `p`-typical if and only if it is a formal-group sum
`∑^F_{j ≥ 0} t_j X ^ (p ^ j)`, that is, it agrees with `∑^F_{j < n} t_j X ^ (p ^ j)` below degree
`p ^ n` for every `n`. The family `t` is then unique (`eq_pTypicalCoeff_of_coeff_eq_coeff_sum`). -/
theorem isPTypical_iff_exists_coeff_eq_coeff_sum (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    γ.IsPTypical p ↔ ∃ t : ℕ → R, ∀ n k, k < p ^ n → coeff k γ.toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero) (t j)).toPowerSeries :=
  ⟨fun hγ ↦ ⟨γ.pTypicalCoeff hp.ne_zero, fun _ _ hk ↦
      hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hp hunit hk⟩,
    fun ⟨t, h⟩ ↦ isPTypical_of_coeff_eq_coeff_sum hF hp t h⟩

/-! ### `p`-typical curves through their full formal-group expansion -/

/-- A finite formal-group sum of monomial curves on a `p`-typical law is `p`-typical when its
terms outside the degrees `p ^ i` vanish. -/
private theorem isPTypical_sum_monomialCurve (hF : F.IsPTypical p) (hp : p.Prime) (c : ℕ → R)
    (N : ℕ) (hc : ∀ j < N, (∀ k, j + 1 ≠ p ^ k) → c (j + 1) = 0) :
    (∑ j ∈ range N, F.monomialCurve (j + 1) j.succ_ne_zero (c (j + 1))).IsPTypical p := by
  rw [← mem_pTypicalCurveSubgroup]
  refine sum_mem fun j hj ↦ ?_
  by_cases hpow : ∃ k, j + 1 = p ^ k
  · obtain ⟨k, hk⟩ := hpow
    have h : F.monomialCurve (j + 1) j.succ_ne_zero (c (j + 1)) =
        F.monomialCurve (p ^ k) (pow_ne_zero k hp.ne_zero) (c (j + 1)) :=
      Curve.ext (by simp [hk])
    rw [h, mem_pTypicalCurveSubgroup]
    exact hF.monomialCurve_pow hp k _
  · rw [hc j (mem_range.mp hj) fun k hk ↦ hpow ⟨k, hk⟩, monomialCurve_zero]
    exact zero_mem _

/-- Below degree `p ^ N`, a finite formal-group sum of monomial curves whose terms outside the
degrees `p ^ i` vanish is the formal-group sum of its terms in the degrees `p ^ i`, `i < N`. -/
private theorem sum_range_monomialCurve_eq_sum_pow (hp : p.Prime) (c : ℕ → R)
    (hc : ∀ n, (∀ k, n ≠ p ^ k) → c n = 0) (N : ℕ) :
    ∑ j ∈ range (p ^ N - 1), F.monomialCurve (j + 1) j.succ_ne_zero (c (j + 1)) =
      ∑ i ∈ range N, F.monomialCurve (p ^ i) (pow_ne_zero i hp.ne_zero) (c (p ^ i)) := by
  classical
  let g : ℕ → F.Curve := fun d ↦ if hd : d = 0 then 0 else F.monomialCurve d hd (c d)
  obtain ⟨M, hM⟩ : ∃ M, p ^ N = M + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero N hp.ne_zero)
  have h₁ : ∑ j ∈ range (p ^ N - 1), F.monomialCurve (j + 1) j.succ_ne_zero (c (j + 1)) =
      ∑ d ∈ range (p ^ N), g d := by
    rw [hM, Nat.add_sub_cancel, sum_range_succ']
    simp [g]
  have h₂ : ∑ i ∈ range N, F.monomialCurve (p ^ i) (pow_ne_zero i hp.ne_zero) (c (p ^ i)) =
      ∑ d ∈ (range N).image (p ^ ·), g d := by
    rw [sum_image fun i _ j _ h ↦ Nat.pow_right_injective hp.two_le h]
    exact sum_congr rfl fun i _ ↦ by simp [g, hp.ne_zero]
  rw [h₁, h₂]
  refine (sum_subset (fun d hd ↦ ?_) fun d hd hd' ↦ ?_).symm
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
    exact mem_range.mpr (Nat.pow_lt_pow_right hp.one_lt (mem_range.mp hi))
  · have hpow (k : ℕ) : d ≠ p ^ k := by
      rintro rfl
      exact hd' (mem_image_of_mem _ (mem_range.mpr
        ((Nat.pow_lt_pow_iff_right hp.one_lt).mp (mem_range.mp hd))))
    simp [g, hc d hpow]

/-- On a `p`-typical law, a curve whose formal-group expansion `∑^F_{n ≥ 1} c_n X ^ n` has no
terms outside the degrees `p ^ i` is `p`-typical. -/
theorem isPTypical_of_forall_expansionCoeff_eq_zero (hF : F.IsPTypical p) (hp : p.Prime)
    {γ : F.Curve} (h : ∀ n, (∀ k, n ≠ p ^ k) → γ.expansionCoeff n = 0) : γ.IsPTypical p :=
  isPTypical_of_coeff_eq_coeff_sum hF hp (fun i ↦ γ.expansionCoeff (p ^ i)) fun n k hk ↦ by
    rw [← γ.coeff_sum_expansionCoeff (N := p ^ n - 1) (by omega),
      sum_range_monomialCurve_eq_sum_pow hp _ h]

/-- On a `p`-typical law over a ring in which every prime `q ≠ p` is invertible, the formal-group
expansion of a `p`-typical curve has no terms outside the degrees `p ^ i`. -/
theorem IsPTypical.expansionCoeff_eq_zero (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p)
    {n : ℕ} (hn : ∀ k, n ≠ p ^ k) : γ.expansionCoeff n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact γ.expansionCoeff_zero
    have hs := isPTypical_sum_monomialCurve hF hp γ.expansionCoeff n
      fun j hj hpow ↦ ih (j + 1) (by omega) hpow
    rw [expansionCoeff_add_one_eq_coeff_sub_sum]
    refine ((F.mem_pTypicalCurveSubgroup p _).mp <| sub_mem (by simpa using hγ)
      (by simpa using hs)).coeff_eq_zero_of_forall_lt hunit hn fun i hi ↦ ?_
    rw [coeff_sub_congr (fun j hj ↦
        (γ.coeff_sum_expansionCoeff (hj.trans (Nat.lt_succ_iff.mp hi))).symm) (fun _ _ ↦ rfl),
      sub_self, toPowerSeries_zero, map_zero]

/-- **`p`-typical curves through their expansion.** On a `p`-typical law over a ring in which
every prime `q ≠ p` is invertible, a curve is `p`-typical if and only if its formal-group
expansion `∑^F_{n ≥ 1} c_n X ^ n` has no terms outside the degrees `p ^ i`. -/
theorem isPTypical_iff_forall_expansionCoeff_eq_zero (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) (γ : F.Curve) :
    γ.IsPTypical p ↔ ∀ n, (∀ k, n ≠ p ^ k) → γ.expansionCoeff n = 0 :=
  ⟨fun hγ _ ↦ hγ.expansionCoeff_eq_zero hF hp hunit,
    isPTypical_of_forall_expansionCoeff_eq_zero hF hp⟩

/-- On a `p`-typical law over a ring in which every prime `q ≠ p` is invertible, the `p`-typical
expansion coefficients of a `p`-typical curve are its formal-group expansion coefficients in the
degrees `p ^ i`. -/
theorem IsPTypical.pTypicalCoeff_eq_expansionCoeff (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p)
    (i : ℕ) : γ.pTypicalCoeff hp.ne_zero i = γ.expansionCoeff (p ^ i) := by
  refine (congrFun (γ.eq_pTypicalCoeff_of_coeff_eq_coeff_sum hp.one_lt
    (t := fun i ↦ γ.expansionCoeff (p ^ i)) fun n k hk ↦ ?_) i).symm
  rw [← γ.coeff_sum_expansionCoeff (N := p ^ n - 1) (by omega),
    sum_range_monomialCurve_eq_sum_pow hp _ fun _ ↦ hγ.expansionCoeff_eq_zero hF hp hunit]

end Curve

/-! ### `p`-typical sums of monomials -/

section Sum

variable (F : FormalGroup R) [F.IsComm] {p : ℕ}

/-- The formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` of monomials in the degrees `p ^ i`, for
`1 < p`: the unique curve agreeing with `∑^F_{i < n} tᵢ X ^ (p ^ i)` below degree `p ^ n` for every
`n` (`FormalGroup.coeff_pTypicalSumCurve`, `FormalGroup.eq_pTypicalSumCurve_iff`). Its `p`-typical
expansion coefficients are `t`; for prime `p`, on a `p`-typical law it is `p`-typical, and when
every prime `q ≠ p` is invertible every `p`-typical curve is of this form. -/
noncomputable def pTypicalSumCurve (hp : 1 < p) (t : ℕ → R) : F.Curve :=
  F.expansionSumAlong (d := (p ^ ·)) (fun j ↦ pow_ne_zero j (Nat.ne_zero_of_lt hp)) t

variable {F}

/-- The formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` agrees with `∑^F_{i < n} tᵢ X ^ (p ^ i)`
below degree `p ^ n`. -/
theorem coeff_pTypicalSumCurve (hp : 1 < p) (t : ℕ → R) {n k : ℕ} (hk : k < p ^ n) :
    coeff k (F.pTypicalSumCurve hp t).toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j (Nat.ne_zero_of_lt hp))
        (t j)).toPowerSeries :=
  coeff_expansionSumAlong (pow_right_strictMono₀ hp) t hk

/-- A curve is `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` if and only if it agrees with
`∑^F_{i < n} tᵢ X ^ (p ^ i)` below degree `p ^ n` for every `n`. -/
theorem eq_pTypicalSumCurve_iff (hp : 1 < p) (t : ℕ → R) (γ : F.Curve) :
    γ = F.pTypicalSumCurve hp t ↔ ∀ n k, k < p ^ n → coeff k γ.toPowerSeries = coeff k
      (∑ j ∈ range n, F.monomialCurve (p ^ j) (pow_ne_zero j (Nat.ne_zero_of_lt hp))
        (t j)).toPowerSeries :=
  eq_expansionSumAlong_iff (pow_right_strictMono₀ hp) t γ

/-- The linear coefficient of `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` is `t₀`. -/
@[simp]
theorem coeff_one_pTypicalSumCurve (hp : 1 < p) (t : ℕ → R) :
    coeff 1 (F.pTypicalSumCurve hp t).toPowerSeries = t 0 := by
  rw [coeff_pTypicalSumCurve hp t (n := 1) (by simpa using hp)]
  simp

/-- The `p`-typical expansion coefficients of `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` are `t`. -/
@[simp]
theorem pTypicalCoeff_pTypicalSumCurve (hp : 1 < p) (t : ℕ → R) :
    (F.pTypicalSumCurve hp t).pTypicalCoeff (Nat.ne_zero_of_lt hp) = t :=
  (Curve.eq_pTypicalCoeff_of_coeff_eq_coeff_sum _ hp fun _ _ hk ↦
    coeff_pTypicalSumCurve hp t hk).symm

/-- The formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` determines `t`. -/
theorem pTypicalSumCurve_injective (hp : 1 < p) :
    Function.Injective (F.pTypicalSumCurve hp) :=
  expansionSumAlong_injective (pow_right_strictMono₀ hp)

/-- On a `p`-typical law, the formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` is a `p`-typical
curve. -/
theorem IsPTypical.isPTypical_pTypicalSumCurve (hF : F.IsPTypical p) (hp : p.Prime)
    (t : ℕ → R) : (F.pTypicalSumCurve hp.one_lt t).IsPTypical p :=
  Curve.isPTypical_of_coeff_eq_coeff_sum hF hp t fun _ _ hk ↦ coeff_pTypicalSumCurve _ t hk

/-- **`p`-typical curves are `p`-typical sums.** On a `p`-typical law over a ring in which every
prime `q ≠ p` is invertible, a `p`-typical curve is the formal-group sum
`∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` of its `p`-typical expansion coefficients `tᵢ`. -/
theorem Curve.IsPTypical.pTypicalSumCurve_pTypicalCoeff (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) {γ : F.Curve} (hγ : γ.IsPTypical p) :
    F.pTypicalSumCurve hp.one_lt (γ.pTypicalCoeff hp.ne_zero) = γ :=
  ((eq_pTypicalSumCurve_iff hp.one_lt _ γ).mpr fun _ _ hk ↦
    hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hp hunit hk).symm

/-- Over a `ℚ`-algebra, the degree-`p ^ n` coefficient of `log_F` applied to
`∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` is `∑_{j ≤ n} ℓ_(n-j)(F) t_j ^ (p ^ (n-j))`, where `ℓ_k(F)` is the
coefficient of `X ^ (p ^ k)` in `log_F`. -/
theorem coeff_subst_pTypicalSumCurve_log [Algebra ℚ R] (hp : 1 < p) (t : ℕ → R) (n : ℕ) :
    coeff (p ^ n) (PowerSeries.subst (F.pTypicalSumCurve hp t).toPowerSeries F.log) =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log * t j ^ (p ^ (n - j)) :=
  Curve.coeff_subst_log_eq_sum_of_coeff_eq_coeff_sum (Nat.ne_zero_of_lt hp) t fun _ hi ↦
    coeff_pTypicalSumCurve hp t (hi.trans_lt (Nat.pow_lt_pow_right hp (Nat.lt_succ_self n)))

variable (F) in
/-- The formal-group sum `∑^F_{i ≥ 0} tᵢ X ^ (p ^ i)` commutes with base change. -/
@[simp]
theorem map_pTypicalSumCurve (φ : R →+* S) (hp : 1 < p) (t : ℕ → R) :
    Curve.map φ (F.pTypicalSumCurve hp t) = (F.map φ).pTypicalSumCurve hp (φ ∘ t) :=
  map_expansionSumAlong F _ φ t

end Sum

end FormalGroup

namespace TauCeti

open FormalGroup

variable {R : Type*} [CommRing R] {F G : FormalGroup R} [F.IsComm] [G.IsComm] {p : ℕ}

/-- For a homomorphism `f : F → G` of commutative `p`-typical laws over a `ℚ`-algebra with
`p ≠ 0`, the expansion coefficients of `f` in `G` express `f'(0) ℓ_n(F)` in terms of the
logarithm coefficients of `G`. -/
theorem FormalGroupHom.coeff_one_mul_coeff_log_eq_sum_pTypicalCoeff [Algebra ℚ R]
    (f : FormalGroupHom F G) (hp : p ≠ 0) (hF : F.IsPTypical p) (hG : G.IsPTypical p) (n : ℕ) :
    coeff 1 f.toPowerSeries * coeff (p ^ n) F.log =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) G.log *
        (f.mapCurve F.tautologicalCurve).pTypicalCoeff hp j ^ (p ^ (n - j)) := by
  simpa only [FormalGroupHom.toPowerSeries_mapCurve, toPowerSeries_tautologicalCurve,
    PowerSeries.X_subst, f.subst_log, PowerSeries.coeff_smul, smul_eq_mul] using
    (hF.tautologicalCurve.mapCurve f).coeff_subst_log_eq_sum_pTypicalCoeff hG hp n

namespace FormalGroupIso

/-- **Ravenel's Lemma A2.1.26.** Let `e : F ≅ G` be an isomorphism out of a `p`-typical law `F`
over a ring in which every prime `q ≠ p` is invertible. Then `G` is `p`-typical if and only if
the inverse series is a formal-group sum `e⁻¹(X) = ∑^F_{j ≥ 0} t_j X ^ (p ^ j)` with `t_0` a
unit, that is, `e⁻¹(X)` agrees with `∑^F_{j < n} t_j X ^ (p ^ j)` below degree `p ^ n` for
every `n`. -/
theorem isPTypical_iff_exists_coeff_invHom_eq_coeff_sum (e : FormalGroupIso F G)
    (hF : F.IsPTypical p) (hp : p.Prime) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    G.IsPTypical p ↔ ∃ t : ℕ → R, IsUnit (t 0) ∧ ∀ n k, k < p ^ n →
      PowerSeries.coeff k e.invHom.toPowerSeries = PowerSeries.coeff k
        (∑ j ∈ Finset.range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
          (t j)).toPowerSeries := by
  rw [isPTypical_def, ← Curve.isPTypical_invHom_mapCurve_iff e,
    Curve.isPTypical_iff_exists_coeff_eq_coeff_sum hF hp hunit,
    FormalGroupHom.mapCurve_tautologicalCurve]
  refine ⟨fun ⟨t, h⟩ ↦ ⟨t, ?_, h⟩, fun ⟨t, _, h⟩ ↦ ⟨t, h⟩⟩
  rw [Curve.eq_pTypicalCoeff_of_coeff_eq_coeff_sum _ hp.one_lt h, Curve.pTypicalCoeff_zero]
  simpa using e.symm.isUnit_coeff_one

/-- **Ravenel's Lemma A2.1.26, strict form.** Let `e : F ≅ G` be a strict isomorphism out of a
`p`-typical law `F` over a ring in which every prime `q ≠ p` is invertible. Then `G` is
`p`-typical if and only if `e⁻¹(X) = ∑^F_{j ≥ 0} t_j X ^ (p ^ j)` with `t_0 = 1`. -/
theorem isPTypical_iff_exists_coeff_invHom_eq_coeff_sum_of_isStrict (e : FormalGroupIso F G)
    [e.IsStrict] (hF : F.IsPTypical p) (hp : p.Prime)
    (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    G.IsPTypical p ↔ ∃ t : ℕ → R, t 0 = 1 ∧ ∀ n k, k < p ^ n →
      PowerSeries.coeff k e.invHom.toPowerSeries = PowerSeries.coeff k
        (∑ j ∈ Finset.range n, F.monomialCurve (p ^ j) (pow_ne_zero j hp.ne_zero)
          (t j)).toPowerSeries := by
  rw [e.isPTypical_iff_exists_coeff_invHom_eq_coeff_sum hF hp hunit]
  refine ⟨fun ⟨t, _, h⟩ ↦ ⟨t, ?_, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, ht ▸ isUnit_one, h⟩⟩
  let γ : F.Curve := ⟨e.invHom.toPowerSeries, e.invHom.zero_constantCoeff⟩
  rw [γ.eq_pTypicalCoeff_of_coeff_eq_coeff_sum hp.one_lt h, Curve.pTypicalCoeff_zero]
  simpa [γ] using IsStrict.coeff_one (f := e.symm)

/-- For `p ≠ 0` and a strict isomorphism `e : F ≅ G` of commutative `p`-typical laws over a
`ℚ`-algebra, the degree-`p ^ n` coefficient of `log_G` is the sum of
`ℓ_(n-j)(F) t_j ^ (p ^ (n-j))` over `j ≤ n`, where `t_j` are the expansion coefficients of
`e⁻¹` in the law `F`. -/
theorem coeff_log_eq_sum_pTypicalCoeff [Algebra ℚ R]
    (e : FormalGroupIso F G) [e.IsStrict] (hp : p ≠ 0)
    (hF : F.IsPTypical p) (hG : G.IsPTypical p) (n : ℕ) :
    coeff (p ^ n) G.log =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log *
        (e.invHom.mapCurve G.tautologicalCurve).pTypicalCoeff hp j ^ (p ^ (n - j)) := by
  have hinv : coeff 1 e.invHom.toPowerSeries = 1 := by
    simpa only [symm_toHom] using IsStrict.coeff_one (f := e.symm)
  simpa only [hinv, one_mul] using
    e.invHom.coeff_one_mul_coeff_log_eq_sum_pTypicalCoeff hp hG hF n

/-- **Ravenel's Lemma A2.1.26, expansion form.** Let `e : F ≅ G` be an isomorphism out of a
`p`-typical law `F` over a ring in which every prime `q ≠ p` is invertible. Then `G` is
`p`-typical if and only if the formal-group expansion `e⁻¹(X) = ∑^F_{n ≥ 1} c_n X ^ n` of the
inverse series on `F` has no terms outside the degrees `p ^ i`. -/
theorem isPTypical_iff_forall_expansionCoeff_eq_zero (e : FormalGroupIso F G)
    (hF : F.IsPTypical p) (hp : p.Prime) (hunit : ∀ q : ℕ, q.Prime → q ≠ p → IsUnit (q : R)) :
    G.IsPTypical p ↔ ∀ n, (∀ k, n ≠ p ^ k) →
      (e.invHom.mapCurve G.tautologicalCurve).expansionCoeff n = 0 := by
  rw [isPTypical_def, ← Curve.isPTypical_invHom_mapCurve_iff e,
    Curve.isPTypical_iff_forall_expansionCoeff_eq_zero hF hp hunit]

end FormalGroupIso

end TauCeti

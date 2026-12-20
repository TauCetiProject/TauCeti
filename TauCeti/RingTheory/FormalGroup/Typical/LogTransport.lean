/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Typical.Expansion
import TauCeti.Algebra.Algebra.NatCast

/-!
# Logarithms under strict changes of p-typical coordinates

Let `p` be a nonzero natural number and write `ℓ_n(F)` for the coefficient of `X ^ (p ^ n)` in the
logarithm of a commutative formal group law `F` over a `ℚ`-algebra. For a strict isomorphism
`e : F ≅ G` of commutative `p`-typical laws, write the inverse as a sum in the source law
`e⁻¹(X) = ∑^F_{j ≥ 0} t_j X ^ (p ^ j)`. Then `t_0 = 1` and
`ℓ_n(G) = ∑_{j = 0}^n ℓ_(n-j)(F) t_j ^ (p ^ (n-j))`.
In particular, `ℓ_1(G) = ℓ_1(F) + t_1`. For prime `p` this is Ravenel's formula for the right
unit on logarithm coefficients, evaluated on a strict isomorphism. For nonprime `p`, the
typicality conditions test every prime, so the logarithms are linear and only `t_0` can be
nonzero, even when `p = 1`.

## Main results

* `FormalGroup.Curve.IsPTypical.coeff_subst_log_eq_sum_pTypicalCoeff` computes the coefficient
  of `X ^ (p ^ n)` in `log_F(γ(X))` for any `p`-typical curve `γ` on `F`. This generalizes
  the `p`-series calculation in `FormalGroup.natCast_mul_coeff_log_eq_sum_arakiCoeff`.
* `TauCeti.FormalGroupIso.coeff_log_eq_sum_pTypicalCoeff` gives the formula for `ℓ_n(G)`.

## References

* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*,
  Appendix A2, Lemma A2.1.26 (inverse expansion) and Theorem A2.1.27 (right unit), pp. 360–361.
-/

public section

open Finset FormalGroup TauCeti
open PowerSeries (coeff)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {F G : FormalGroup R} [F.IsComm] {p : ℕ}

/-- For `p ≠ 0` and a `p`-typical curve `γ` on a commutative `p`-typical law `F` over a
`ℚ`-algebra, the term `t_j X ^ (p ^ j)` of the expansion of `γ` contributes
`ℓ_(n-j)(F) t_j ^ (p ^ (n-j))` to the degree-`p ^ n` coefficient of `log_F(γ(X))` for `j ≤ n`. -/
theorem FormalGroup.Curve.IsPTypical.coeff_subst_log_eq_sum_pTypicalCoeff {γ : F.Curve}
    (hγ : γ.IsPTypical p) (hF : F.IsPTypical p) (hp : p ≠ 0) (n : ℕ) :
    coeff (p ^ n) (PowerSeries.subst γ.toPowerSeries F.log) =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log *
        γ.pTypicalCoeff hp j ^ (p ^ (n - j)) := by
  -- Truncating after index n preserves the logarithm coefficient in degree p ^ n.
  have h : coeff (p ^ n) (F.logHom.mapCurve γ).toPowerSeries = coeff (p ^ n)
      (F.logHom.mapCurve (∑ j ∈ range (n + 1), F.monomialCurve (p ^ j) (pow_ne_zero j hp)
        (γ.pTypicalCoeff hp j))).toPowerSeries := by
    apply FormalGroupHom.coeff_mapCurve_congr
    by_cases hprime : p.Prime
    · intro i hi
      exact hγ.coeff_eq_coeff_sum_pTypicalCoeff hF hprime
        (fun _ hq _ ↦ isUnit_natCast_of_ne_zero ℚ hq.ne_zero)
        (hi.trans_lt (Nat.pow_lt_pow_right hprime.one_lt (Nat.lt_succ_self n)))
    have : HasUniqueDiv R := .of_module_rat R
    exact fun i _ ↦ congrArg (fun δ : F.Curve ↦ coeff i δ.toPowerSeries)
      (hγ.eq_sum_pTypicalCoeff_of_not_prime hF hp hprime n)
  rw [FormalGroupHom.toPowerSeries_mapCurve, logHom_toPowerSeries,
    ← Curve.additiveToPowerSeriesHom_apply] at h
  -- Applying the logarithm to a curve commutes with both changes of parameter,
  -- X ↦ X ^ (p ^ j) and X ↦ t_j X.
  simp only [map_sum, monomialCurve_eq_verschiebungCurve_homothetyCurve,
    FormalGroupHom.mapCurve_verschiebungCurve, FormalGroupHom.mapCurve_homothetyCurve] at h
  refine h.trans (sum_congr rfl fun j hj ↦ ?_)
  rw [← pow_mul_pow_sub p (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  simp [PowerSeries.coeff_rescale, mul_comm]

/-- For `p ≠ 0` and a strict isomorphism `e : F ≅ G` of commutative `p`-typical laws over a
`ℚ`-algebra, the degree-`p ^ n` coefficient of `log_G` is the sum of
`ℓ_(n-j)(F) t_j ^ (p ^ (n-j))` over `j ≤ n`, where `t_j` are the expansion coefficients of
`e⁻¹` in the law `F`. -/
theorem TauCeti.FormalGroupIso.coeff_log_eq_sum_pTypicalCoeff [G.IsComm]
    (e : FormalGroupIso F G) [e.IsStrict] (hp : p ≠ 0)
    (hF : F.IsPTypical p) (hG : G.IsPTypical p) (n : ℕ) :
    coeff (p ^ n) G.log =
      ∑ j ∈ range (n + 1), coeff (p ^ (n - j)) F.log *
        (e.invHom.mapCurve G.tautologicalCurve).pTypicalCoeff hp j ^ (p ^ (n - j)) := by
  -- The inverse is strict, so its linear coefficient in logarithm naturality is one.
  have hinv : coeff 1 e.invHom.toPowerSeries = 1 := by
    simpa only [FormalGroupIso.symm_toHom] using FormalGroupIso.IsStrict.coeff_one (f := e.symm)
  rw [← (hG.tautologicalCurve.mapCurve e.invHom).coeff_subst_log_eq_sum_pTypicalCoeff hF hp]
  simp only [FormalGroupHom.toPowerSeries_mapCurve, toPowerSeries_tautologicalCurve,
    PowerSeries.X_subst, FormalGroupHom.subst_log, hinv, one_smul]

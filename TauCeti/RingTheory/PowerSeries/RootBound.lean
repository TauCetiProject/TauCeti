/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Root bounds and root counts for distinguished polynomials

A monic polynomial distinguished in its full degree at a positive radius has all its roots
in the corresponding closed disc. This uses only the Gauss-norm coefficient bounds, without
Weierstrass division or preparation, and applies over ultrametric seminormed rings with
power-multiplicative seminorm, without completeness or commutativity. It supplies the outer root
bound for quotients of preparation polynomials at nested radii.

The polynomial root estimate is
`Polynomial.Monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero`.

Over an ultrametric normed field the two dominant degrees of a polynomial `P` at a radius `c`,
when they exist, count its roots, with multiplicity: the distinguished degree (the last index
attaining the Gauss norm) bounds the number of roots in the closed disc `‖x‖ ≤ c`, and the lowest
dominant degree (the first index attaining a positive Gauss norm) bounds the number in the open
disc `‖x‖ < c`. Both exist for a nonzero polynomial at a radius `c > 0`, but neither does for
`P = X` at `c = 0`. If `c ≥ 0`, `P` splits and the degree exists, the bound is an equality, so when
both degrees exist their difference counts the roots on the sphere `‖x‖ = c`. At a radius `c > 0`,
the linear factor `X - b` has distinguished degree `1` or `0` according as `‖b‖ ≤ c` or not, and
lowest dominant degree `1` or `0` according as `‖b‖ < c` or not; both degrees add under products,
and the factor of `P` without roots contributes nonnegative degrees. No valuation, Newton polygon
or completeness is involved; the counts in terms of the endpoints of a finite Newton face for a
real additive valuation are `Polynomial.card_filter_roots_lt_addValuation` and
`Polynomial.card_filter_roots_le_addValuation`.

## Main results

* `TauCeti.PowerSeries.IsDistinguished.norm_le_of_eval_eq_zero`: over an ultrametric seminormed
  ring with power-multiplicative seminorm, the roots of a monic polynomial distinguished in its
  full degree at a radius `c > 0` lie in the closed disc of radius `c`.
* `TauCeti.PowerSeries.gaussNorm_X_sub_C`: the Gauss norm of `X - b` at a radius `c` is `max c ‖b‖`.
* `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_norm_le_le` and
  `TauCeti.PowerSeries.IsDistinguished.card_filter_roots_norm_le_eq`: the distinguished degree
  bounds, and for a split polynomial at a radius `c ≥ 0` equals, the number of roots in the closed
  disc.
* `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_norm_lt_le` and
  `TauCeti.PowerSeries.IsLowestDominant.card_filter_roots_norm_lt_eq`: the same for the lowest
  dominant degree and the open disc.
* `TauCeti.PowerSeries.card_filter_roots_norm_eq_eq`: for a split polynomial the difference of the
  two degrees at a radius `c ≥ 0` is the number of roots on the sphere.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.2.2.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti.PowerSeries

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {c : ℝ} {s : ℕ}

/-- Over an ultrametric seminormed ring with power-multiplicative seminorm, every root of a
monic polynomial distinguished in its full degree at a radius `c > 0` lies in the closed disc
`‖x‖ ≤ c`. The coefficient ring need not be complete, commutative or a field, and its seminorm
need not be multiplicative. -/
theorem IsDistinguished.norm_le_of_eval_eq_zero (hR : IsPowMul (‖·‖ : R → ℝ)) {P : Polynomial R}
    (hP : IsDistinguished c s (P : PowerSeries R)) (hc : 0 < c)
    (hm : P.IsMonicOfDegree s) {x : R} (hx : P.eval x = 0) : ‖x‖ ≤ c := by
  have : Nontrivial R := nontrivial_of_ne _ _ hP.coeff_ne_zero
  obtain ⟨i, hi, hxi⟩ := hm.monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero norm_nonneg
    norm_mul_le hR IsUltrametricDist.isNonarchimedean_norm hx
  rw [hm.natDegree_eq] at hi hxi
  have hcoeff : ‖P.coeff i‖ * c ^ i ≤ c ^ s := by
    refine le_trans ?_ (mul_le_of_le_one_left (pow_nonneg hc.le s) hR.map_one_le_one)
    simpa [← hP.norm_coeff_mul_pow_eq, hm.coeff_coe_self] using
      _root_.PowerSeries.le_gaussNorm norm c (P : PowerSeries R) hP.hasGaussNorm i
  have hpow : ‖x‖ ^ (s - i) ≤ c ^ (s - i) := by
    apply (mul_le_mul_iff_left₀ (pow_pos hc i)).mp
    calc ‖x‖ ^ (s - i) * c ^ i ≤ ‖P.coeff i‖ * c ^ i :=
           mul_le_mul_of_nonneg_right hxi (pow_nonneg hc.le i)
      _ ≤ c ^ (s - i) * c ^ i := by
           simpa only [← pow_add, Nat.sub_add_cancel hi.le] using hcoeff
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc.le (Nat.sub_ne_zero_of_lt hi)).mp hpow

section LinearFactor

variable {R : Type*} [NormedRing R] [NormOneClass R] {c : ℝ}

/-- The Gauss norm at a radius `c` of the linear series `X - b` is `max c ‖b‖`. This is the
power series counterpart of `Polynomial.gaussNorm_X_sub_C`, for a norm that need not be
multiplicative. -/
@[simp]
theorem gaussNorm_X_sub_C (b : R) :
    (PowerSeries.X - PowerSeries.C b : PowerSeries R).gaussNorm norm c = max c ‖b‖ := by
  have : Nontrivial R := NormOneClass.nontrivial
  have hle : ∀ m, ‖(PowerSeries.X - PowerSeries.C b : PowerSeries R).coeff m‖ * c ^ m ≤
      max c ‖b‖ := by
    rintro (_ | _ | m) <;> simp [PowerSeries.coeff_X]
  have hb : BddAbove (Set.range fun m ↦
      ‖(PowerSeries.X - PowerSeries.C b : PowerSeries R).coeff m‖ * c ^ m) :=
    ⟨_, Set.forall_mem_range.mpr hle⟩
  refine le_antisymm ((PowerSeries.gaussNorm_eq _ _ _).trans_le (ciSup_le hle)) (max_le ?_ ?_)
  · simpa using PowerSeries.le_gaussNorm norm c _ hb 1
  · simpa using PowerSeries.le_gaussNorm norm c _ hb 0

/-- A linear polynomial `X - b` whose root lies outside the closed disc of radius `c > 0` is
distinguished of degree `0` at `c`: its Gauss norm `‖b‖` is attained only by the constant term. -/
theorem isDistinguished_zero_X_sub_C (hc : 0 < c) {b : R} (hb : c < ‖b‖) :
    IsDistinguished c 0 (PowerSeries.X - PowerSeries.C b) := by
  have : Nontrivial R := NormOneClass.nontrivial
  have hn := gaussNorm_X_sub_C (c := c) b
  rw [max_eq_right hb.le] at hn
  refine ⟨by simp [hn], fun m hm ↦ ?_⟩
  rw [hn]
  rcases m with _ | _ | m
  · omega
  · simpa using hb
  · simpa [PowerSeries.coeff_X, PowerSeries.coeff_C] using hc.trans hb

/-- A linear polynomial `X - b` whose root lies outside the open disc of radius `c > 0` has
lowest dominant degree `0` at `c`: its Gauss norm `‖b‖` is attained by the constant term. -/
theorem isLowestDominant_zero_X_sub_C (hc : 0 < c) {b : R} (hb : c ≤ ‖b‖) :
    IsLowestDominant c 0 (PowerSeries.X - PowerSeries.C b) := by
  have hn := gaussNorm_X_sub_C (c := c) b
  rw [max_eq_right hb] at hn
  exact ⟨by rw [hn]; exact hc.trans_le hb, by simp [hn], fun m hm ↦ absurd hm m.not_lt_zero⟩

end LinearFactor

section Field

variable {K : Type*} [NormedField K] {c : ℝ} {d l : ℕ} {P : Polynomial K}

/-- A polynomial that is nonzero as a power series is the product of the linear factors over its
roots and a cofactor that is nonzero as a power series. -/
private theorem exists_prod_roots_mul_eq (hP : (P : PowerSeries K) ≠ 0) :
    ∃ q : Polynomial K, (q : PowerSeries K) ≠ 0 ∧
      (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod * q = P := by
  obtain ⟨q, hq, -, -⟩ := P.exists_prod_multiset_X_sub_C_mul
  refine ⟨q, fun h ↦ hP ?_, hq⟩
  rw [← hq, Polynomial.coe_eq_zero_iff.mp h, mul_zero, Polynomial.coe_zero]

variable [IsUltrametricDist K]

/-- A product of linear factors `∏ (X - a)` is distinguished at the radius `c > 0` of degree the
number of its roots in the closed disc of radius `c`, counted with multiplicity. -/
theorem isDistinguished_multiset_prod_X_sub_C (hc : 0 < c) (s : Multiset K) :
    IsDistinguished c (s.filter (‖·‖ ≤ c)).card
      ((s.map fun a ↦ (Polynomial.X - Polynomial.C a : Polynomial K)).prod : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isDistinguished_monomial hc (one_ne_zero (α := K)) 0
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C, Multiset.filter_cons]
    by_cases ha : ‖a‖ ≤ c
    · simpa [ha, add_comm] using (isDistinguished_X_sub_C hc ha).mul ih hc (norm_mul _ _)
    · simpa [ha] using
        (isDistinguished_zero_X_sub_C hc (not_le.mp ha)).mul ih hc (norm_mul _ _)

/-- A product of linear factors `∏ (X - a)` has lowest dominant degree at the radius `c > 0` the
number of its roots in the open disc of radius `c`, counted with multiplicity. -/
theorem isLowestDominant_multiset_prod_X_sub_C (hc : 0 < c) (s : Multiset K) :
    IsLowestDominant c (s.filter (‖·‖ < c)).card
      ((s.map fun a ↦ (Polynomial.X - Polynomial.C a : Polynomial K)).prod : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty => simpa using isLowestDominant_monomial hc (one_ne_zero (α := K)) 0
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C, Multiset.filter_cons]
    by_cases ha : ‖a‖ < c
    · simpa [ha, add_comm] using
        (isLowestDominant_X_sub_C ha).mul ih hc (norm_mul _ _)
    · simpa [ha] using
        (isLowestDominant_zero_X_sub_C hc (not_lt.mp ha)).mul ih hc (norm_mul _ _)

/-- **Roots in the closed disc.** A polynomial over an ultrametric normed field distinguished of
degree `d` at the radius `c` has at most `d` roots `x` with `‖x‖ ≤ c`, counted with
multiplicity. -/
theorem IsDistinguished.card_filter_roots_norm_le_le
    (hP : IsDistinguished c d (P : PowerSeries K)) :
    (P.roots.filter (‖·‖ ≤ c)).card ≤ d := by
  rcases lt_or_ge 0 c with hc | hc
  · obtain ⟨q, hq0, hq⟩ := exists_prod_roots_mul_eq hP.ne_zero
    obtain ⟨e, he⟩ := exists_isDistinguished hc (isRestricted_polynomial q) hq0
    have h := (isDistinguished_multiset_prod_X_sub_C hc P.roots).mul he hc (norm_mul _ _)
    rw [← Polynomial.coe_mul, hq] at h
    exact (hP.unique h).symm ▸ Nat.le_add_right _ _
  · -- at a radius `c ≤ 0` the only possible root is `0`, and it is not a root
    have hroot : ∀ x ∈ P.roots, ¬ ‖x‖ ≤ c := by
      intro x hx hxc
      have hc0 : c = 0 := le_antisymm hc ((norm_nonneg x).trans hxc)
      have hx0 : x = 0 := norm_le_zero_iff.mp (hc0 ▸ hxc)
      subst hc0 hx0
      have h0 := Polynomial.coeff_zero_eq_zero_of_zero_isRoot (Polynomial.mem_roots'.mp hx).2
      exact hP.constantCoeff_ne_zero_of_radius_eq_zero (by simpa using h0)
    rw [Multiset.filter_eq_nil.mpr hroot]
    simp

/-- **Roots in the closed disc of a split polynomial.** A split polynomial over an ultrametric
normed field distinguished of degree `d` at the radius `c ≥ 0` has exactly `d` roots `x` with
`‖x‖ ≤ c`, counted with multiplicity. -/
theorem IsDistinguished.card_filter_roots_norm_le_eq (hP : IsDistinguished c d (P : PowerSeries K))
    (hc : 0 ≤ c) (hs : P.Splits) : (P.roots.filter (‖·‖ ≤ c)).card = d := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl := hP.degree_eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp hP.card_filter_roots_norm_le_le
  have hlc : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (mt Polynomial.coe_eq_zero_iff.mpr hP.ne_zero)
  have h := (isDistinguished_monomial hc hlc 0).mul
    (isDistinguished_multiset_prod_X_sub_C hc P.roots) hc (norm_mul _ _)
  rw [PowerSeries.monomial_zero_eq_C_apply, ← Polynomial.coe_C, ← Polynomial.coe_mul,
    ← hs.eq_prod_roots, zero_add] at h
  exact hP.unique h |>.symm

/-- **Roots in the open disc.** A polynomial over an ultrametric normed field with lowest dominant
degree `l` at the radius `c` has at most `l` roots `x` with `‖x‖ < c`, counted with
multiplicity. -/
theorem IsLowestDominant.card_filter_roots_norm_lt_le
    (hP : IsLowestDominant c l (P : PowerSeries K)) :
    (P.roots.filter (‖·‖ < c)).card ≤ l := by
  rcases lt_or_ge 0 c with hc | hc
  · obtain ⟨q, hq0, hq⟩ := exists_prod_roots_mul_eq hP.ne_zero
    obtain ⟨e, he⟩ := exists_isLowestDominant hc (isRestricted_polynomial q) hq0
    have h := (isLowestDominant_multiset_prod_X_sub_C hc P.roots).mul he hc (norm_mul _ _)
    rw [← Polynomial.coe_mul, hq] at h
    exact (hP.unique h).symm ▸ Nat.le_add_right _ _
  · rw [Multiset.filter_eq_nil.mpr fun x _ hx ↦ (hx.trans_le hc).not_ge (norm_nonneg x)]
    simp

/-- **Roots in the open disc of a split polynomial.** A split polynomial over an ultrametric normed
field with lowest dominant degree `l` at the radius `c ≥ 0` has exactly `l` roots `x` with
`‖x‖ < c`, counted with multiplicity. -/
theorem IsLowestDominant.card_filter_roots_norm_lt_eq
    (hP : IsLowestDominant c l (P : PowerSeries K)) (hc : 0 ≤ c) (hs : P.Splits) :
    (P.roots.filter (‖·‖ < c)).card = l := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl := hP.degree_eq_zero_of_radius_eq_zero
    exact Nat.le_zero.mp hP.card_filter_roots_norm_lt_le
  have hlc : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (mt Polynomial.coe_eq_zero_iff.mpr hP.ne_zero)
  have h0 := isLowestDominant_monomial hc hlc 0
  have h := h0.mul (isLowestDominant_multiset_prod_X_sub_C hc P.roots) hc (norm_mul _ _)
  rw [PowerSeries.monomial_zero_eq_C_apply, ← Polynomial.coe_C, ← Polynomial.coe_mul,
    ← hs.eq_prod_roots, zero_add] at h
  exact hP.unique h |>.symm

/-- **Roots on the sphere of a split polynomial.** A split polynomial over an ultrametric normed
field distinguished of degree `d` and with lowest dominant degree `l` at the radius `c ≥ 0` has
exactly `d - l` roots `x` with `‖x‖ = c`, counted with multiplicity. -/
theorem card_filter_roots_norm_eq_eq (hd : IsDistinguished c d (P : PowerSeries K))
    (hl : IsLowestDominant c l (P : PowerSeries K)) (hc : 0 ≤ c) (hs : P.Splits) :
    (P.roots.filter (‖·‖ = c)).card = d - l := by
  have h : P.roots.filter (‖·‖ < c) + P.roots.filter (‖·‖ = c) = P.roots.filter (‖·‖ ≤ c) := by
    rw [Multiset.filter_add_filter,
      (Multiset.filter_eq_nil (p := fun x ↦ ‖x‖ < c ∧ ‖x‖ = c)).mpr fun x _ h ↦ h.1.ne h.2,
      add_zero]
    exact Multiset.filter_congr fun x _ ↦ le_iff_lt_or_eq.symm
  have hcard := congrArg Multiset.card h
  rw [Multiset.card_add, hd.card_filter_roots_norm_le_eq hc hs,
    hl.card_filter_roots_norm_lt_eq hc hs] at hcard
  omega

end Field

end TauCeti.PowerSeries

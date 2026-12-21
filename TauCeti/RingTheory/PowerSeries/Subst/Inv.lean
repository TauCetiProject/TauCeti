/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Substitution
import all Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Power series with a left inverse for substitution

Mathlib constructs the inverse for substitution of a power series `Q = uX + ⋯` whose linear
coefficient `u` is a unit (`PowerSeries.substInvOfIsUnit`). This file records the converse: if a
power series `Q` with nilpotent constant coefficient, so that it can be substituted, has a left
inverse `P` for substitution, `P(Q) = X`, then the linear coefficient of `Q` is a unit. Indeed the
chain rule gives `P'(Q) * Q' = 1`, so the derivative `Q'` is a unit of `R⟦X⟧`, and its constant
coefficient is the linear coefficient of `Q`.

If moreover `Q` has zero constant coefficient, then `Q` is `X` times a unit of `R⟦X⟧`, which is the
form used to change formal parameters.

The compositional inverse of `X + a X²` is `X C(-a X) = ∑_{n ≥ 0} (-a)ⁿ Cₙ X^(n + 1)`, where
`C = ∑ Cₙ Xⁿ` is the generating series of the Catalan numbers (`PowerSeries.catalanSeries`). For
`a = 1` the inverse of `X + X²` is `X - X² + 2 X³ - 5 X⁴ + 14 X⁵ - ⋯`. The series `y = X C(-a X)`
satisfies `y + a y² = X` by the quadratic identity `C = 1 + X C²`
(`PowerSeries.catalanSeries_sq_mul_X_add_one`).

## Main results

* `PowerSeries.isUnit_coeff_one_of_subst_eq_X`: if `Q` can be substituted and `P(Q) = X`, then the
  linear coefficient of `Q` is a unit.
* `PowerSeries.exists_unit_eq_X_mul_of_subst_eq_X`: if `constantCoeff Q = 0` and `P(Q) = X`, then
  `Q = X * v` for a unit `v` of `R⟦X⟧`.
* `PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit`: substituting a series `P = u X + ⋯` with
  `u` a unit is undone by substituting its compositional inverse: `f(P) = g ↔ f = g(P⁻¹)`, so `f`
  is determined by `f(P)`.
* `PowerSeries.map_substInvOfIsUnit`: coefficient maps commute with the explicit construction
  `substInvOfIsUnit` for any series with a unit linear coefficient; it is a compositional inverse
  when the constant coefficient is zero.
* `PowerSeries.substInvOfIsUnit_add_C`: adding a constant to the input series does not change
  `substInvOfIsUnit`, whose recursion only reads the coefficients of positive degree.
  `PowerSeries.map_substInvOfIsUnit_add_C` combines this with a coefficient map.
* `PowerSeries.substInvOfIsUnit_congr`: `substInvOfIsUnit` respects equality of the input series,
  independently of the `IsUnit` proof witnesses.
* `PowerSeries.substInvOfIsUnit_ne_zero`: over a nontrivial ring the compositional inverse of a
  series with unit linear coefficient is nonzero.
* `PowerSeries.substInvOfIsUnit_X_add_C_mul_X_sq`,
  `PowerSeries.coeff_succ_substInvOfIsUnit_X_add_C_mul_X_sq`: the compositional inverse of
  `X + a X²` is `X C(-a X)`, with coefficient `(-a)ⁿ Cₙ` at `X^(n + 1)`.
-/

public section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- A power series `Q` with nilpotent constant coefficient that has a left inverse `P` for
substitution, `P(Q) = X`, has a unit of `R` as its linear coefficient. -/
theorem isUnit_coeff_one_of_subst_eq_X {P Q : R⟦X⟧} (hQ : HasSubst Q) (h : P.subst Q = X) :
    IsUnit (coeff 1 Q) := by
  -- by the chain rule, `P'(Q) * Q' = 1`
  have hd : (d⁄dX P).subst Q * d⁄dX Q = 1 := by rw [← derivative_subst hQ, h, derivative_X]
  -- so `Q'` is a unit, and its constant coefficient is the linear coefficient of `Q`
  simpa only [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, Nat.cast_zero, zero_add,
    mul_one] using isUnit_iff_constantCoeff.mp (.of_mul_eq_one_right _ hd)

/-- A power series `Q` with zero constant coefficient that has a left inverse `P` for
substitution, `P(Q) = X`, is `X` times a unit of `R⟦X⟧`. -/
theorem exists_unit_eq_X_mul_of_subst_eq_X {P Q : R⟦X⟧} (hQ : constantCoeff Q = 0)
    (h : P.subst Q = X) : ∃ v : R⟦X⟧ˣ, Q = X * (v : R⟦X⟧) := by
  have hu := isUnit_coeff_one_of_subst_eq_X (.of_constantCoeff_zero' hQ) h
  obtain ⟨b, rfl⟩ := X_dvd_iff.mpr hQ
  -- the linear coefficient of `X * b` is the constant coefficient of `b`
  rw [coeff_succ_X_mul 0 b, coeff_zero_eq_constantCoeff_apply] at hu
  obtain ⟨v, rfl⟩ := isUnit_iff_constantCoeff.mpr hu
  exact ⟨v, rfl⟩

/-- Substituting a series `P = u X + ⋯` with `u` a unit is undone by substituting its
compositional inverse: `f(P) = g` if and only if `f = g(P⁻¹)`. In particular a power series `f` is
determined by `f(P)`. -/
theorem subst_eq_iff_eq_subst_substInvOfIsUnit {P : R⟦X⟧} (hP : constantCoeff P = 0)
    (hP' : IsUnit (coeff 1 P)) {f g : R⟦X⟧} :
    f.subst P = g ↔ f = g.subst (P.substInvOfIsUnit hP') := by
  have hP₀ : HasSubst P := .of_constantCoeff_zero' hP
  have hQ := HasSubst.substInvOfIsUnit P hP'
  constructor <;> rintro rfl
  · rw [subst_comp_subst_apply hP₀ hQ, P.subst_substInvOfIsUnit_right hP hP', X_subst]
  · rw [subst_comp_subst_apply hQ hP₀, P.subst_substInvOfIsUnit_left hP hP', X_subst]

/-- The explicit construction `substInvOfIsUnit` respects equality of the input series,
independently of the `IsUnit` proof witnesses. -/
theorem substInvOfIsUnit_congr {P Q : R⟦X⟧} (h : P = Q)
    (hP : IsUnit (coeff 1 P)) (hQ : IsUnit (coeff 1 Q)) :
    P.substInvOfIsUnit hP = Q.substInvOfIsUnit hQ := by
  subst h; rfl

/-- The coefficients of the explicit construction `substInvFun` commute with ring homomorphisms
and ignore the constant coefficient of the input series, for any series with an invertible linear
coefficient. -/
private theorem map_substInvFun_add_C {S : Type*} [CommRing S] (f : R →+* S) (P : R⟦X⟧) (c : S)
    [Invertible (coeff 1 P)] [Invertible (coeff 1 (P.map f + C c))] (n : ℕ) :
    f (substInvFun P n) = substInvFun (P.map f + C c) n := by
  have hinv : f (⅟(coeff 1 P)) = ⅟(coeff 1 (P.map f + C c)) := by
    let _ : Invertible (f (coeff 1 P)) :=
      ‹Invertible (coeff 1 (P.map f + C c))›.copy _ (by simp)
    convert map_invOf f (coeff 1 P) using 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [substInvFun]
    | 1, _ => simp [substInvFun, hinv]
    | m + 2, ih =>
      have hS0 : constantCoeff (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | k, hk⟩
        · simp [substInvFun]
        · simp [map_pow]
      have hS : HasSubst (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val) :=
        .of_constantCoeff_zero' hS0
      have hSf : HasSubst (map f (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val)) :=
        .of_constantCoeff_zero' (by
          rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
            hS0, map_zero])
      have key : map f (P.subst (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val)) =
          ((P.map f).subst (map f (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val))) :=
        map_subst hS P
      have hSm : map f (∑ i : Fin (m + 2), C (substInvFun P i.val) * X ^ i.val) =
          ∑ i : Fin (m + 2), C (substInvFun (P.map f + C c) i.val) * X ^ i.val := by
        simp only [map_sum, map_mul, map_C, map_pow, map_X]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ih i (by omega)]
      rw [substInvFun, substInvFun, map_mul, map_neg, hinv, ← coeff_map, key, ← hSm,
        subst_add hSf, subst_C, ← C_apply]
      · congr 1
        simp
      all_goals omega

/-- Applying a ring homomorphism `f` to the coefficients commutes with the explicit construction
`substInvOfIsUnit`, which moreover ignores the constant coefficient: the image under `f` of the
construction for `P` is the construction for `P.map f + C c`, for any constant `c`. Only the linear
coefficient of `P` needs to be a unit. -/
theorem map_substInvOfIsUnit_add_C {S : Type*} [CommRing S] (f : R →+* S) {P : R⟦X⟧} (c : S)
    (hP' : IsUnit (coeff 1 P)) :
    (P.substInvOfIsUnit hP').map f =
      (P.map f + C c).substInvOfIsUnit (by simpa [coeff_C] using hP'.map f) := by
  have hPf : IsUnit (coeff 1 (P.map f + C c)) := by simpa [coeff_C] using hP'.map f
  let := hP'.invertible
  let := hPf.invertible
  ext n
  simp only [substInvOfIsUnit, substInv, coeff_map, coeff_mk]
  exact map_substInvFun_add_C f P c n

/-- Applying a ring homomorphism to the coefficients commutes with the explicit construction
`substInvOfIsUnit`, for any series `P` whose linear coefficient is a unit; no condition on the
constant coefficient of `P` is needed. When `constantCoeff P = 0` this construction is the
compositional inverse of `P`. -/
@[simp]
theorem map_substInvOfIsUnit {S : Type*} [CommRing S] (f : R →+* S) {P : R⟦X⟧}
    (hP' : IsUnit (coeff 1 P)) :
    (P.substInvOfIsUnit hP').map f =
      (P.map f).substInvOfIsUnit (by simpa only [coeff_map] using hP'.map f) := by
  rw [map_substInvOfIsUnit_add_C f 0 hP']
  exact substInvOfIsUnit_congr (by simp) _ _

/-- The explicit construction `substInvOfIsUnit` ignores the constant coefficient of the input
series: adding a constant `c` to `P` does not change it. -/
@[simp]
theorem substInvOfIsUnit_add_C (P : R⟦X⟧) (c : R) (h : IsUnit (coeff 1 (P + C c))) :
    (P + C c).substInvOfIsUnit h = P.substInvOfIsUnit (by simpa [coeff_C] using h) := by
  have hP : IsUnit (coeff 1 P) := by simpa [coeff_C] using h
  -- `map_substInvOfIsUnit_add_C` at the identity ring homomorphism, using `map_id` on both sides.
  calc (P + C c).substInvOfIsUnit h
      = (P.map (RingHom.id R) + C c).substInvOfIsUnit (by simpa [coeff_C] using hP) :=
        substInvOfIsUnit_congr (by rw [map_id, id_eq]) _ _
    _ = (P.substInvOfIsUnit hP).map (RingHom.id R) := (map_substInvOfIsUnit_add_C _ c hP).symm
    _ = P.substInvOfIsUnit hP := by rw [map_id, id_eq]

/-- Over a nontrivial commutative ring, the compositional inverse of a power series with unit
linear coefficient is nonzero, its linear coefficient being a unit. -/
theorem substInvOfIsUnit_ne_zero [Nontrivial R] (g : R⟦X⟧) (hg₁ : IsUnit (coeff 1 g)) :
    substInvOfIsUnit g hg₁ ≠ 0 := by
  intro h
  have h1 : IsUnit (coeff 1 (substInvOfIsUnit g hg₁)) := by
    rw [coeff_one_substInvOfIsUnit]
    exact Units.isUnit _
  rw [h, map_zero] at h1
  exact not_isUnit_zero h1

/-- The compositional inverse of `X + a X²` is `X C(-a X)`, where `C` is the generating series of
the Catalan numbers. -/
theorem substInvOfIsUnit_X_add_C_mul_X_sq (a : R) (h : IsUnit (coeff 1 (X + C a * X ^ 2))) :
    (X + C a * X ^ 2).substInvOfIsUnit h =
      X * rescale (-a) (catalanSeries.map (Nat.castRingHom R)) := by
  -- the quadratic identity `C = 1 + X C²`, rescaled by `-a`
  have hc := congrArg (fun f ↦ rescale (-a) (f.map (Nat.castRingHom R)))
    catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X, rescale_X, map_neg] at hc
  generalize rescale (-a) (catalanSeries.map (Nat.castRingHom R)) = c at hc ⊢
  have hy : HasSubst (X * c) := .of_constantCoeff_zero' (by simp)
  refine (eq_substInvOfIsUnit_of_subst_eq_X _ (by simp) h hy ?_).symm
  rw [subst_add hy, subst_mul hy, subst_pow hy, subst_X hy, subst_C, ← C_apply]
  linear_combination -X * hc

/-- The coefficient of `X^(n + 1)` in the compositional inverse of `X + a X²` is `(-a)ⁿ Cₙ`, where
`Cₙ` is the `n`-th Catalan number. -/
@[simp]
theorem coeff_succ_substInvOfIsUnit_X_add_C_mul_X_sq (a : R)
    (h : IsUnit (coeff 1 (X + C a * X ^ 2))) (n : ℕ) :
    coeff (n + 1) ((X + C a * X ^ 2).substInvOfIsUnit h) = (-a) ^ n * catalan n := by
  simp [substInvOfIsUnit_X_add_C_mul_X_sq, catalanSeries_coeff]

end PowerSeries

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.AdjoinRoot.Localization

/-!
# The chart at infinity of the quadratic pinching cubic

The pinch of `R[t]` along `q = t ^ 2 + a t + b` is the affine plane cubic
`V ^ 2 + a U V + b U ^ 2 = U ^ 3` (`TauCeti.quotientPinchRelationAlgEquiv`). Its projective closure
is `Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3`, the Weierstrass cubic `TauCeti.pinchCubic a b`. On the
chart `Y ≠ 0`, with coordinates `u = X / Y` and `z = Z / Y`, the equation becomes

`Q∞(u) z = u ^ 3`,  where `Q∞(u) = 1 + a u + b u ^ 2`

is the reciprocal `u ^ 2 q(1 / u)` of `q` (`TauCeti.reflect_two_X_sq_add_C_mul_X_add_C`). Since
`Q∞` has constant term one, it is coprime to `u ^ 3`: explicitly

`Q∞(u) (1 - a u + (a ^ 2 - b) u ^ 2) = 1 + u ^ 3 ((a ^ 3 - 2 a b) + b (a ^ 2 - b) u)`.

Hence `z = u ^ 3 / Q∞(u)` on this chart, and its ring `R[u][z] / (Q∞(u) z - u ^ 3)` is the
localization `R[u][1 / Q∞(u)]`. Geometrically, the chart is the principal open `D(Q∞)` of the
affine `u`-line, through `AlgebraicGeometry.IsOpenImmersion.of_isLocalization`; it contains the
point at infinity `u = z = 0` of the cubic, which is a smooth point.

Since `Q∞` is a unit on the chart, `z = D∞ u ^ 3` for its inverse `D∞`, and so `z` and `u` vanish
at the same points: `D(z) = D(u)` in the spectrum of the chart ring. The open `D(u)` is where the
chart at infinity overlaps the affine chart `Z ≠ 0` of the cubic; its ring, the localization of the
chart ring at `u`, is the localization of `R[u]` away from `u Q∞(u)`.

Everything here works over an arbitrary commutative ring `R`, with no assumption on `a` or `b`.
The integer `2` in the Bézout identity is a numeral of `R`, never inverted.

## Main definitions

* `TauCeti.pinchInfinityPoly a b`: the polynomial `Q∞ = 1 + a u + b u ^ 2`.
* `TauCeti.pinchInfinityChart a b`: the chart ring `R[u][z] / (Q∞(u) z - u ^ 3)`, as an
  abbreviation of the `AdjoinRoot`.
* `TauCeti.pinchInfinityInv a b`: the element
  `D∞ = (1 - a u + (a ^ 2 - b) u ^ 2) - ((a ^ 3 - 2 a b) + b (a ^ 2 - b) u) z` of the chart ring.

## Main results

* `TauCeti.reflect_two_X_sq_add_C_mul_X_add_C`: `Q∞` is the reflection of `t ^ 2 + a t + b` at
  degree two.
* `TauCeti.pinchInfinityPoly_mul`: the Bézout identity above.
* `TauCeti.isCoprime_pinchInfinityPoly_X_pow_three`: `Q∞` and `u ^ 3` are coprime.
* `TauCeti.adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv`,
  `TauCeti.isUnit_adjoinRootOf_pinchInfinityPoly`, `TauCeti.isUnit_pinchInfinityInv`:
  `Q∞ D∞ = 1` in the chart ring, so `Q∞` and `D∞` are units there.
* `TauCeti.isLocalization_away_pinchInfinityPoly`: the chart ring
  `R[u][z] / (Q∞(u) z - u ^ 3)` is the localization of `R[u]` away from `Q∞`; the isomorphism with
  `Localization.Away Q∞` is `AdjoinRoot.awayEquivOfIsCoprime`, sending `z` to `u ^ 3 / Q∞`.
* `TauCeti.awayEquivOfIsCoprime_pinchInfinityPoly_symm_invSelf`: that isomorphism sends `1 / Q∞`
  to `D∞`.
* `TauCeti.root_eq_pinchInfinityInv_mul`: `z = D∞ u ^ 3` in the chart ring.
* `TauCeti.isUnit_map_root_pinchInfinityChart_iff`: under any ring map out of the chart ring, `z`
  becomes a unit exactly when `u` does.
* `TauCeti.basicOpen_root_pinchInfinityChart_eq_basicOpen_X`: `D(z) = D(u)` in the spectrum of the
  chart ring.
* `TauCeti.isLocalization_away_X_mul_pinchInfinityPoly`: a localization of the chart ring at `u`
  is a localization of `R[u]` away from `u Q∞(u)`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the one-component conductor square and Proposition 3.2).
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] (a b : R)

/-- The polynomial `Q∞(u) = 1 + a u + b u ^ 2`. In the chart `Y ≠ 0` of the cubic
`Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3`, with `u = X / Y` and `z = Z / Y`, the equation reads
`Q∞(u) z = u ^ 3`. It is the reciprocal of `t ^ 2 + a t + b`
(`TauCeti.reflect_two_X_sq_add_C_mul_X_add_C`). -/
def pinchInfinityPoly : R[X] :=
  1 + C a * X + C b * X ^ 2

theorem pinchInfinityPoly_def : pinchInfinityPoly a b = 1 + C a * X + C b * X ^ 2 :=
  (rfl)

/-- **`Q∞` is the reciprocal of the monic quadratic `t ^ 2 + a t + b`**: its reflection at
degree two, `u ^ 2 q(1 / u)`. -/
theorem reflect_two_X_sq_add_C_mul_X_add_C :
    reflect 2 (X ^ 2 + C a * X + C b) = pinchInfinityPoly a b := by
  rw [show C a * X = C a * X ^ 1 by rw [pow_one], reflect_add, reflect_add, reflect_monomial,
    reflect_C_mul_X_pow, reflect_C, pinchInfinityPoly_def, revAt_le le_rfl, revAt_le one_le_two]
  simp only [tsub_self, pow_zero]
  ring

@[simp]
theorem eval_pinchInfinityPoly (u : R) :
    (pinchInfinityPoly a b).eval u = 1 + a * u + b * u ^ 2 := by
  simp [pinchInfinityPoly_def]

@[simp]
theorem coeff_zero_pinchInfinityPoly : (pinchInfinityPoly a b).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero]

@[simp]
theorem map_pinchInfinityPoly {S : Type*} [CommRing S] (f : R →+* S) :
    (pinchInfinityPoly a b).map f = pinchInfinityPoly (f a) (f b) := by
  simp [pinchInfinityPoly_def]

/-- **The Bézout identity between `Q∞` and `u ^ 3`.** -/
theorem pinchInfinityPoly_mul :
    pinchInfinityPoly a b * (1 - C a * X + C (a ^ 2 - b) * X ^ 2) =
      1 + X ^ 3 * (C (a ^ 3 - 2 * a * b) + C (b * (a ^ 2 - b)) * X) := by
  simp only [pinchInfinityPoly_def, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- The Bézout identity `TauCeti.pinchInfinityPoly_mul` in the form `s Q∞ + t u ^ 3 = 1`. -/
private theorem pinchInfinityPoly_bezout :
    (1 - C a * X + C (a ^ 2 - b) * X ^ 2) * pinchInfinityPoly a b +
      -(C (a ^ 3 - 2 * a * b) + C (b * (a ^ 2 - b)) * X) * X ^ 3 = 1 := by
  linear_combination pinchInfinityPoly_mul a b

/-- **`Q∞` and `u ^ 3` are coprime**, by the Bézout identity `TauCeti.pinchInfinityPoly_mul`. -/
@[simp]
theorem isCoprime_pinchInfinityPoly_X_pow_three :
    IsCoprime (pinchInfinityPoly a b) (X ^ 3) :=
  ⟨_, _, pinchInfinityPoly_bezout a b⟩

/-- The ring `R[u][z] / (Q∞(u) z - u ^ 3)` of the chart `Y ≠ 0` of the pinching cubic, with its
`R[u]`-algebra structure: an abbreviation of the `AdjoinRoot` of `Q∞(u) z - u ^ 3`. In it the
root `z` satisfies `Q∞(u) z = u ^ 3` (`AdjoinRoot.of_mul_root_C_mul_X_sub_C`). -/
abbrev pinchInfinityChart : Type _ :=
  AdjoinRoot (C (pinchInfinityPoly a b) * X - C (X ^ 3))

/-- The element `D∞ = (1 - a u + (a ^ 2 - b) u ^ 2) - ((a ^ 3 - 2 a b) + b (a ^ 2 - b) u) z` of
the chart ring, the inverse of `Q∞` there
(`TauCeti.adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv`): no further localization is
needed to invert `Q∞`. -/
def pinchInfinityInv : pinchInfinityChart a b :=
  AdjoinRoot.of _ (1 - C a * X + C (a ^ 2 - b) * X ^ 2) -
    AdjoinRoot.of _ (C (a ^ 3 - 2 * a * b) + C (b * (a ^ 2 - b)) * X) *
      AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))

theorem pinchInfinityInv_def :
    pinchInfinityInv a b =
      AdjoinRoot.of _ (1 - C a * X + C (a ^ 2 - b) * X ^ 2) -
        AdjoinRoot.of _ (C (a ^ 3 - 2 * a * b) + C (b * (a ^ 2 - b)) * X) *
          AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3)) :=
  (rfl)

/-- **`Q∞ D∞ = 1` in the chart ring**, from the relation `Q∞(u) z = u ^ 3` and the Bézout
identity `TauCeti.pinchInfinityPoly_mul`. -/
@[simp]
theorem adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv :
    AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) (pinchInfinityPoly a b) *
      pinchInfinityInv a b = 1 := by
  have h := AdjoinRoot.of_mul_add_mul_root_eq_one_of_mul_add_mul_eq_one
    (pinchInfinityPoly_bezout a b)
  rwa [map_neg, neg_mul, ← sub_eq_add_neg, ← pinchInfinityInv_def] at h

/-- **`Q∞` is a unit in the chart ring**, with inverse `D∞`. -/
theorem isUnit_adjoinRootOf_pinchInfinityPoly :
    IsUnit (AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) (pinchInfinityPoly a b)) :=
  .of_mul_eq_one _ (adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv a b)

/-- **The chart at infinity of the pinching cubic is the localization of `R[u]` away from `Q∞`.**
Its ring `R[u][z] / (Q∞(u) z - u ^ 3)` is identified with `Localization.Away Q∞` by
`AdjoinRoot.awayEquivOfIsCoprime`, sending `z` to `u ^ 3 / Q∞`. -/
instance isLocalization_away_pinchInfinityPoly :
    IsLocalization.Away (pinchInfinityPoly a b) (pinchInfinityChart a b) :=
  AdjoinRoot.isLocalization_away_of_isCoprime (isCoprime_pinchInfinityPoly_X_pow_three a b)

/-- **The inverse of `Q∞` on the chart at infinity** is `D∞`
(`TauCeti.pinchInfinityInv`), a polynomial in `u` and `z`. -/
@[simp]
theorem awayEquivOfIsCoprime_pinchInfinityPoly_symm_invSelf :
    (AdjoinRoot.awayEquivOfIsCoprime (isCoprime_pinchInfinityPoly_X_pow_three a b)).symm
        (IsLocalization.Away.invSelf (pinchInfinityPoly a b)) = pinchInfinityInv a b :=
  (isUnit_adjoinRootOf_pinchInfinityPoly a b).mul_left_cancel <| by
    rw [adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv,
      AdjoinRoot.awayEquivOfIsCoprime_symm_invSelf _ (pinchInfinityPoly_bezout a b),
      AdjoinRoot.of_mul_add_mul_root_eq_one_of_mul_add_mul_eq_one (pinchInfinityPoly_bezout a b)]

/-- `D∞` is a unit in the chart ring, with inverse `Q∞`. -/
theorem isUnit_pinchInfinityInv : IsUnit (pinchInfinityInv a b) :=
  .of_mul_eq_one_right _ (adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv a b)

/-- **`z = D∞ u ^ 3` on the chart at infinity**: the root `z = u ^ 3 / Q∞` is `u ^ 3` times the
inverse `D∞` of `Q∞`. -/
theorem root_eq_pinchInfinityInv_mul :
    AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3)) =
      pinchInfinityInv a b * AdjoinRoot.of _ X ^ 3 := by
  have h := AdjoinRoot.of_mul_root_C_mul_X_sub_C (pinchInfinityPoly a b) (X ^ 3 : R[X])
  rw [map_pow (AdjoinRoot.of _) X 3] at h
  linear_combination pinchInfinityInv a b * h - AdjoinRoot.root (C (pinchInfinityPoly a b) * X -
    C (X ^ 3)) * adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv a b

/-- **On the chart at infinity, `z` is invertible exactly where `u` is.** Under any ring map
`φ` out of the chart ring, `φ z` is a unit if and only if `φ u` is, because `z = D∞ u ^ 3` with
`D∞` a unit (`TauCeti.root_eq_pinchInfinityInv_mul`). -/
theorem isUnit_map_root_pinchInfinityChart_iff {S : Type*} [CommRing S]
    (φ : pinchInfinityChart a b →+* S) :
    IsUnit (φ (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3)))) ↔
      IsUnit (φ (AdjoinRoot.of _ X)) := by
  rw [root_eq_pinchInfinityInv_mul, map_mul, map_pow φ, IsUnit.mul_iff,
    isUnit_pow_iff three_ne_zero, and_iff_right ((isUnit_pinchInfinityInv a b).map φ)]

/-- **`D(z) = D(u)` on the chart at infinity**: in the spectrum of the chart ring, the root `z`
and the coordinate `u` cut out the same principal open. This holds over any coefficient ring,
reduced or not. -/
theorem basicOpen_root_pinchInfinityChart_eq_basicOpen_X :
    PrimeSpectrum.basicOpen (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))) =
      PrimeSpectrum.basicOpen (AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) X) := by
  have hD : PrimeSpectrum.basicOpen (pinchInfinityInv a b) = ⊤ := by
    rw [eq_top_iff, ← PrimeSpectrum.basicOpen_one, ←
      adjoinRootOf_pinchInfinityPoly_mul_pinchInfinityInv a b]
    exact PrimeSpectrum.basicOpen_mul_le_right _ _
  rw [root_eq_pinchInfinityInv_mul, PrimeSpectrum.basicOpen_mul, hD, top_inf_eq,
    PrimeSpectrum.basicOpen_pow _ _ three_pos]

/-- **The overlap ring of the chart at infinity.** A localization `M` of the chart ring at the
coordinate `u` is a localization of `R[u]` away from `u Q∞(u)`: the chart is already the
localization of `R[u]` away from `Q∞` (`TauCeti.isLocalization_away_pinchInfinityPoly`). By
`TauCeti.basicOpen_root_pinchInfinityChart_eq_basicOpen_X` the same open `D(u)` is also `D(z)`. -/
instance isLocalization_away_X_mul_pinchInfinityPoly (M : Type*) [CommRing M]
    [Algebra (pinchInfinityChart a b) M] [Algebra R[X] M]
    [IsScalarTower R[X] (pinchInfinityChart a b) M]
    [IsLocalization.Away (AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) X) M] :
    IsLocalization.Away (X * pinchInfinityPoly a b) M :=
  have : IsLocalization.Away (algebraMap R[X] (pinchInfinityChart a b) X) M := by
    rwa [AdjoinRoot.algebraMap_eq]
  IsLocalization.Away.mul (pinchInfinityChart a b) M (pinchInfinityPoly a b) X

end TauCeti

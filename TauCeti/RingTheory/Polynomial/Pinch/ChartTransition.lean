/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Reverse.Localization
public import TauCeti.RingTheory.Polynomial.Pinch.InfinityChart
public import TauCeti.RingTheory.Polynomial.Pinch.Normalization

/-!
# The transition between the two charts of the quadratic pinching cubic

Let `q = t ^ 2 + a t + b` over a commutative ring `R`. The quadratic pinching cubic
`Y ^ 2 Z + a X Y Z + b X ^ 2 Z = X ^ 3` (`TauCeti.pinchCubic a b`) is covered by two affine charts:

* the **finite chart** `Z ≠ 0`, the spectrum of the pinch `A_q = R + q R[t]`
  (`Polynomial.pinch`), with affine coordinates `x = q(t)` and `y = t q(t)`;
* the **chart at infinity** `Y ≠ 0`, the spectrum of `R[u][z] / (Q∞(u) z - u ^ 3)`
  (`TauCeti.pinchInfinityChart`), where `Q∞ = 1 + a u + b u ^ 2` and `u = X / Y`, `z = Z / Y`.

They overlap in the open set where `t`, `q(t)`, `u` and `z` are all invertible. On the finite
side this is the principal open `D(t q)` of `Spec A_q`: because `t q` lies in the conductor of
`R[t]` over `A_q`, the localization `A_q[1 / (t q)]` is the localization `R[t, 1 / (t q)]`
(`Polynomial.isLocalization_away_mul_pinch`). On the infinity side it is the principal open
`D(u) = D(z)` of the chart (`TauCeti.basicOpen_root_pinchInfinityChart_eq_basicOpen_X`), whose
ring is `R[u, 1 / (u Q∞)]` (`TauCeti.isLocalization_away_X_mul_pinchInfinityPoly`). Since `Q∞`
is the reflection of `q`, the substitution `t ↦ 1 / u` identifies the two
(`Polynomial.awayReflectEquiv`). This file packages the resulting **chart transition**

`A_q[1 / (t q)] = R[t, 1 / (t q)] ≃ₐ[R] R[u][z] / (Q∞(u) z - u ^ 3) [1 / u]`,

`TauCeti.pinchChartTransition`, and records how it matches the coordinates of the cubic: `t`
goes to `1 / u`, the function `1 / (t q)` to `z`, and `q` to `u / z`. In the projective
coordinates of the cubic these say that `[x : y : 1] = [q : t q : 1]` and `[u : 1 : z]` are the
same point, since `x = X / Z = u / z` and `y = Y / Z = 1 / z`. These identities are what gluing
the two charts into one scheme needs.

Everything works over an arbitrary commutative ring `R` and for arbitrary `a` and `b`: no
separability, reducedness or characteristic assumption is made, so this covers the node, the
nonsplit node and the cusp alike.

## Main definitions

* `TauCeti.pinchChartTransition a b L M`: the `R`-algebra isomorphism from a localization `L` of
  `R[t]` away from `t q` to a localization `M` of the chart at infinity at `u`.

## Main results

* `TauCeti.pinchChartTransition_algebraMap`, `TauCeti.pinchChartTransition_symm_algebraMap`: the
  transition and its inverse evaluate polynomials at `1 / u` and at `1 / t`.
* `TauCeti.pinchChartTransition_algebraMap_pinch`: on an element `f` of the pinch it is evaluation
  at `1 / u`.
* `TauCeti.pinchChartTransition_invSelf`, `TauCeti.pinchChartTransition_symm_algebraMap_root`:
  the transition sends `1 / (t q)` to `z`, and its inverse sends `z` to `1 / (t q)`.
* `TauCeti.pinchChartTransition_algebraMap_X_mul_mul_algebraMap_root`,
  `TauCeti.pinchChartTransition_algebraMap_mul_algebraMap_root`: in the overlap, `t q · z = 1` and
  `q · z = u`, that is `y = 1 / z` and `x = u / z`.

## References

* S. Schröer, *There is no Enriques surface over the integers*, arXiv:2004.07025v3, §3
  (the one-component conductor square and Proposition 3.2).
-/

public section

noncomputable section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] (a b : R)

variable (L M : Type*) [CommRing L] [Algebra R L] [Algebra R[X] L] [IsScalarTower R R[X] L]
  [IsLocalization.Away (X * (X ^ 2 + C a * X + C b)) L]
  [CommRing M] [Algebra R M] [Algebra R[X] M] [IsScalarTower R R[X] M]
  [Algebra (pinchInfinityChart a b) M] [IsScalarTower R[X] (pinchInfinityChart a b) M]
  [IsLocalization.Away (AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) X) M]

/-- **The chart transition of the quadratic pinching cubic.** For `q = t ^ 2 + a t + b`, it is the
`R`-algebra isomorphism from a localization `L` of `R[t]` away from `t q`, which is also the
localization of the pinch `A_q` away from `t q` (`Polynomial.isLocalization_away_mul_pinch`), to a
localization `M` of the chart at infinity `R[u][z] / (Q∞(u) z - u ^ 3)` at `u`. It is the
substitution `t ↦ 1 / u` (`Polynomial.awayReflectEquiv`), and sends `1 / (t q)` to `z`
(`TauCeti.pinchChartTransition_invSelf`). -/
def pinchChartTransition : L ≃ₐ[R] M :=
  awayReflectEquiv L M (by compute_degree) (reflect_two_X_sq_add_C_mul_X_add_C a b)

/-- The chart transition evaluates a polynomial in `t` at `1 / u`. -/
@[simp]
theorem pinchChartTransition_algebraMap (p : R[X]) :
    pinchChartTransition a b L M (algebraMap R[X] L p) =
      aeval (awayInvX (pinchInfinityPoly a b) M) p :=
  awayReflectEquiv_algebraMap L M _ _ p

/-- The inverse chart transition evaluates a polynomial in `u` at `1 / t`. -/
@[simp]
theorem pinchChartTransition_symm_algebraMap (p : R[X]) :
    (pinchChartTransition a b L M).symm (algebraMap R[X] M p) =
      aeval (awayInvX (X ^ 2 + C a * X + C b) L) p :=
  awayReflectEquiv_symm_algebraMap L M _ _ p

/-- The chart transition sends `1 / t` to `u`. -/
@[simp]
theorem pinchChartTransition_awayInvX :
    pinchChartTransition a b L M (awayInvX (X ^ 2 + C a * X + C b) L) = algebraMap R[X] M X :=
  awayReflectEquiv_awayInvX L M _ _

/-- The inverse chart transition sends `1 / u` to `t`. -/
@[simp]
theorem pinchChartTransition_symm_awayInvX :
    (pinchChartTransition a b L M).symm (awayInvX (pinchInfinityPoly a b) M) =
      algebraMap R[X] L X :=
  awayReflectEquiv_symm_awayInvX L M _ _

/-- **The chart transition on the pinch.** An element `f` of the pinch `A_q`, viewed in the
overlap `A_q[1 / (t q)] = L`, is sent to its evaluation at `1 / u`. -/
@[simp]
theorem pinchChartTransition_algebraMap_pinch (f : pinch (X ^ 2 + C a * X + C b)) :
    pinchChartTransition a b L M (algebraMap (pinch (X ^ 2 + C a * X + C b)) L f) =
      aeval (awayInvX (pinchInfinityPoly a b) M) (f : R[X]) := by
  rw [IsScalarTower.algebraMap_apply (pinch (X ^ 2 + C a * X + C b)) R[X] L,
    Subalgebra.algebraMap_eq, RingHom.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AlgHom.coe_toRingHom, Subalgebra.coe_val, pinchChartTransition_algebraMap]

/-- **The inverse chart transition sends `z` to `1 / (t q)`.** On the chart at infinity
`z = u ^ 3 / Q∞(u)`, and substituting `u = 1 / t` gives `t⁻³ / (t⁻² q(t)) = 1 / (t q(t))`. -/
@[simp]
theorem pinchChartTransition_symm_algebraMap_root :
    (pinchChartTransition a b L M).symm (algebraMap (pinchInfinityChart a b) M
        (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3)))) =
      IsLocalization.Away.invSelf (X * (X ^ 2 + C a * X + C b)) := by
  set q : R[X] := X ^ 2 + C a * X + C b
  set t := algebraMap R[X] L X
  set v := awayInvX q L
  set Z := (pinchChartTransition a b L M).symm (algebraMap (pinchInfinityChart a b) M
    (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))))
  -- Map the chart relation `Q∞(u) z = u ^ 3` to `L`, where it reads `v ^ 2 q Z = v ^ 3` for the
  -- inverse `v` of `t`; multiplying by `t ^ 3` gives `t q Z = 1`.
  have h := congrArg (fun w ↦ (pinchChartTransition a b L M).symm
    (algebraMap (pinchInfinityChart a b) M w))
    (AdjoinRoot.of_mul_root_C_mul_X_sub_C (pinchInfinityPoly a b) (X ^ 3 : R[X]))
  simp only [map_mul, ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    pinchChartTransition_symm_algebraMap, map_pow, aeval_X,
    aeval_awayInvX_of_reflect_eq L (f := pinchInfinityPoly a b) (N := 2)
      (by rw [pinchInfinityPoly_def]; compute_degree)
      (by rw [← reflect_two_X_sq_add_C_mul_X_add_C, reflect_reflect])] at h
  have hv : t * v = 1 := algebraMap_X_mul_awayInvX q L
  refine left_inv_eq_right_inv ?_ (IsLocalization.Away.mul_invSelf (X * q))
  rw [map_mul]
  linear_combination t ^ 3 * h - (t * algebraMap R[X] L q * Z * (t * v + 1) -
    (t ^ 2 * v ^ 2 + t * v + 1)) * hv

/-- **The chart transition sends `1 / (t q)` to `z`**, the inverse of
`TauCeti.pinchChartTransition_symm_algebraMap_root`. -/
@[simp]
theorem pinchChartTransition_invSelf :
    pinchChartTransition a b L M (IsLocalization.Away.invSelf (X * (X ^ 2 + C a * X + C b))) =
      algebraMap (pinchInfinityChart a b) M
        (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))) :=
  ((AlgEquiv.symm_apply_eq _).mp (pinchChartTransition_symm_algebraMap_root a b L M)).symm

/-- **`y = 1 / z` on the overlap.** The affine coordinate `y = t q` of the finite chart and the
coordinate `z` of the chart at infinity are mutually inverse: `[q : t q : 1] = [u : 1 : z]`. -/
theorem pinchChartTransition_algebraMap_X_mul_mul_algebraMap_root :
    pinchChartTransition a b L M (algebraMap R[X] L (X * (X ^ 2 + C a * X + C b))) *
      algebraMap (pinchInfinityChart a b) M
        (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))) = 1 :=
  (pinchChartTransition a b L M).symm.injective <| by
    rw [map_mul, AlgEquiv.symm_apply_apply, pinchChartTransition_symm_algebraMap_root, map_one,
      IsLocalization.Away.mul_invSelf]

/-- **`x = u / z` on the overlap.** The affine coordinate `x = q` of the finite chart satisfies
`x z = u`: `[q : t q : 1] = [u : 1 : z]`. -/
theorem pinchChartTransition_algebraMap_mul_algebraMap_root :
    pinchChartTransition a b L M (algebraMap R[X] L (X ^ 2 + C a * X + C b)) *
      algebraMap (pinchInfinityChart a b) M
        (AdjoinRoot.root (C (pinchInfinityPoly a b) * X - C (X ^ 3))) = algebraMap R[X] M X :=
  (pinchChartTransition a b L M).symm.injective <| by
    rw [map_mul, AlgEquiv.symm_apply_apply, pinchChartTransition_symm_algebraMap_root,
      pinchChartTransition_symm_algebraMap, aeval_X, awayInvX_def]

/-- The chart transition applies to the canonical localizations `R[t, 1 / (t q)]` and
`(R[u][z] / (Q∞(u) z - u ^ 3))[1 / u]`. -/
example : Localization.Away (X * (X ^ 2 + C a * X + C b)) ≃ₐ[R]
    Localization.Away (AdjoinRoot.of (C (pinchInfinityPoly a b) * X - C (X ^ 3)) X) :=
  pinchChartTransition a b _ _

end TauCeti

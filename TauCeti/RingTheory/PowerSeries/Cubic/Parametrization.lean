/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.AutonomousODE
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal parametrization of the normalized cubic

The curve `y² + axy = x³ + x` has a unique formal parametrization over a commutative
`ℚ`-algebra at `(0, 0)` with invariant differential `dX`. First express `x` as a series
in `y`, then solve the autonomous equation `y' = 1 + 3x² - ay`. Uniqueness gives
coefficient transport, including conjugation of the formal parameters of a complex lattice.

The coefficient-transport application follows the statement of
`New.map_taylorAtZero_translatedX_and_translatedY` in [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/CM/ConjugateCurve.lean
-/

public section

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The formal coordinates of the cubic `y² + axy = x³ + x` through `(0, 0)` in a
parameter for which the invariant differential is `dX`. -/
structure IsCubicParametrization (a : R) (x y : R⟦X⟧) : Prop where
  /-- The first coordinate vanishes at the origin. -/
  constantCoeff_x : constantCoeff x = 0
  /-- The second coordinate vanishes at the origin. -/
  constantCoeff_y : constantCoeff y = 0
  /-- The coordinates take values on the cubic. -/
  equation : y ^ 2 + C a * x * y = x ^ 3 + x
  /-- The pullback of `dy / (1 + 3x² - ay)` is `dX`. -/
  derivative_y : derivative y = 1 + 3 * x ^ 2 - C a * y

/-- The differential equation for `x` follows from the one for `y`. -/
theorem IsCubicParametrization.derivative_x {a : R} {x y : R⟦X⟧}
    (h : IsCubicParametrization a x y) : derivative x = 2 * y + C a * x :=
  derivative_eq_of_cubic_series h.constantCoeff_x h.constantCoeff_y h.equation h.derivative_y

/-- The normalized parametrization equations are preserved by coefficient maps. -/
theorem IsCubicParametrization.map {S : Type*} [CommRing S] {a : R} {x y : R⟦X⟧}
    (h : IsCubicParametrization a x y) (φ : R →+* S) :
    IsCubicParametrization (φ a) (x.map φ) (y.map φ) where
  constantCoeff_x := by simp [constantCoeff_map, h.constantCoeff_x]
  constantCoeff_y := by simp [constantCoeff_map, h.constantCoeff_y]
  equation := by simpa using congrArg (PowerSeries.map φ) h.equation
  derivative_y := by
    simpa [derivative_map, map_ofNat] using congrArg (PowerSeries.map φ) h.derivative_y

/-- Substituting for the coordinate `y` preserves the cubic equation for a series in `y`. -/
private theorem cubic_subst {a : R} {F y : R⟦X⟧} (hy : constantCoeff y = 0)
    (hF : X ^ 2 + C a * F * X = F ^ 3 + F) :
    y ^ 2 + C a * F.subst y * y = (F.subst y) ^ 3 + F.subst y := by
  have hs := HasSubst.of_constantCoeff_zero' hy
  simpa only [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C, ← C_apply] using
    congrArg (fun f : R⟦X⟧ ↦ f.subst y) hF

/-- Substituting into a series in the `y` coordinate changes the right side of the invariant
parameter equation to `1 + 3x² - ay`, with `x = F(y)`. -/
private theorem subst_cubic_derivative {a : R} {F y : R⟦X⟧} (hy : constantCoeff y = 0) :
    (1 + 3 * F ^ 2 - C a * X).subst y = 1 + 3 * (F.subst y) ^ 2 - C a * y := by
  have hs := HasSubst.of_constantCoeff_zero' hy
  simp [← coe_substAlgHom hs, substAlgHom_X, map_ofNat, C_eq_algebraMap]

/-- The normalized cubic parametrization is unique over an additively torsion-free ring. -/
theorem IsCubicParametrization.eq [HasUniqueDiv R] {a : R} {x y u v : R⟦X⟧}
    (h : IsCubicParametrization a x y) (h' : IsCubicParametrization a u v) :
    (x, y) = (u, v) := by
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := existsUnique_cubic_series a
  have hx {s t : R⟦X⟧} (hs : IsCubicParametrization a s t) : s = F.subst t :=
    eq_of_cubic_series hs.constantCoeff_x
      (by simp [constantCoeff_subst_of_constantCoeff_zero' hs.constantCoeff_y, hF₀])
      hs.constantCoeff_y hs.equation (cubic_subst hs.constantCoeff_y hF)
  have hd {s t : R⟦X⟧} (hs : IsCubicParametrization a s t) :
      derivative t = (1 + 3 * F ^ 2 - C a * X).subst t := by
    rw [hs.derivative_y, hx hs, subst_cubic_derivative hs.constantCoeff_y]
  have hy := eq_of_derivative_eq_subst h.constantCoeff_y h'.constantCoeff_y (hd h) (hd h')
  rw [hx h, hx h', hy]

/-- Over any commutative `ℚ`-algebra, the normalized cubic has a unique formal parametrization
through `(0, 0)` in the invariant parameter. -/
theorem existsUnique_cubic_parametrization [Algebra ℚ R] (a : R) :
    ∃! p : R⟦X⟧ × R⟦X⟧, IsCubicParametrization a p.1 p.2 := by
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := existsUnique_cubic_series a
  obtain ⟨y, ⟨hy₀, hy⟩, _⟩ := existsUnique_zero_constant_derivative_eq_subst
    (1 + 3 * F ^ 2 - C a * X)
  have H : IsCubicParametrization a (F.subst y) y :=
    ⟨by simp [constantCoeff_subst_of_constantCoeff_zero' hy₀, hF₀], hy₀,
      cubic_subst hy₀ hF, hy.trans (subst_cubic_derivative hy₀)⟩
  let : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  exact ⟨(F.subst y, y), H, fun ⟨_, _⟩ hp ↦ hp.eq H⟩

end TauCeti

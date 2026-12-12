/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Subst.ReducedOrder
public import TauCeti.RingTheory.PowerSeries.Subst.Subring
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
in `y`, then solve the autonomous equation `y' = 1 + 3x² - ay`.
Along a normalized parametrization, `y = X + O(X²)` and `x = X² + O(X³)`
(`IsNormalizedCubicParametrization.coeff_one_y`, `coeff_two_x`, and
`coeff_one_eq_zero_of_cubic_series`). If `a` lies in a subring `𝒪`, then `x` lies in the ring
`𝒪⟦y⟧` of series in `y` over `𝒪`, and `d/dX` maps `𝒪⟦y⟧` into itself
(`TauCeti.mem_substSubring_of_cubic_series` in `Cubic/Basic.lean`,
`IsNormalizedCubicParametrization.mem_substSubring`,
`IsNormalizedCubicParametrization.derivative_mem_substSubring`). Reduced along any ring map
`𝒪 →+* k` to a nontrivial ring, `x` has order `2` in `y`
(`IsNormalizedCubicParametrization.reducedOrder_x`).

`IsNormalizedCubicParametrization.map` gives a normalized parametrization over the target
ring, and `IsNormalizedCubicParametrization.eq` identifies it with any other normalized
parametrization for the mapped coefficient over an additively torsion-free target ring.

The coefficient-transport criterion is motivated by
`New.map_taylorAtZero_translatedX_and_translatedY` in [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/CM/ConjugateCurve.lean
-/

public section

namespace TauCeti

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The formal coordinates of the cubic `y² + axy = x³ + x` through `(0, 0)` in a
parameter for which the invariant differential is `dX`. -/
structure IsNormalizedCubicParametrization (a : R) (x y : R⟦X⟧) : Prop where
  /-- The first coordinate vanishes at the origin. -/
  constantCoeff_x : constantCoeff x = 0
  /-- The second coordinate vanishes at the origin. -/
  constantCoeff_y : constantCoeff y = 0
  /-- The coordinates take values on the cubic. -/
  equation : y ^ 2 + C a * x * y = x ^ 3 + x
  /-- The pullback of `dy / (1 + 3x² - ay)` is `dX`. -/
  derivative_y : derivative y = 1 + 3 * x ^ 2 - C a * y

/-- The differential equation for `x` follows from the one for `y`. -/
theorem IsNormalizedCubicParametrization.derivative_x {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) : derivative x = 2 * y + C a * x :=
  derivative_eq_of_cubic_series h.constantCoeff_x h.constantCoeff_y h.equation h.derivative_y

/-- The second coordinate is `X + O(X²)`. -/
theorem IsNormalizedCubicParametrization.coeff_one_y {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) : coeff 1 y = 1 := by
  have hc := congrArg (coeff 0) h.derivative_y
  simpa [coeff_derivative, h.constantCoeff_x, h.constantCoeff_y] using hc

/-- The first coordinate is `X² + O(X³)`. -/
theorem IsNormalizedCubicParametrization.coeff_two_x {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) : coeff 2 x = 1 := by
  rw [coeff_two_eq_of_cubic_series h.constantCoeff_x h.constantCoeff_y h.equation, h.coeff_one_y,
    one_pow]

/-- If `a` lies in a subring `𝒪`, the first coordinate is a series in the second one with
coefficients in `𝒪`. -/
theorem IsNormalizedCubicParametrization.mem_substSubring {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) {𝒪 : Subring R} (ha : a ∈ 𝒪) :
    x ∈ substSubring 𝒪 y h.constantCoeff_y :=
  mem_substSubring_of_cubic_series ha h.constantCoeff_x h.constantCoeff_y h.equation

/-- If `a` lies in a subring `𝒪`, then `x` has **reduced order `2`** in `y` along any ring map
`𝒪 →+* k` to a nontrivial ring: as `x = X² + O(X³)` and `y = X + O(X²)`, every series `g` over `𝒪`
with `g (y) = x` is `X² + O(X³)`. -/
theorem IsNormalizedCubicParametrization.reducedOrder_x {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) {𝒪 : Subring R} (ha : a ∈ 𝒪) {k : Type*}
    [CommRing k] [Nontrivial k] (φ : 𝒪 →+* k) :
    reducedOrder φ y x = 2 := by
  refine reducedOrder_eq_of_forall φ (h.mem_substSubring ha) fun g hg ↦ ?_
  have hx₁ := coeff_one_eq_zero_of_cubic_series h.constantCoeff_x h.constantCoeff_y h.equation
  have hg₀ : constantCoeff g = 0 := Subtype.ext <| by
    rw [← constantCoeff_map_subtype_subst h.constantCoeff_y, hg, h.constantCoeff_x]
    rfl
  have hg₁ : coeff 1 g = 0 := Subtype.ext <| by
    simpa [coeff_one_subst h.constantCoeff_y, coeff_map, h.coeff_one_y, hx₁] using
      congrArg (coeff 1) hg
  have hg₂ : coeff 2 g = 1 := Subtype.ext <| by
    simpa [coeff_two_subst h.constantCoeff_y, coeff_map, h.coeff_one_y, h.coeff_two_x, hg₁] using
      congrArg (coeff 2) hg
  rw [show (2 : ℕ∞) = (2 : ℕ) from rfl, order_eq_nat]
  refine ⟨by simp [coeff_map, hg₂], fun i hi ↦ ?_⟩
  interval_cases i <;> simp [coeff_map, hg₀, hg₁]

/-- If `a` lies in a subring `𝒪`, differentiation maps the series in the second coordinate with
coefficients in `𝒪` into themselves. -/
theorem IsNormalizedCubicParametrization.derivative_mem_substSubring {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) {𝒪 : Subring R} (ha : a ∈ 𝒪) {f : R⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y h.constantCoeff_y) :
    derivative f ∈ substSubring 𝒪 y h.constantCoeff_y := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  obtain ⟨g', hg'⟩ := 𝒪.subtype.exists_map_subst_derivative_of_cubic_series ⟨a, ha⟩
    h.constantCoeff_x h.constantCoeff_y h.equation h.derivative_y g
  exact mem_substSubring_iff.2 ⟨g', hg'⟩

/-- The normalized parametrization equations are preserved by coefficient maps. -/
theorem IsNormalizedCubicParametrization.map {S : Type*} [CommRing S] {a : R} {x y : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) (φ : R →+* S) :
    IsNormalizedCubicParametrization (φ a) (x.map φ) (y.map φ) where
  constantCoeff_x := by simp [constantCoeff_map, h.constantCoeff_x]
  constantCoeff_y := by simp [constantCoeff_map, h.constantCoeff_y]
  equation := by simpa using congrArg (PowerSeries.map φ) h.equation
  derivative_y := by
    simpa [derivative_map, map_ofNat] using congrArg (PowerSeries.map φ) h.derivative_y

/-- Substituting into a series in the `y` coordinate changes the right side of the invariant
parameter equation to `1 + 3x² - ay`, with `x = F(y)`. -/
private theorem subst_cubic_derivative {a : R} {F y : R⟦X⟧} (hy : HasSubst y) :
    (1 + 3 * F ^ 2 - C a * X).subst y = 1 + 3 * (F.subst y) ^ 2 - C a * y := by
  simp [← coe_substAlgHom hy, substAlgHom_X, map_ofNat, C_eq_algebraMap]

/-- The normalized cubic parametrization is unique over an additively torsion-free ring. -/
theorem IsNormalizedCubicParametrization.eq [HasUniqueDiv R] {a : R} {x y u v : R⟦X⟧}
    (h : IsNormalizedCubicParametrization a x y) (h' : IsNormalizedCubicParametrization a u v) :
    (x, y) = (u, v) := by
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := existsUnique_cubic_series a
  have hx {s t : R⟦X⟧} (hs : IsNormalizedCubicParametrization a s t) : s = F.subst t :=
    eq_of_cubic_series hs.constantCoeff_x
      (by simp [constantCoeff_subst_of_constantCoeff_zero' hs.constantCoeff_y, hF₀])
      hs.constantCoeff_y hs.equation
      (cubic_equation_subst (.of_constantCoeff_zero' hs.constantCoeff_y) hF)
  have hd {s t : R⟦X⟧} (hs : IsNormalizedCubicParametrization a s t) :
      derivative t = (1 + 3 * F ^ 2 - C a * X).subst t := by
    rw [hs.derivative_y, hx hs, subst_cubic_derivative (.of_constantCoeff_zero' hs.constantCoeff_y)]
  have hy := eq_of_derivative_eq_subst h.constantCoeff_y h'.constantCoeff_y (hd h) (hd h')
  rw [hx h, hx h', hy]

/-- Over any commutative `ℚ`-algebra, the normalized cubic has a unique formal parametrization
through `(0, 0)` in the invariant parameter. -/
theorem existsUnique_normalizedCubicParametrization [Algebra ℚ R] (a : R) :
    ∃! p : R⟦X⟧ × R⟦X⟧, IsNormalizedCubicParametrization a p.1 p.2 := by
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := existsUnique_cubic_series a
  obtain ⟨y, ⟨hy₀, hy⟩, _⟩ := existsUnique_zero_constant_derivative_eq_subst
    (1 + 3 * F ^ 2 - C a * X)
  have hs := HasSubst.of_constantCoeff_zero' hy₀
  have H : IsNormalizedCubicParametrization a (F.subst y) y :=
    ⟨by simp [constantCoeff_subst_of_constantCoeff_zero' hy₀, hF₀], hy₀,
      cubic_equation_subst hs hF, hy.trans (subst_cubic_derivative hs)⟩
  let : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  exact ⟨(F.subst y, y), H, fun ⟨_, _⟩ hp ↦ hp.eq H⟩

end TauCeti

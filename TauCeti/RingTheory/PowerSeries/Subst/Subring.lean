/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Subrings of power series in a generator and rescaling integrality

Let `𝒪` be a subring of a commutative ring `K` and let `y ∈ K⟦X⟧` be a power series with
`constantCoeff y = 0`. The **substitution subring** `PowerSeries.substSubring 𝒪 y hy₀` (written
informally as `𝒪⟦y⟧`) is the image of `𝒪⟦X⟧` under `g ↦ (g.map 𝒪.subtype).subst y`.

This file develops the basic properties of `𝒪⟦y⟧` and the rescaling-integrality mechanism used for
isogenies of elliptic curves:

* `PowerSeries.C_mem_substSubring_iff` and `PowerSeries.aeval_mem_substSubring`: `𝒪⟦y⟧` contains
  constants from `𝒪` and is closed under polynomial evaluation with coefficients in `𝒪`.
* `PowerSeries.constantCoeff_mem_of_mem_substSubring` and
  `PowerSeries.coeff_one_mem_of_mem_substSubring`: every element of `𝒪⟦y⟧` has constant term in
  `𝒪`, and linear coefficient in `𝒪` whenever `coeff 1 y ∈ 𝒪`.
* `PowerSeries.coeff_two_mem_of_mem_substSubring`: if moreover `coeff 1 y` is right-regular, an
  element of `𝒪⟦y⟧` with vanishing linear coefficient has quadratic coefficient in `𝒪`.
* `PowerSeries.subst_map_subtype_injective`: for `y ≠ 0` over a ring without zero divisors,
  `g ↦ g (y)` is injective on `𝒪⟦X⟧`; by `PowerSeries.subst_map_subtype_injective_of_isUnit` it is
  injective over any commutative ring when `coeff 1 y` is a unit.
* `PowerSeries.map_subtype_subst_map_subtype_subst`: `g (u (y)) = (g (u)) (y)` for `g, u ∈ 𝒪⟦X⟧`
  with `constantCoeff u = 0`.
* `PowerSeries.subst_mem_substSubring` and `PowerSeries.rescale_mem_substSubring`: if `h ∈ 𝒪⟦y⟧`
  has nilpotent (for instance zero) constant term, then `g (h) ∈ 𝒪⟦y⟧` for every `g ∈ 𝒪⟦X⟧`;
  hence `𝒪⟦y⟧` is closed under `f ↦ f (a X)` whenever `y (a X) ∈ 𝒪⟦y⟧`.
* `PowerSeries.substSubring_le_of_mem` and `PowerSeries.substSubring_map_subtype_subst_eq`: if
  `f ∈ 𝒪⟦y⟧` has zero constant term then `𝒪⟦f⟧ ≤ 𝒪⟦y⟧`, with equality when `f = g (y)` for some
  `g ∈ 𝒪⟦X⟧` whose linear coefficient is a unit of `𝒪` (by Mathlib's compositional inverse
  `PowerSeries.substInvOfIsUnit` over `𝒪`); `PowerSeries.substSubring_eq_of_mem` reads this off
  the linear coefficients of `f` and `y`.
* `PowerSeries.mem_substSubring_iff_coeff_subst_mem` and `PowerSeries.isClosed_substSubring`: if
  `coeff 1 y` is a unit, `f ∈ 𝒪⟦y⟧` exactly when every coefficient of `f (y⁻¹)` lies in `𝒪`, where
  `y⁻¹` is the compositional inverse of `y`; so `𝒪⟦y⟧` is closed for the coefficientwise topology
  whenever `𝒪` is closed.
* `PowerSeries.exists_mul_eq_one_of_mem_substSubring`: an element `f ∈ 𝒪⟦y⟧` whose constant term
  is a unit of `𝒪` (in particular, `constantCoeff f = 1`) has an inverse in `𝒪⟦y⟧`.
* `PowerSeries.rescale_mem_substSubring_of_mul_pow`: over any commutative ring `K`, if
  `θ, θ', y' ∈ K⟦X⟧` satisfy `constantCoeff θ = 1`, `constantCoeff θ' = 1`,
  `θ'.rescale a = θ ^ N * R₁`, and `(y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ` with
  `R₁, Rₖ ∈ 𝒪⟦y⟧`, then `y'.rescale a ∈ 𝒪⟦y⟧`.
* `PowerSeries.mem_of_rescale_mem_substSubring` and `PowerSeries.mem_of_rescale_mul_pow`: if
  moreover `coeff 1 y ∈ 𝒪` and `coeff 1 y' = 1`, then the multiplier `a` lies in `𝒪`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/CM/Integrality/IsogenyIntegrality.lean`:
`New.CMLattice.rescale_translatedY_mem_integralSeriesRing` and
`New.CMLattice.norm_le_one_of_mapsTo_lattice`, generalized from `ℂ_[p]` and `k = 3` to arbitrary
subrings `𝒪 ≤ K` of a commutative ring `K` and arbitrary exponent `k : ℕ`.
`PowerSeries.coeff_two_mem_of_mem_substSubring` and `PowerSeries.subst_map_subtype_injective` are
adapted from `New.IsSeriesGenerator.norm_coeff_two_le_one` in
`src/Lib/CM/Integrality/LogTheta.lean` and `New.IsSeriesGenerator.subst_injective` in
`src/Lib/CM/FormalGroup/IntegralParameter.lean` (same commit), generalized from series
generators over `ℂ_[p]` to arbitrary subrings `𝒪 ≤ K`.
`PowerSeries.rescale_mem_substSubring` is adapted from `New.IsSeriesGenerator.rescale_mem` in
`src/Lib/CM/FormalGroup/IntegralParameter.lean` (same commit), with the same generalization;
`PowerSeries.subst_mem_substSubring` is the substitution statement behind it.
`PowerSeries.substSubring_le_of_mem` and `PowerSeries.substSubring_map_subtype_subst_eq` port
`FormalCoordinate.substSubalgebra_le_of_mem` and `FormalCoordinate.substSubalgebra_eq_iff` from
the closed TauCeti PR #47073 (Dharmavati213); the change of generator is adapted from
`New.IsSeriesGenerator.exists_subst_inverse` in the same grh-lean file, with the same
generalization. `PowerSeries.isClosed_substSubring` is adapted from `New.IsSeriesGenerator.isClosed`
in `src/Lib/CM/Integrality/LogTheta.lean` (same commit), generalized from series generators over
`ℂ_[p]` to closed subrings `𝒪` of a topological ring `K`.
`PowerSeries.mem_substSubring_iff_coeff_subst_mem` is the set identity in its proof.
-/

public section

namespace PowerSeries

section CommRing

variable {K : Type*} [CommRing K] {𝒪 : Subring K} {y : K⟦X⟧}

/-- The subring `𝒪⟦y⟧ ≤ K⟦X⟧` of power series with coefficients in `𝒪` evaluated at a power series
`y` with zero constant term. -/
noncomputable def substSubring (𝒪 : Subring K) (y : K⟦X⟧) (hy₀ : constantCoeff y = 0) :
    Subring K⟦X⟧ :=
  ((substAlgHom (HasSubst.of_constantCoeff_zero' hy₀)).toRingHom.comp (map 𝒪.subtype)).range

/-- Unfolding lemma for `PowerSeries.substSubring`. -/
theorem substSubring_def (𝒪 : Subring K) (y : K⟦X⟧) (hy₀ : constantCoeff y = 0) :
    substSubring 𝒪 y hy₀ =
      ((substAlgHom (HasSubst.of_constantCoeff_zero' hy₀)).toRingHom.comp (map 𝒪.subtype)).range :=
  (rfl)

/-- Membership in `PowerSeries.substSubring 𝒪 y hy₀`. -/
theorem mem_substSubring_iff {hy₀ : constantCoeff y = 0} {f : K⟦X⟧} :
    f ∈ substSubring 𝒪 y hy₀ ↔ ∃ g : 𝒪⟦X⟧, (g.map 𝒪.subtype).subst y = f := by
  simp [substSubring_def, coe_substAlgHom]

/-- The generator `y` belongs to `PowerSeries.substSubring 𝒪 y hy₀`. -/
@[simp]
theorem self_mem_substSubring (𝒪 : Subring K) (hy₀ : constantCoeff y = 0) :
    y ∈ substSubring 𝒪 y hy₀ :=
  mem_substSubring_iff.2 ⟨X, by rw [map_X, subst_X (HasSubst.of_constantCoeff_zero' hy₀)]⟩

/-- Substituting `y` with `constantCoeff y = 0` into `g ∈ 𝒪⟦X⟧` keeps the constant term. -/
@[simp]
theorem constantCoeff_map_subtype_subst (hy₀ : constantCoeff y = 0) (g : 𝒪⟦X⟧) :
    constantCoeff ((g.map 𝒪.subtype).subst y) = constantCoeff g := by
  rw [constantCoeff_subst_of_constantCoeff_zero' hy₀, constantCoeff_map, Subring.coe_subtype,
    Algebra.algebraMap_self, RingHom.id_apply]

/-- Every element of `𝒪⟦y⟧` has constant term in `𝒪`. -/
theorem constantCoeff_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) : constantCoeff f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [constantCoeff_map_subtype_subst hy₀]
  exact (constantCoeff g).property

/-- A constant series `C a` lies in `PowerSeries.substSubring 𝒪 y hy₀` iff `a ∈ 𝒪`. -/
@[simp]
theorem C_mem_substSubring_iff {hy₀ : constantCoeff y = 0} {a : K} :
    C a ∈ substSubring 𝒪 y hy₀ ↔ a ∈ 𝒪 := by
  refine ⟨fun h => by simpa using constantCoeff_mem_of_mem_substSubring h, fun ha => ?_⟩
  exact mem_substSubring_iff.2 ⟨C ⟨a, ha⟩, by rw [map_C, subst_C]; rfl⟩

/-- If `coeff 1 y ∈ 𝒪`, then every element of `𝒪⟦y⟧` has linear coefficient in `𝒪`. -/
theorem coeff_one_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) : coeff 1 f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [coeff_one_subst hy₀, coeff_map]
  exact 𝒪.mul_mem (coeff 1 g).property hy₁

/-- **Quadratic coefficient in `𝒪⟦y⟧`.** If the linear coefficient of `y` lies in `𝒪` and is
right-regular, then every `f ∈ 𝒪⟦y⟧` whose linear coefficient vanishes has quadratic coefficient
in `𝒪`. -/
theorem coeff_two_mem_of_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    (hreg : IsRightRegular (coeff 1 y)) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀)
    (hf₁ : coeff 1 f = 0) : coeff 2 f ∈ 𝒪 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  -- `coeff 1 (g (y)) = coeff 1 g * coeff 1 y`, so regularity kills `coeff 1 g`
  have hg₁ : ((coeff 1 g : 𝒪) : K) = 0 :=
    hreg (by simpa [coeff_one_subst hy₀, coeff_map] using hf₁)
  -- `coeff 2 (g (y)) = coeff 1 g * coeff 2 y + coeff 2 g * coeff 1 y ^ 2`
  rw [coeff_two_subst hy₀]
  simp only [coeff_map, Subring.coe_subtype, smul_eq_mul]
  rw [hg₁, zero_mul, zero_add]
  exact 𝒪.mul_mem (coeff 2 g).property (𝒪.pow_mem hy₁ 2)

/-- For `y ≠ 0` over a ring without zero divisors, `g ↦ g (y)` is injective on `𝒪⟦X⟧`: every
element of `𝒪⟦y⟧` has a unique representative. -/
theorem subst_map_subtype_injective [NoZeroDivisors K] (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) :
    Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y := by
  have h := (substAlgHom_injective (R := K) (HasSubst.of_constantCoeff_zero' hy₀) hy).comp
    (map_injective 𝒪.subtype Subtype.val_injective)
  rwa [coe_substAlgHom] at h

/-- If the linear coefficient of `y` is a unit, then `g ↦ g (y)` is injective on `𝒪⟦X⟧`, over any
commutative ring: substituting the compositional inverse of `y` recovers `g`. -/
theorem subst_map_subtype_injective_of_isUnit (hy₀ : constantCoeff y = 0)
    (hy₁ : IsUnit (coeff 1 y)) :
    Function.Injective fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y := by
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  have hz : HasSubst (y.substInvOfIsUnit hy₁) := HasSubst.substInvOfIsUnit y hy₁
  have key (g : 𝒪⟦X⟧) :
      PowerSeries.subst (y.substInvOfIsUnit hy₁) ((g.map 𝒪.subtype).subst y) =
        g.map 𝒪.subtype := by
    rw [subst_comp_subst_apply hy hz, subst_substInvOfIsUnit_right y hy₀ hy₁, X_subst]
  intro g g' hgg'
  refine map_injective 𝒪.subtype Subtype.val_injective ?_
  rw [← key g, ← key g']
  exact congrArg (PowerSeries.subst (y.substInvOfIsUnit hy₁)) hgg'

/-- **Unit criterion in `𝒪⟦y⟧`.** If `f ∈ 𝒪⟦y⟧` has constant term equal to a unit of `𝒪`, then `f`
is invertible in `𝒪⟦y⟧`. -/
theorem exists_mul_eq_one_of_mem_substSubring {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) {u : 𝒪ˣ} (hu : (u : K) = constantCoeff f) :
    ∃ s ∈ substSubring 𝒪 y hy₀, f * s = 1 := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  have hconst : constantCoeff g = (u : 𝒪) :=
    Subtype.ext ((constantCoeff_map_subtype_subst hy₀ g).symm.trans hu.symm)
  have hg : IsUnit g := isUnit_iff_constantCoeff.2 (hconst ▸ u.isUnit)
  obtain ⟨g', hg'⟩ := hg.exists_right_inv
  refine ⟨(g'.map 𝒪.subtype).subst y, mem_substSubring_iff.2 ⟨g', rfl⟩, ?_⟩
  have hsubst : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  rw [← coe_substAlgHom hsubst, ← map_mul, ← map_mul, hg', map_one, map_one]

/-- If `coeff 1 y ∈ 𝒪`, `coeff 1 y' = 1`, and `y'.rescale a ∈ 𝒪⟦y⟧`, then `a ∈ 𝒪`. -/
theorem mem_of_rescale_mem_substSubring {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {y' : K⟦X⟧} (hy'₁ : coeff 1 y' = 1) {a : K} (h : y'.rescale a ∈ substSubring 𝒪 y hy₀) :
    a ∈ 𝒪 := by
  have h1 := coeff_one_mem_of_mem_substSubring hy₁ h
  rwa [coeff_rescale, hy'₁, pow_one, mul_one] at h1

/-- **Rescaling integrality of a formal coordinate.** If `θ, θ'` have constant term `1`,
`θ'.rescale a = θ ^ N * R₁` with `R₁ ∈ 𝒪⟦y⟧`, and `(y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ`
with `Rₖ ∈ 𝒪⟦y⟧`, then `y'.rescale a ∈ 𝒪⟦y⟧`. -/
theorem rescale_mem_substSubring_of_mul_pow {hy₀ : constantCoeff y = 0}
    {θ θ' y' : K⟦X⟧} {a : K} {N k : ℕ}
    (hθ : constantCoeff θ = 1) (hθ' : constantCoeff θ' = 1)
    (hθ_rescale : ∃ R₁ ∈ substSubring 𝒪 y hy₀, θ'.rescale a = θ ^ N * R₁)
    (hy_rescale : ∃ Rₖ ∈ substSubring 𝒪 y hy₀, (y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ) :
    y'.rescale a ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨R₁, hR₁, hθ_eq⟩ := hθ_rescale
  obtain ⟨Rₖ, hRₖ, hy_eq⟩ := hy_rescale
  have hR₁_const : constantCoeff R₁ = 1 := by
    have hc := congrArg constantCoeff hθ_eq
    rw [constantCoeff_rescale, hθ', map_mul, map_pow, hθ, one_pow, one_mul] at hc
    exact hc.symm
  obtain ⟨S, hS, hR₁S⟩ :=
    exists_mul_eq_one_of_mem_substSubring hR₁ (u := 1) (by simpa using hR₁_const.symm)
  have hθ_unit : IsUnit ((θ ^ N) ^ k) :=
    ((isUnit_iff_constantCoeff.2 (hθ ▸ isUnit_one)).pow N).pow k
  have hquot : y'.rescale a * R₁ ^ k = Rₖ := by
    rw [map_mul, map_pow, hθ_eq, mul_pow] at hy_eq
    exact hθ_unit.mul_left_cancel (by rw [← hy_eq]; ring)
  have hy_val : y'.rescale a = Rₖ * S ^ k := by
    rw [← hquot, mul_assoc, ← mul_pow, hR₁S, one_pow, mul_one]
  rw [hy_val]
  exact mul_mem hRₖ (pow_mem hS k)

/-- **Multiplier integrality from rescaling.** Under the hypotheses of
`PowerSeries.rescale_mem_substSubring_of_mul_pow`, if `coeff 1 y ∈ 𝒪` and `coeff 1 y' = 1`, then
`a ∈ 𝒪`. -/
theorem mem_of_rescale_mul_pow {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪)
    {θ θ' y' : K⟦X⟧} {a : K} {N k : ℕ}
    (hθ : constantCoeff θ = 1) (hθ' : constantCoeff θ' = 1) (hy'₁ : coeff 1 y' = 1)
    (hθ_rescale : ∃ R₁ ∈ substSubring 𝒪 y hy₀, θ'.rescale a = θ ^ N * R₁)
    (hy_rescale : ∃ Rₖ ∈ substSubring 𝒪 y hy₀, (y' * θ' ^ k).rescale a = (θ ^ N) ^ k * Rₖ) :
    a ∈ 𝒪 :=
  mem_of_rescale_mem_substSubring hy₁ hy'₁
    (rescale_mem_substSubring_of_mul_pow hθ hθ' hθ_rescale hy_rescale)

/-- **Composition in `𝒪⟦y⟧`.** For `u ∈ 𝒪⟦X⟧` with zero constant term, substituting `u (y)` into
`g ∈ 𝒪⟦X⟧` is substituting `y` into `g (u)`, which again has coefficients in `𝒪`. -/
theorem map_subtype_subst_map_subtype_subst (hy₀ : constantCoeff y = 0) {u : 𝒪⟦X⟧}
    (hu₀ : constantCoeff u = 0) (g : 𝒪⟦X⟧) :
    (g.map 𝒪.subtype).subst ((u.map 𝒪.subtype).subst y : K⟦X⟧) =
      (PowerSeries.map 𝒪.subtype (g.subst u)).subst y := by
  have hmap : PowerSeries.map 𝒪.subtype (g.subst u) =
      (g.map 𝒪.subtype).subst (u.map 𝒪.subtype) :=
    map_subst (HasSubst.of_constantCoeff_zero' hu₀) g
  rw [hmap, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by
    rw [constantCoeff_map, hu₀, map_zero])) (HasSubst.of_constantCoeff_zero' hy₀)]

/-- **Substitution stays in `𝒪⟦y⟧`.** If `h ∈ 𝒪⟦y⟧` can be substituted (its constant term is
nilpotent, for instance zero), then `g (h) ∈ 𝒪⟦y⟧` for every `g ∈ 𝒪⟦X⟧`. -/
theorem subst_mem_substSubring {hy₀ : constantCoeff y = 0} {h : K⟦X⟧}
    (hh : h ∈ substSubring 𝒪 y hy₀) (hh₀ : HasSubst h) (g : 𝒪⟦X⟧) :
    (g.map 𝒪.subtype).subst h ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨k, rfl⟩ := mem_substSubring_iff.1 hh
  -- the representative `k` of `h` has the same constant term, so it can be substituted too
  -- `HasSubst` is nilpotence of the `MvPowerSeries` constant coefficient, which is
  -- definitionally the `PowerSeries` one; `h'` and `hkK` restate it with the latter
  have hk : HasSubst k := by
    have h' : IsNilpotent (constantCoeff ((k.map 𝒪.subtype).subst y)) := hh₀
    rw [constantCoeff_map_subtype_subst hy₀] at h'
    exact (IsNilpotent.map_iff (f := 𝒪.subtype) Subtype.val_injective).1 h'
  have hkK : HasSubst (k.map 𝒪.subtype) :=
    show IsNilpotent (constantCoeff (k.map 𝒪.subtype)) by
      rw [constantCoeff_map]
      exact hk.map 𝒪.subtype
  -- `g (k (y)) = (g (k)) (y)`, and `g (k)` has coefficients in `𝒪`
  -- `map_subst` is stated with `MvPowerSeries.map`, which `PowerSeries.map` unfolds to
  have hmap : PowerSeries.map 𝒪.subtype (g.subst k) =
      (g.map 𝒪.subtype).subst (k.map 𝒪.subtype) :=
    map_subst hk g
  refine mem_substSubring_iff.2 ⟨g.subst k, ?_⟩
  rw [hmap, subst_comp_subst_apply hkK (HasSubst.of_constantCoeff_zero' hy₀)]

/-- **Rescaling stays in `𝒪⟦y⟧`.** If `y (a X) ∈ 𝒪⟦y⟧`, then `f (a X) ∈ 𝒪⟦y⟧` for every
`f ∈ 𝒪⟦y⟧`. -/
theorem rescale_mem_substSubring {hy₀ : constantCoeff y = 0} {a : K}
    (ha : rescale a y ∈ substSubring 𝒪 y hy₀) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) :
    rescale a f ∈ substSubring 𝒪 y hy₀ := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [rescale_subst (HasSubst.of_constantCoeff_zero' hy₀)]
  refine subst_mem_substSubring ha (HasSubst.of_constantCoeff_zero' ?_) g
  rw [constantCoeff_rescale, hy₀]

/-- **Change of generator, inclusion.** If `f ∈ 𝒪⟦y⟧` has zero constant term, then
`𝒪⟦f⟧ ≤ 𝒪⟦y⟧`. -/
theorem substSubring_le_of_mem {hy₀ : constantCoeff y = 0} {f : K⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : f ∈ substSubring 𝒪 y hy₀) :
    substSubring 𝒪 f hf₀ ≤ substSubring 𝒪 y hy₀ := by
  intro k hk
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hk
  exact subst_mem_substSubring hf (HasSubst.of_constantCoeff_zero' hf₀) g

/-- **Change of generator.** If `g ∈ 𝒪⟦X⟧` has zero constant term and linear coefficient a unit
of `𝒪`, then `𝒪⟦g (y)⟧ = 𝒪⟦y⟧`: the compositional inverse of `g` over `𝒪` expresses `y` as a
series in `g (y)`. -/
theorem substSubring_map_subtype_subst_eq {hy₀ : constantCoeff y = 0} {g : 𝒪⟦X⟧}
    (hg₁ : IsUnit (coeff 1 g)) (hf₀ : constantCoeff ((g.map 𝒪.subtype).subst y) = 0) :
    substSubring 𝒪 ((g.map 𝒪.subtype).subst y) hf₀ = substSubring 𝒪 y hy₀ := by
  have hg₀ : constantCoeff g = 0 :=
    Subtype.val_injective ((constantCoeff_map_subtype_subst hy₀ g).symm.trans hf₀)
  refine le_antisymm (substSubring_le_of_mem hf₀ (mem_substSubring_iff.2 ⟨g, rfl⟩))
    (substSubring_le_of_mem hy₀ ?_)
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  have hgK : HasSubst (g.map 𝒪.subtype) :=
    HasSubst.of_constantCoeff_zero' (by rw [constantCoeff_map, hg₀, map_zero])
  -- `map_subst` is stated with `MvPowerSeries.map`, which `PowerSeries.map` unfolds to
  have hmap : PowerSeries.map 𝒪.subtype ((g.substInvOfIsUnit hg₁).subst g) =
      ((g.substInvOfIsUnit hg₁).map 𝒪.subtype).subst (g.map 𝒪.subtype) :=
    map_subst (HasSubst.of_constantCoeff_zero' hg₀) _
  refine mem_substSubring_iff.2 ⟨g.substInvOfIsUnit hg₁, ?_⟩
  rw [← subst_comp_subst_apply hgK hy, ← hmap, subst_substInvOfIsUnit_left g hg₀ hg₁, map_X,
    subst_X hy]

/-- **Change of generator, by linear coefficients.** Suppose `coeff 1 y ∈ 𝒪`, and `f ∈ 𝒪⟦y⟧` has
zero constant term and linear coefficient a unit `u` of `𝒪`. Then `𝒪⟦f⟧ = 𝒪⟦y⟧`. -/
theorem substSubring_eq_of_mem {hy₀ : constantCoeff y = 0} (hy₁ : coeff 1 y ∈ 𝒪) {f : K⟦X⟧}
    (hf₀ : constantCoeff f = 0) (hf : f ∈ substSubring 𝒪 y hy₀) {u : 𝒪ˣ}
    (hf₁ : (u : K) = coeff 1 f) : substSubring 𝒪 f hf₀ = substSubring 𝒪 y hy₀ := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  -- `coeff 1 f = coeff 1 g * coeff 1 y` is a unit of `𝒪`, so `coeff 1 g` is one too.
  have hgy : ((coeff 1 g : 𝒪) : K) * coeff 1 y = u := by
    rw [hf₁, coeff_one_subst hy₀]
    simp
  have hgyO : coeff 1 g * (⟨coeff 1 y, hy₁⟩ : 𝒪) = u := Subtype.ext hgy
  exact substSubring_map_subtype_subst_eq (isUnit_of_mul_isUnit_left (hgyO ▸ u.isUnit)) hf₀

/-- **Membership through the compositional inverse.** If `coeff 1 y` is a unit, then `f ∈ 𝒪⟦y⟧`
exactly when every coefficient of `f (y⁻¹)` lies in `𝒪`, where `y⁻¹` is the compositional inverse
`PowerSeries.substInvOfIsUnit y hy₁`. -/
theorem mem_substSubring_iff_coeff_subst_mem {hy₀ : constantCoeff y = 0}
    (hy₁ : IsUnit (coeff 1 y)) {f : K⟦X⟧} :
    f ∈ substSubring 𝒪 y hy₀ ↔ ∀ n, coeff n (f.subst (y.substInvOfIsUnit hy₁)) ∈ 𝒪 := by
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' hy₀
  have hz : HasSubst (y.substInvOfIsUnit hy₁) := HasSubst.substInvOfIsUnit y hy₁
  refine ⟨fun hf n ↦ ?_, fun hf ↦ mem_substSubring_iff.2 ⟨mk fun n ↦ ⟨_, hf n⟩, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
    rw [subst_comp_subst_apply hy hz, subst_substInvOfIsUnit_right y hy₀ hy₁, X_subst, coeff_map]
    exact (coeff n g).property
  · have hmk : (mk fun n ↦ (⟨_, hf n⟩ : 𝒪)).map 𝒪.subtype =
        f.subst (y.substInvOfIsUnit hy₁) := by
      ext n
      simp
    rw [hmk, subst_comp_subst_apply hz hy, subst_substInvOfIsUnit_left y hy₀ hy₁, X_subst]

open scoped WithPiTopology in
/-- **`𝒪⟦y⟧` is closed.** If `𝒪` is a closed subring of a topological ring `K` and `coeff 1 y` is a
unit, then `𝒪⟦y⟧` is closed in `K⟦X⟧` for the topology of coefficientwise convergence. -/
theorem isClosed_substSubring [TopologicalSpace K] [IsTopologicalRing K]
    (h𝒪 : IsClosed (𝒪 : Set K)) {hy₀ : constantCoeff y = 0} (hy₁ : IsUnit (coeff 1 y)) :
    IsClosed (substSubring 𝒪 y hy₀ : Set K⟦X⟧) := by
  have hz₀ := constantCoeff_substInvOfIsUnit y hy₁
  have h : (substSubring 𝒪 y hy₀ : Set K⟦X⟧) =
      ⋂ n, (fun f : K⟦X⟧ ↦ coeff n (f.subst (y.substInvOfIsUnit hy₁))) ⁻¹' 𝒪 := by
    ext f
    simp [mem_substSubring_iff_coeff_subst_mem hy₁]
  rw [h]
  refine isClosed_iInter fun n ↦ h𝒪.preimage ?_
  exact (WithPiTopology.continuous_coeff K n).comp
    (continuous_id.powerSeries_subst continuous_const fun _ ↦ hz₀)

/-- A polynomial with coefficients in `𝒪` evaluated at an element of `𝒪⟦y⟧` stays in `𝒪⟦y⟧`. -/
theorem aeval_mem_substSubring {hy₀ : constantCoeff y = 0} {x : K⟦X⟧}
    (hx : x ∈ substSubring 𝒪 y hy₀) {P : Polynomial K} (hP : ∀ i, P.coeff i ∈ 𝒪) :
    Polynomial.aeval x P ∈ substSubring 𝒪 y hy₀ := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, PowerSeries.algebraMap_eq]
  exact mul_mem (C_mem_substSubring_iff.mpr (hP i)) (pow_mem hx i)

end CommRing

end PowerSeries

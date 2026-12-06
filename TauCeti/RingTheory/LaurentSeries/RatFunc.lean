/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.RingTheory.HahnSeries.LeadingCoeff
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Laurent expansions of rational functions

The Laurent expansion at `0` of a nonconstant rational function `p ∈ K(X)` is transcendental over
`K` in `K⸨X⸩`: the embedding `K(X) → K⸨X⸩` is an injective `K`-algebra map, and `p` itself is
transcendental over `K` by `RatFunc.transcendental_of_ne_C`.
The scalar tower `K → K(X) → K⸨X⸩` lets linear maps and derivations over `K(X)` be
restricted to `K`.

Moreover, substituting `X ↦ X ^ N` on rational functions (`RatFunc.expand K N`) is compatible with
Laurent-series expansion `LaurentSeries.expand K N` via the embedding `K(X) → K⸨X⸩`.

## Main results

* `TauCeti.RatFunc.coe_C`: the Laurent expansion of `RatFunc.C c` is `HahnSeries.C c`.
* `TauCeti.RatFunc.orderAtZero` and `TauCeti.RatFunc.leadingCoeffAtZero`: writing a nonzero
  `f ∈ K(X)` as `f = X ^ a · u` with `u` regular and nonzero at `0`, the order `a` and the value
  `u(0)`, read off the Laurent expansion. `TauCeti.RatFunc.orderAtZero_mul` and
  `TauCeti.RatFunc.leadingCoeffAtZero` (a monoid-with-zero hom) make them multiplicative, and
  `TauCeti.RatFunc.orderAtZero_C_mul_X_zpow` and `TauCeti.RatFunc.leadingCoeffAtZero_C_mul_X_zpow`
  compute them on `c X ^ n`.
* `TauCeti.RatFunc.isScalarTower_laurentSeries_algebra`,
  `TauCeti.RatFunc.isScalarTower_laurentSeries`: the scalar tower for the algebra-map and
  coefficientwise actions of `K` on `K⸨X⸩`.
* `TauCeti.RatFunc.transcendental_coe`: the Laurent expansion of a nonconstant rational function is
  transcendental over the constants.
* `TauCeti.LaurentSeries.expand_algebraMap_ratFunc` and
  `TauCeti.LaurentSeries.expand_comp_algebraMap_ratFunc`: evaluating `r(X ^ N)` in `K⸨X⸩` agrees
  with applying `LaurentSeries.expand K N` to `r`.
* `TauCeti.LaurentSeries.rescale_algebraMap_ratFunc`: Laurent expansion commutes with rescaling.
* `RatFunc.rescale_eq_self_iff_mem_range_C`: an infinite-order shift fixes exactly the constants.
* `TauCeti.LaurentSeries.isAlgebraic_powerSeriesPart`: `g.powerSeriesPart` is algebraic over `K(X)`
  whenever `g` is.
-/

public section

open scoped LaurentSeries

namespace TauCeti.RatFunc

open _root_.RatFunc

variable {K : Type*} [Field K]

/-- The constant rational function `RatFunc.C c` embeds into `K⸨X⸩` as `HahnSeries.C c`. -/
@[simp]
theorem coe_C (c : K) : algebraMap (RatFunc K) K⸨X⸩ (C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
    Polynomial.coe_C, PowerSeries.coe_C]

/-- The scalar tower for the action of `K` on `K⸨X⸩` by multiplication by its image under
`algebraMap`. Algebraic lemmas such as `transcendental_algebraMap_iff` use this action.
The coefficientwise Hahn series action is definitionally distinct. -/
instance isScalarTower_laurentSeries_algebra :
    @IsScalarTower K (RatFunc K) K⸨X⸩ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq (R := K) (S := RatFunc K) (A := K⸨X⸩) fun c ↦ by
    simp [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply']

/-- The scalar tower for the coefficientwise action of `K` on Laurent series, used by
`Derivation.restrictScalars` when the target is the Laurent series field. -/
instance isScalarTower_laurentSeries : IsScalarTower K (RatFunc K) K⸨X⸩ :=
  .of_algebraMap_smul fun c f ↦ by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul]

/-- The Laurent expansion at `0` of a nonconstant rational function is transcendental over the
field of constants. -/
theorem transcendental_coe {p : RatFunc K} (hp : ¬∃ c, p = C c) :
    Transcendental K (p : K⸨X⸩) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc K) K⸨X⸩).injective).mpr
    (p.transcendental_of_ne_C hp)

/-- The **order at `0`** of a rational function `f`: the order of its Laurent expansion, that is,
the exponent `a` in `f = X ^ a · u` with `u` regular and nonzero at `0`. The zero function has order
`0` by convention. -/
noncomputable def orderAtZero (f : RatFunc K) : ℤ :=
  (algebraMap (RatFunc K) K⸨X⸩ f).order

theorem orderAtZero_def (f : RatFunc K) :
    orderAtZero f = (algebraMap (RatFunc K) K⸨X⸩ f).order :=
  (rfl)

/-- The **leading coefficient at `0`** of a rational function `f`: the leading coefficient of its
Laurent expansion, that is, the value `u(0)` in `f = X ^ a · u` with `u` regular and nonzero
at `0`. It is multiplicative. -/
noncomputable def leadingCoeffAtZero : RatFunc K →*₀ K :=
  HahnSeries.leadingCoeffHom.comp (algebraMap (RatFunc K) K⸨X⸩ : RatFunc K →*₀ K⸨X⸩)

theorem leadingCoeffAtZero_apply (f : RatFunc K) :
    leadingCoeffAtZero f = (algebraMap (RatFunc K) K⸨X⸩ f).leadingCoeff := by
  simp [leadingCoeffAtZero]

theorem orderAtZero_mul {f g : RatFunc K} (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAtZero (f * g) = orderAtZero f + orderAtZero g := by
  simp only [orderAtZero_def, map_mul]
  exact HahnSeries.order_mul ((map_ne_zero _).mpr hf) ((map_ne_zero _).mpr hg)

@[simp]
theorem orderAtZero_C (c : K) : orderAtZero (C c) = 0 := by
  rw [orderAtZero_def, coe_C, HahnSeries.order_C]

@[simp]
theorem orderAtZero_X_zpow (n : ℤ) : orderAtZero ((X : RatFunc K) ^ n) = n := by
  rw [orderAtZero_def, map_zpow₀, RatFunc.coe_X, ← RatFunc.single_zpow,
    HahnSeries.order_single one_ne_zero]

@[simp]
theorem orderAtZero_X : orderAtZero (X : RatFunc K) = 1 := by
  simpa using orderAtZero_X_zpow (K := K) 1

theorem orderAtZero_C_mul_X_zpow {c : K} (hc : c ≠ 0) (n : ℤ) :
    orderAtZero (C c * X ^ n) = n := by
  rw [orderAtZero_mul (by simpa using hc) (zpow_ne_zero _ RatFunc.X_ne_zero), orderAtZero_C,
    orderAtZero_X_zpow, zero_add]

@[simp]
theorem leadingCoeffAtZero_C (c : K) : leadingCoeffAtZero (C c) = c := by
  rw [leadingCoeffAtZero_apply, coe_C, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]

@[simp]
theorem leadingCoeffAtZero_X : leadingCoeffAtZero (X : RatFunc K) = 1 := by
  rw [leadingCoeffAtZero_apply, RatFunc.coe_X, HahnSeries.leadingCoeff_of_single]

theorem leadingCoeffAtZero_C_mul_X_zpow (c : K) (n : ℤ) :
    leadingCoeffAtZero (C c * X ^ n) = c := by
  simp

end TauCeti.RatFunc

open scoped Polynomial RatFunc nonZeroDivisors

namespace TauCeti.LaurentSeries

open _root_.LaurentSeries

variable {K : Type*} [Field K]

/-- Composition form of `TauCeti.LaurentSeries.expand_algebraMap_ratFunc`. -/
theorem expand_comp_algebraMap_ratFunc (N : ℕ+) :
    (expand K N).toRingHom.comp (algebraMap K⟮X⟯ K⸨X⸩) =
      (algebraMap K⟮X⟯ K⸨X⸩).comp (RatFunc.expand K N).toRingHom := by
  refine IsLocalization.ringHom_ext (K[X])⁰ (Polynomial.ringHom_ext' ?_ ?_)
  · refine RingHom.ext fun a ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RatFunc.algebraMap_C, RatFunc.expand_C, TauCeti.RatFunc.coe_C, ← algebraMap_apply,
      AlgHom.commutes]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      RatFunc.algebraMap_X, RatFunc.expand_X, map_pow, RatFunc.coe_X, expand_single,
      HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

/-- Evaluating `r(X ^ N)` in `K⸨X⸩` agrees with applying `LaurentSeries.expand K N` to `r`. -/
@[simp]
theorem expand_algebraMap_ratFunc (N : ℕ+) (r : K⟮X⟯) :
    expand K N (algebraMap K⟮X⟯ K⸨X⸩ r) = algebraMap K⟮X⟯ K⸨X⸩ (RatFunc.expand K N r) :=
  RingHom.congr_fun (expand_comp_algebraMap_ratFunc N) r

/-- The power series part `g.powerSeriesPart` of a Laurent series `g` algebraic over `K(X)` is
again algebraic over `K(X)`. -/
theorem isAlgebraic_powerSeriesPart {g : K⸨X⸩} (hg : IsAlgebraic K⟮X⟯ g) :
    IsAlgebraic K⟮X⟯ (g.powerSeriesPart : K⸨X⸩) := by
  have hsingle : (HahnSeries.single (-g.order) (1 : K) : K⸨X⸩) =
      algebraMap K⟮X⟯ K⸨X⸩ (RatFunc.X ^ (-g.order)) := by
    rw [RatFunc.single_zpow, map_zpow₀, RatFunc.coe_X]
  have halg_X : IsAlgebraic K⟮X⟯ (HahnSeries.single (-g.order) (1 : K) : K⸨X⸩) := by
    rw [hsingle]
    exact isAlgebraic_algebraMap _
  rw [ofPowerSeries_powerSeriesPart g]
  exact halg_X.mul hg

/-- Laurent expansion at zero intertwines rational and formal rescaling. -/
@[simp]
theorem rescale_algebraMap_ratFunc (q : Kˣ) (f : RatFunc K) :
    rescale q (algebraMap (RatFunc K) K⸨X⸩ f) =
      algebraMap (RatFunc K) K⸨X⸩ (TauCeti.RatFunc.rescale q f) := by
  have h : (rescale q).toRingEquiv.toRingHom.comp (algebraMap (RatFunc K) K⸨X⸩) =
      (algebraMap (RatFunc K) K⸨X⸩).comp (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
      (Polynomial.ringHom_ext' ?_ ?_)
    · refine RingHom.ext fun a ↦ ?_
      simp [RatFunc.coe_C, HahnSeries.C_apply]
    · simp [RatFunc.coe_X, HahnSeries.C_apply, HahnSeries.single_mul_single]
  exact RingHom.congr_fun h f

end TauCeti.LaurentSeries

namespace RatFunc

variable {K : Type*} [Field K]

/-- An infinite-order rescaling fixes exactly the constant rational functions. -/
theorem rescale_eq_self_iff_mem_range_C {q : Kˣ} (hq : ¬ IsOfFinOrder q) (f : RatFunc K) :
    TauCeti.RatFunc.rescale q f = f ↔ f ∈ Set.range C := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (TauCeti.LaurentSeries.rescale_eq_self_iff_mem_range_C hq
      (algebraMap (RatFunc K) K⸨X⸩ f)).mp (by simp [hf])
    exact ⟨c, (algebraMap (RatFunc K) K⸨X⸩).injective ((TauCeti.RatFunc.coe_C c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    simp

end RatFunc

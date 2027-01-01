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
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.RingTheory.HahnSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Order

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

* `LaurentPolynomial.algebraMap_ratFunc_laurentEval`: Laurent evaluation followed by rational
  expansion agrees with the finite-support inclusion and coefficient extension.
* `TauCeti.RatFunc.coe_C`: the Laurent expansion of `RatFunc.C c` is `HahnSeries.C c`.
* `RatFunc.coe_eq_coe_div_iff`: for `Q ≠ 0`, a power series `f` is the expansion of `P / Q` exactly
  when `Q * f = P`; `RatFunc.coe_eq_coe_iff_denom_mul_eq_num` is the case of the reduced fraction of
  a rational function `p`. In that case `denom p` does not vanish at `0`
  (`TauCeti.RatFunc.coeff_zero_denom_ne_zero_of_coe_eq`).
* `RatFunc.leadingCoeffAtZero`: writing a nonzero `f ∈ K(X)` as `f = X ^ a · u` with `u` regular
  and nonzero at `0`, the value `u(0)`, read off the Laurent expansion, as a monoid-with-zero hom.
  `RatFunc.units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow` computes it on units `c X ^ n`. The
  order `a` is the order at the place `X = 0`,
  `(TauCeti.Place.adicOfIrreducible Polynomial.irreducible_X).ord`.
* `RatFunc.algebraMap_mapRingHom`: the Laurent expansion of the image of a rational
  function under a coefficient map `f : K →+* L` is the coefficientwise image of its Laurent
  expansion; consequently `RatFunc.leadingCoeffAtZero_mapRingHom`, the leading coefficient at `0`
  of the image is the image of the leading coefficient.
* `TauCeti.RatFunc.isScalarTower_laurentSeries_algebra`,
  `TauCeti.RatFunc.isScalarTower_laurentSeries`: the scalar tower for the algebra-map and
  coefficientwise actions of `K` on `K⸨X⸩`.
* `TauCeti.RatFunc.transcendental_coe`: the Laurent expansion of a nonconstant rational function is
  transcendental over the constants.
* `TauCeti.RatFunc.isAlgebraic_of_isAlgebraic_adjoin_coe`: a Laurent series algebraic over `K(p)`,
  where `p` is a rational function, is algebraic over `K(X)`.
* `RatFunc.isAlgebraic_adjoin_coe`: conversely, the expansion of every rational function is
  algebraic over `K(p)` when `p` is nonconstant.
* `RatFunc.range_algebraMap_adjoin_le`: `K(p)` lies in `K(X)` inside `K⸨X⸩`.
* `TauCeti.RatFunc.range_algebraMap_le_of_coe_X_mem`: for nonconstant `p`, a `K(p)`-subalgebra of
  `K⸨X⸩` that contains the variable contains the expansions of all rational functions.
* `TauCeti.LaurentSeries.expand_algebraMap_ratFunc` and
  `TauCeti.LaurentSeries.expand_comp_algebraMap_ratFunc`: evaluating `r(X ^ N)` in `K⸨X⸩` agrees
  with applying `LaurentSeries.expand K N` to `r`.
* `TauCeti.LaurentSeries.rescale_algebraMap_ratFunc`: Laurent expansion commutes with rescaling.
* `RatFunc.order_algebraMap_div`: the order at `0` of a quotient of nonzero polynomials is the
  difference of their trailing degrees. `RatFunc.order_X_zpow_mul`: for `f ≠ 0`, the order of
  `X ^ k * f` is `k` more than that of `f`.
* `RatFunc.intDegree_branchPointAut_swap_zero_two` and
  `RatFunc.order_branchPointAut_swap_zero_two`: the substitution `X ↦ 1 / X` exchanges the degree
  and the order at `0`, up to sign.
* `RatFunc.derivative_algebraMap_ratFunc`: the quotient rule for the Laurent expansion of a
  rational function.
* `RatFunc.rescale_eq_self_iff_mem_range_C`: an infinite-order shift fixes exactly the constants.
* `TauCeti.RatFunc.exists_rescale_mul_eq_mul_iff_mem_zpowers` characterizes
  rational gauge equivalence of constant rank-one systems `c` and `c'` by `c' c⁻¹ ∈ q^ℤ`.
* `TauCeti.LaurentSeries.isAlgebraic_powerSeriesPart`: `g.powerSeriesPart` is algebraic over `K(X)`
  whenever `g` is.
-/

public section

open scoped LaurentSeries Polynomial nonZeroDivisors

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

/-- A Laurent series that is algebraic over the subfield `K(p)` of `K⸨X⸩` generated by the expansion
of a rational function `p` is algebraic over `K(X)`. -/
theorem isAlgebraic_of_isAlgebraic_adjoin_coe {p : RatFunc K} {x : K⸨X⸩}
    (hx : IsAlgebraic (IntermediateField.adjoin K {(p : K⸨X⸩)}) x) : IsAlgebraic (RatFunc K) x :=
  .of_adjoin_image_algebraMap (K := K) (s := {p}) (by rwa [Set.image_singleton])

/-- The Laurent expansion at `0` of every rational function is algebraic over the subfield `K(p)`
of `K⸨X⸩` generated by the expansion of a nonconstant rational function `p`. This is
`RatFunc.isAlgebraic_adjoin_apply` for the Laurent expansion. -/
theorem _root_.RatFunc.isAlgebraic_adjoin_coe {p : RatFunc K}
    (hp : ¬∃ c, p = C c) (f : RatFunc K) :
    IsAlgebraic (IntermediateField.adjoin K {(p : K⸨X⸩)}) (f : K⸨X⸩) :=
  isAlgebraic_adjoin_apply hp (IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩) f

/-- Let `p` be a nonconstant rational function. A `K(p)`-subalgebra of `K⸨X⸩` that contains the
variable contains the Laurent expansion at `0` of every rational function: it contains the
polynomials, and it is closed under inverses of elements algebraic over `K(p)`. -/
theorem range_algebraMap_le_of_coe_X_mem {p : RatFunc K} (hp : ¬∃ c, p = C c)
    {W : Subalgebra (IntermediateField.adjoin K {(p : K⸨X⸩)}) K⸨X⸩}
    (hX : ((X : RatFunc K) : K⸨X⸩) ∈ W) :
    (algebraMap (RatFunc K) K⸨X⸩).range ≤ W.toSubring := by
  have hC (c : K) : algebraMap (RatFunc K) K⸨X⸩ (C c) ∈ W := by
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K (IntermediateField.adjoin K {(p : K⸨X⸩)}) K⸨X⸩]
    exact W.algebraMap_mem _
  have hpoly (q : K[X]) : algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) q) ∈ W := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simpa only [map_add] using W.add_mem hq hr
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      exact W.mul_mem (hC c) (W.pow_mem hX n)
  rintro _ ⟨f, rfl⟩
  rw [Subalgebra.mem_toSubring, ← f.num_div_denom, map_div₀, div_eq_mul_inv]
  exact W.mul_mem (hpoly _)
    (W.inv_mem_of_algebraic (x := ⟨_, hpoly f.denom⟩) (isAlgebraic_adjoin_coe hp _))

end TauCeti.RatFunc

namespace LaurentPolynomial

open scoped LaurentPolynomial RatFunc

/-- Evaluating a Laurent polynomial in the rational variable and expanding at zero agrees
with including it as a Laurent series and applying the coefficient map. -/
theorem algebraMap_ratFunc_laurentEval {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    (p : R[T;T⁻¹]) :
    algebraMap (RatFunc K) K⸨X⸩
        (TauCeti.laurentEval (R := R)
          (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) p) =
      HahnSeries.mapRingHom (algebraMap R K) (toLaurentSeries p) := by
  have hc (r : R) : algebraMap (RatFunc K) K⸨X⸩ (algebraMap R (RatFunc K) r) =
      HahnSeries.C (algebraMap R K r) := by
    rw [IsScalarTower.algebraMap_apply R K (RatFunc K), RatFunc.algebraMap_eq_C,
      TauCeti.RatFunc.coe_C]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T m r =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, hc, TauCeti.laurentEval_T,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, RatFunc.coe_X,
      ← RatFunc.single_zpow]
    simp [HahnSeries.C_apply]

end LaurentPolynomial

namespace RatFunc

variable {K : Type*} [Field K]

/-- A power series `f` is the Laurent expansion at `0` of the quotient `P / Q` of two polynomials,
with `Q ≠ 0`, if and only if `Q * f = P`. -/
theorem coe_eq_coe_div_iff {f : PowerSeries K} {P Q : K[X]} (hQ : Q ≠ 0) :
    (f : K⸨X⸩) = ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q : RatFunc K)) ↔
      (Q : PowerSeries K) * f = P := by
  have hd : algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) Q) ≠ 0 :=
    (map_ne_zero _).2 (algebraMap_ne_zero hQ)
  rw [map_div₀, eq_div_iff hd, mul_comm, ← coePolynomial_eq_algebraMap,
    ← coePolynomial_eq_algebraMap, ← coe_coe, ← coe_coe, ← PowerSeries.coe_mul,
    HahnSeries.ofPowerSeries_injective.eq_iff]

/-- A power series `f` is the Laurent expansion at `0` of a rational function `p` if and only if the
product of `f` with the denominator of `p` is the numerator of `p`. -/
theorem coe_eq_coe_iff_denom_mul_eq_num {f : PowerSeries K} {p : RatFunc K} :
    (f : K⸨X⸩) = p ↔ (p.denom : PowerSeries K) * f = p.num := by
  rw [← coe_eq_coe_div_iff p.denom_ne_zero, num_div_denom]

/-- The subfield `K(p)` of `K⸨X⸩` generated by the expansion of a rational function `p` consists of
expansions of rational functions. -/
theorem range_algebraMap_adjoin_le (p : RatFunc K) :
    (algebraMap (IntermediateField.adjoin K {(p : K⸨X⸩)}) K⸨X⸩).range ≤
      (algebraMap (RatFunc K) K⸨X⸩).range := by
  have hle : IntermediateField.adjoin K {(p : K⸨X⸩)} ≤
      (IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩).fieldRange :=
    IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨p, IsScalarTower.toAlgHom_apply _ _ _ p⟩)
  rintro _ ⟨x, rfl⟩
  obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 (hle x.property)
  rw [IsScalarTower.toAlgHom_apply] at hr
  exact ⟨r, by rw [IntermediateField.algebraMap_apply, hr]⟩

/-- The **leading coefficient at `0`** of a rational function `f`: the leading coefficient of its
Laurent expansion, that is, the value `u(0)` in `f = X ^ a · u` with `u` regular and nonzero
at `0`. It is multiplicative. -/
noncomputable def leadingCoeffAtZero : RatFunc K →*₀ K :=
  HahnSeries.leadingCoeffHom.comp (algebraMap (RatFunc K) K⸨X⸩ : RatFunc K →*₀ K⸨X⸩)

theorem leadingCoeffAtZero_apply (f : RatFunc K) :
    leadingCoeffAtZero f = (algebraMap (RatFunc K) K⸨X⸩ f).leadingCoeff := by
  simp [leadingCoeffAtZero]

@[simp]
theorem leadingCoeffAtZero_C (c : K) : leadingCoeffAtZero (C c) = c := by
  simp [leadingCoeffAtZero_apply, HahnSeries.C_apply]

@[simp]
theorem leadingCoeffAtZero_X : leadingCoeffAtZero (X : RatFunc K) = 1 := by
  simp [leadingCoeffAtZero_apply]

/-- The leading unit at `0` of a unit `c X ^ n` of `K(X)` is `c`. -/
theorem units_map_leadingCoeffAtZero_of_eq_C_mul_X_zpow {x : (RatFunc K)ˣ} {c : Kˣ} {n : ℤ}
    (hx : (x : RatFunc K) = C (c : K) * X ^ n) :
    Units.map leadingCoeffAtZero.toMonoidHom x = c :=
  Units.ext (by simp [hx])

/-- The Laurent expansion at `0` commutes with coefficient maps: for a ring hom `f : K →+* L`, the
Laurent expansion of the image of `x` under the induced map `K(X) → L(X)` is the Laurent expansion
of `x` with `f` applied to every coefficient. -/
theorem algebraMap_mapRingHom {L : Type*} [Field L] (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (x : RatFunc K) :
    algebraMap (RatFunc L) L⸨X⸩ (mapRingHom (Polynomial.mapRingHom f) hf x) =
      HahnSeries.mapRingHom f (algebraMap (RatFunc K) K⸨X⸩ x) := by
  have h : (algebraMap (RatFunc L) L⸨X⸩).comp (mapRingHom (Polynomial.mapRingHom f) hf) =
      (HahnSeries.mapRingHom f).comp (algebraMap (RatFunc K) K⸨X⸩) := by
    refine IsLocalization.ringHom_ext K[X]⁰ (Polynomial.ringHom_ext' ?_ ?_)
    · refine RingHom.ext fun a ↦ ?_
      simp only [RingHom.comp_apply, TauCeti.RatFunc.mapRingHom_algebraMap]
      simp [HahnSeries.C_apply, HahnSeries.mapRingHom_single]
    · simp only [RingHom.comp_apply, TauCeti.RatFunc.mapRingHom_algebraMap]
      simp [HahnSeries.mapRingHom_single]
  exact RingHom.congr_fun h x

/-- The leading coefficient at `0` commutes with the coefficient map `K(X) → L(X)` induced by a
field embedding `f : K →+* L`. -/
@[simp]
theorem leadingCoeffAtZero_mapRingHom {L : Type*} [Field L] (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (x : RatFunc K) :
    leadingCoeffAtZero (mapRingHom (Polynomial.mapRingHom f) hf x) =
      f (leadingCoeffAtZero x) := by
  rw [leadingCoeffAtZero_apply, leadingCoeffAtZero_apply, algebraMap_mapRingHom]
  simp [HahnSeries.leadingCoeff_eq, HahnSeries.order_mapRingHom_of_injective _ f.injective]

end RatFunc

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

open TauCeti.RatFunc

/-- The formal derivative of the Laurent expansion of a rational function `p / q` is the expansion
of `(p' q - p q') / q²`. -/
theorem derivative_algebraMap_ratFunc (r : K⟮X⟯) :
    LaurentSeries.derivative K (algebraMap K⟮X⟯ K⸨X⸩ r) =
      algebraMap K⟮X⟯ K⸨X⸩ (algebraMap K[X] K⟮X⟯
        (Polynomial.derivative r.num * r.denom - r.num * Polynomial.derivative r.denom) /
          algebraMap K[X] K⟮X⟯ r.denom ^ 2) := by
  have h (p : K[X]) : LaurentSeries.derivative K (algebraMap K⟮X⟯ K⸨X⸩ (algebraMap K[X] K⟮X⟯ p)) =
      algebraMap K⟮X⟯ K⸨X⸩ (algebraMap K[X] K⟮X⟯ (Polynomial.derivative p)) := by
    simp only [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
      ← PowerSeries.coe_derivative, PowerSeries.derivative_coe]
  conv_lhs => rw [← r.num_div_denom, map_div₀, LaurentSeries.derivative_div, h, h]
  simp only [map_div₀, map_sub, map_mul, map_pow]

/-- The initial coefficient at zero of `f(qX)` is `q ^ ord₀ f` times that of `f`. -/
@[simp] theorem leadingCoeffAtZero_rescale (q : Kˣ) (f : RatFunc K) :
    leadingCoeffAtZero (rescale q f) =
      ↑(q ^ (algebraMap (RatFunc K) K⸨X⸩ f).order) * leadingCoeffAtZero f := by
  rw [leadingCoeffAtZero_apply, leadingCoeffAtZero_apply,
    ← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc, TauCeti.LaurentSeries.leadingCoeff_rescale]

/-- Dilation of the variable preserves the Laurent order of a rational function at zero. -/
@[simp] theorem order_rescale (q : Kˣ) (f : RatFunc K) :
    (algebraMap (RatFunc K) K⸨X⸩ (rescale q f)).order =
      (algebraMap (RatFunc K) K⸨X⸩ f).order := by
  rw [← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc, TauCeti.LaurentSeries.order_rescale]

/-- The Laurent order at zero of a polynomial is its trailing degree. Both are `0` for the zero
polynomial. -/
@[simp] theorem order_algebraMap {P : K[X]} :
    (algebraMap (RatFunc K) K⸨X⸩ (algebraMap K[X] (RatFunc K) P)).order = P.natTrailingDegree := by
  rw [← coePolynomial_eq_algebraMap, ← coe_coe, PowerSeries.order_coe,
    Polynomial.order_coe_eq_trailingDegree, Polynomial.natTrailingDegree]

/-- The Laurent order at zero of a quotient of nonzero polynomials is the difference of their
trailing degrees. -/
theorem order_algebraMap_div {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (algebraMap (RatFunc K) K⸨X⸩
      (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)).order =
      P.natTrailingDegree - Q.natTrailingDegree := by
  rw [map_div₀, HahnSeries.order_div ((map_ne_zero _).2 (algebraMap_ne_zero hP))
    ((map_ne_zero _).2 (algebraMap_ne_zero hQ)), order_algebraMap, order_algebraMap]

/-- Multiplying a nonzero rational function by `X ^ k` raises its Laurent order at zero by `k`. -/
theorem order_X_zpow_mul {f : RatFunc K} (hf : f ≠ 0) (k : ℤ) :
    (algebraMap (RatFunc K) K⸨X⸩ (X ^ k * f)).order =
      k + (algebraMap (RatFunc K) K⸨X⸩ f).order := by
  rw [map_mul, map_zpow₀, HahnSeries.order_mul (zpow_ne_zero k ((map_ne_zero _).2 X_ne_zero))
    ((map_ne_zero _).2 hf)]
  simp

/-- The Laurent order at zero of `f(1 / X)` is minus the degree of `f`. -/
@[simp] theorem order_branchPointAut_swap_zero_two (f : RatFunc K) :
    (algebraMap (RatFunc K) K⸨X⸩ (branchPointAut K (Equiv.swap 0 2) f)).order = -f.intDegree := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have hn : f.num ≠ 0 := num_ne_zero hf
  have hd : f.denom ≠ 0 := f.denom_ne_zero
  have hn' := le_max_left f.num.natDegree f.denom.natDegree
  have hd' := le_max_right f.num.natDegree f.denom.natDegree
  conv_lhs => rw [← f.num_div_denom]
  rw [branchPointAut_swap_zero_two_algebraMap_div_algebraMap hn' hd',
    order_algebraMap_div (Polynomial.reflect_eq_zero_iff.not.2 hn)
      (Polynomial.reflect_eq_zero_iff.not.2 hd),
    Polynomial.natTrailingDegree_reflect _ hn hn', Polynomial.natTrailingDegree_reflect _ hd hd',
    intDegree]
  omega

/-- The degree of `f(1 / X)` is minus the Laurent order of `f` at zero. It is not minus the degree
of `f`: for `f = 1 / (1 - X)`, of degree `-1`, the degree of `f(1 / X) = -X / (1 - X)` is `0`. -/
@[simp] theorem intDegree_branchPointAut_swap_zero_two (f : RatFunc K) :
    (branchPointAut K (Equiv.swap 0 2) f).intDegree =
      -(algebraMap (RatFunc K) K⸨X⸩ f).order := by
  rw [← neg_eq_iff_eq_neg, ← order_branchPointAut_swap_zero_two,
    branchPointAut_swap_zero_two_apply_apply]

/-- If the polynomials `P` and `Q` do not vanish at zero, then substituting `1 / X` for `X` in
`X ^ k * (P / Q)` gives a rational function of degree `-k`, whatever the degrees of `P` and `Q`. -/
theorem intDegree_branchPointAut_swap_zero_two_X_zpow_mul_div {P Q : K[X]}
    (hP : P.coeff 0 ≠ 0) (hQ : Q.coeff 0 ≠ 0) (k : ℤ) :
    (branchPointAut K (Equiv.swap 0 2)
      (X ^ k * (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q))).intDegree =
        -k := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  rw [intDegree_branchPointAut_swap_zero_two,
    order_X_zpow_mul (div_ne_zero (algebraMap_ne_zero hP0) (algebraMap_ne_zero hQ0)),
    order_algebraMap_div hP0 hQ0, Polynomial.natTrailingDegree_eq_zero.2 (.inr hP),
    Polynomial.natTrailingDegree_eq_zero.2 (.inr hQ), sub_self, add_zero]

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

namespace TauCeti.RatFunc

variable {K : Type*} [Field K]

/-- If the Laurent expansion at `0` of a rational function `p` is a power series, then the
denominator of `p` does not vanish at `0`. -/
theorem coeff_zero_denom_ne_zero_of_coe_eq {f : PowerSeries K} {p : RatFunc K}
    (h : (f : K⸨X⸩) = p) : p.denom.coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  intro h0
  have h1 : 0 = p.num.eval 0 := by
    simpa [Polynomial.coeff_zero_eq_eval_zero, h0] using
      congrArg PowerSeries.constantCoeff (RatFunc.coe_eq_coe_iff_denom_mul_eq_num.1 h)
  simpa [Polynomial.coe_aeval_eq_eval, h0, ← h1] using
    Polynomial.aeval_ne_zero_of_isCoprime p.isCoprime_num_denom (0 : K)

/-- Two rank-one constant rational `q`-difference systems `c, c' ∈ Kˣ` are rationally gauge
equivalent if and only if `c' c⁻¹ ∈ q^ℤ`. -/
theorem exists_rescale_mul_eq_mul_iff_mem_zpowers (q c c' : Kˣ) :
    (∃ g : (RatFunc K)ˣ, rescale q g.val * algebraMap K (RatFunc K) (c : K) =
        algebraMap K (RatFunc K) (c' : K) * g.val) ↔
      c' * c⁻¹ ∈ Subgroup.zpowers q := by
  constructor
  · rintro ⟨g, hg⟩
    have hc0 : algebraMap K (RatFunc K) (c : K) ≠ 0 := (map_ne_zero _).mpr c.ne_zero
    have hgr : rescale q g.val =
        algebraMap K (RatFunc K) ((c' * c⁻¹ : Kˣ) : K) * g.val := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      field_simp [hc0]; linear_combination hg
    have hls := congrArg (algebraMap (RatFunc K) K⸨X⸩) hgr
    rw [← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc, map_mul,
      ← IsScalarTower.algebraMap_apply] at hls
    have hcm := congrArg HahnSeries.leadingCoeff hls
    simp only [TauCeti.LaurentSeries.leadingCoeff_rescale, HahnSeries.leadingCoeff_mul,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single] at hcm
    exact ⟨(algebraMap (RatFunc K) K⸨X⸩ g.val).order, Units.ext (mul_right_cancel₀
      (HahnSeries.leadingCoeff_ne_zero.mpr ((map_ne_zero _).mpr g.ne_zero)) hcm)⟩
  · rintro ⟨m, hm⟩
    refine ⟨Units.mk0 ((RatFunc.X : RatFunc K) ^ m) (zpow_ne_zero m RatFunc.X_ne_zero), ?_⟩
    have hm' : (q : K) ^ m = (c' : K) * (c : K)⁻¹ := by
      simpa only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val] using
        congrArg Units.val hm
    have hmapped := congrArg (algebraMap K (RatFunc K)) hm'
    simp only [map_zpow₀, map_mul, map_inv₀] at hmapped
    simp only [Units.val_mk0, map_zpow₀, rescale_X, mul_zpow,
      ← _root_.RatFunc.algebraMap_eq_C, hmapped]
    field_simp [(map_ne_zero (algebraMap K (RatFunc K))).mpr c.ne_zero]

end TauCeti.RatFunc

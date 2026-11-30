/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
public import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
public import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
public import TauCeti.RingTheory.Valuation.Ramification.Idx

import Mathlib.RingTheory.Valuation.Integral
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.Monoid.Unbundled.WithTop
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Valuation.Denominator
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Extensions of discrete valuations and ramification scaling

This file develops two complementary parts of the extension theory of discrete valuations:

1. **Rank-one discrete valuations and ramification scaling**: for a valuation `w` on a `K`-algebra
   `L` extending a rank-one discrete valuation `v` on `K` (`v.HasExtension w`), we transfer
   discreteness along finite-index and finite extensions, prove generator and additive ramification
   scaling `w.intAddVal (algebraMap K L x) = w.ramificationIdx K • v.intAddVal x`, compare
   `w.ramificationIdx` with `Valuation.ordIndex` (on a division ring `L` over a field `K`) and with
   `Ideal.ramificationIdx` (on fields), and construct the base-normalized real additive valuation
   `w.realAddValOver K` together with its rational-value denominator bounds.
2. **Normalized extensions of henselian discrete valuations**: for a surjective `ℤᵐ⁰`-valued
   valuation `v` of a field `F` whose valuation ring `R` is henselian, and a finite extension
   `E / F`, we construct the unique surjective `ℤᵐ⁰`-valued valuation
   `Valuation.normalizedExtension` of `E` that is at most `1` on `R`, whose valuation ring is the
   integral closure of `R` in `E`, and prove uniqueness and tower compatibility.

## Main definitions

* `Valuation.realAddValOver`: the base-normalized real additive valuation
  `AddValuation L (WithTop ℝ)` dividing `w.intAddVal` by `w.ramificationIdx K`.
* `Valuation.normalizedExtension`: the normalized extension of `v` to a finite extension `E`.

## Main results

* `Valuation.IsRankOneDiscrete.of_surjective`, `Valuation.IsRankOneDiscrete.of_isFiniteRelIndex`,
  and `Valuation.IsRankOneDiscrete.of_finite`: discreteness for surjective valuations into cyclic
  groups with zero (such as `ℤᵐ⁰`), and transfer along finite-index and finite extensions.
* `Valuation.generator_comap_eq_pow_ramificationIdx`, `Valuation.intAddVal_algebraMap`, and
  `Valuation.ramificationIdx_eq_ideal_ramificationIdx`: generator scaling, additive scaling, and
  agreement with `Ideal.ramificationIdx`.
* `Valuation.normalization_comap_discreteNormalization` and `Valuation.ramificationIdx_eq_ordIndex`:
  compatibility with `ordIndex` and `normalization` on a division ring over a field.
* `Valuation.realAddValOver_algebraMap`, `Valuation.exists_realAddValOver_eq_ratCast_iff_of_pos`,
  and `Valuation.den_le_finrank_of_realAddValOver_eq_ratCast`: restriction, rational range
  characterization, and denominator bounds for `w.realAddValOver K`.
* `Valuation.isDiscreteValuationRing_integralClosure`, `Valuation.normalizedExtension_surjective`,
  `Valuation.isRankOneDiscrete_normalizedExtension`, `Valuation.normalizedExtension_le_one_iff`,
  `Valuation.isEquiv_comap_normalizedExtension`, `Valuation.hasExtension_normalizedExtension`, and
  `Valuation.ord_normalizedExtension_algebraMap`: properties of the normalized extension.
* `Valuation.eq_normalizedExtension_of_forall_le_one` and
  `Valuation.eq_normalizedExtension_of_isEquiv`: uniqueness among surjective valuations of `E`.
* `Valuation.isEquiv_comap_normalizedExtension_of_isScalarTower`,
  `Valuation.hasExtension_normalizedExtension_of_isScalarTower`, and
  `Valuation.ramificationIdx_normalizedExtension_eq_mul`: compatibility with a finite tower, and
  multiplicativity of ramification indices.

## References

* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter I, §4 and Chapter II, §2.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §6.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, 2nd ed., Appendix
  A.6, Proposition A.6.8.
* The Stacks Project, Tag 09E4 and Remark 15.116.1 (Tag 09EM).
-/

public section

open scoped WithZero
open MonoidWithZeroHom

namespace Valuation

section Discreteness

variable {K L ΓK ΓL : Type*}
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]

/-- A surjective valuation into a linearly ordered commutative group with zero whose units form a
nontrivial cyclic group (such as `ℤᵐ⁰`) is rank-one discrete. -/
theorem IsRankOneDiscrete.of_surjective {R Γ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ] [IsCyclic Γˣ] [Nontrivial Γˣ]
    {v : Valuation R Γ} (hv : Function.Surjective v) : v.IsRankOneDiscrete :=
  have := v.nontrivial_valueGroup_of_surjective hv
  .mk' v

/-- Restricting a valuation `w` extending a rank-one discrete valuation `v` along `algebraMap K L`
produces a rank-one discrete valuation. -/
theorem isRankOneDiscrete_comap_of_hasExtension [CommRing K] [Ring L] [Algebra K L]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w] :
    (w.comap (algebraMap K L)).IsRankOneDiscrete :=
  .of_isEquiv (HasExtension.val_isEquiv_comap (vR := v) (vA := w))

/-- **Discreteness passes along finite-index valuation extensions.** If `w` extends a rank-one
discrete valuation `v` and `(w.comap (algebraMap K L)).valueGroup` has finite relative index in
`w.valueGroup`, then `w` is rank-one discrete. -/
theorem IsRankOneDiscrete.of_isFiniteRelIndex [CommRing K] [Ring L] [Algebra K L]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w]
    [((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup] :
    w.IsRankOneDiscrete := by
  have := isRankOneDiscrete_comap_of_hasExtension v w
  obtain ⟨x, hx0, hx1⟩ :=
    (inferInstance : (w.comap (algebraMap K L)).IsNontrivial).exists_val_nontrivial
  have : w.IsNontrivial := ⟨algebraMap K L x, hx0, hx1⟩
  have : IsCyclic w.valueGroup :=
    Subgroup.isCyclic_of_isFiniteRelIndex (w.comap (algebraMap K L)).valueGroup w.valueGroup
  exact .mk' w

/-- **Discreteness passes to finite extensions.** Any valuation on a finite division-ring extension
`L / K` extending a rank-one discrete valuation on `K` is rank-one discrete. -/
theorem IsRankOneDiscrete.of_finite [Field K] [DivisionRing L] [Algebra K L] [Module.Finite K L]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w] :
    w.IsRankOneDiscrete :=
  of_isFiniteRelIndex v w

end Discreteness

section Scaling

variable {K L ΓK ΓL : Type*} [CommRing K] [Ring L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]

/-- Restricting `w.discreteNormalization` along `algebraMap K L` produces a valuation equivalent to
`v`. -/
theorem isEquiv_comap_discreteNormalization (v : Valuation K ΓK)
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] [v.HasExtension w] :
    (w.discreteNormalization.comap (algebraMap K L)).IsEquiv v :=
  (w.isEquiv_discreteNormalization.comap (algebraMap K L)).trans
    (HasExtension.val_isEquiv_comap (vR := v) (vA := w)).symm

/-- Restricting `w.discreteNormalization` along `algebraMap K L` produces a rank-one discrete
valuation. -/
theorem isRankOneDiscrete_comap_discreteNormalization (v : Valuation K ΓK) [v.IsRankOneDiscrete]
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] [v.HasExtension w] :
    (w.discreteNormalization.comap (algebraMap K L)).IsRankOneDiscrete :=
  .of_isEquiv (isEquiv_comap_discreteNormalization v w).symm

/-- When both `w` and `w.comap (algebraMap K L)` are rank-one discrete, the generator of
`(w.comap (algebraMap K L)).valueGroup` is `hw.generator ^ w.ramificationIdx K`. -/
theorem generator_comap_eq_pow_ramificationIdx (w : Valuation L ΓL) [hw : w.IsRankOneDiscrete]
    [hu : (w.comap (algebraMap K L)).IsRankOneDiscrete] :
    hu.generator = hw.generator ^ w.ramificationIdx K := by
  have hmem : hu.generator ∈ Subgroup.zpowers hw.generator := by
    rw [hw.generator_zpowers_eq_valueGroup]
    exact w.valueGroup_comap_le (algebraMap K L) hu.generator_mem_valueGroup
  have hmabs := Subgroup.mabs_pow_relIndex_zpowers hmem
  rw [hu.generator_zpowers_eq_valueGroup, hw.generator_zpowers_eq_valueGroup,
    ← ramificationIdx_def, mabs_of_lt_one hw.generator_lt_one,
    mabs_of_lt_one hu.generator_lt_one, inv_pow, inv_inj] at hmabs
  exact hmabs.symm

/-- **Positivity of the ramification index** for any extension of rank-one discrete valuations on a
`K`-algebra `L`, with no finiteness hypothesis on `L / K`. -/
theorem HasExtension.ramificationIdx_pos (v : Valuation K ΓK) [v.IsRankOneDiscrete]
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] [v.HasExtension w] :
    0 < w.ramificationIdx K := by
  have := isRankOneDiscrete_comap_of_hasExtension v w
  refine Nat.pos_of_ne_zero fun h0 ↦
    IsRankOneDiscrete.generator_ne_one (w.comap (algebraMap K L)) ?_
  rw [generator_comap_eq_pow_ramificationIdx w, h0, pow_zero]

variable (v : Valuation K ΓK) [hv : v.IsRankOneDiscrete]
  (w : Valuation L ΓL) [hw : w.IsRankOneDiscrete] [v.HasExtension w]

/-- On `algebraMap K L x`, `w.discreteNormalization` raises `v.discreteNormalization x` to the
power `w.ramificationIdx K`. -/
theorem discreteNormalization_algebraMap (x : K) :
    w.discreteNormalization (algebraMap K L x) =
      v.discreteNormalization x ^ w.ramificationIdx K := by
  have hequiv := HasExtension.val_isEquiv_comap (vR := v) (vA := w)
  have hu := isRankOneDiscrete_comap_of_hasExtension v w
  rcases eq_or_ne (v x) 0 with hx | hx
  · have hwx : w (algebraMap K L x) = 0 := by
      simpa only [comap_apply] using hequiv.eq_zero.mp hx
    rw [w.discreteNormalization_eq_zero_iff.mpr hwx, v.discreteNormalization_eq_zero_iff.mpr hx,
      zero_pow (HasExtension.ramificationIdx_pos v w).ne']
  · set u := w.comap (algebraMap K L)
    set m := ord u.discreteNormalization x
    have hux_val : u x = (hu.generator : ΓL) ^ m :=
      (u.ord_discreteNormalization_eq_iff (hequiv.eq_zero.ne.mp hx)).mp rfl
    have hwx_val : w (algebraMap K L x) = (hw.generator : ΓL) ^ (w.ramificationIdx K * m) := by
      rw [← comap_apply (algebraMap K L) w x, hux_val, generator_comap_eq_pow_ramificationIdx w,
        Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    rw [w.discreteNormalization_eq_exp_neg_iff.mpr hwx_val, hequiv.discreteNormalization_eq,
      u.discreteNormalization_eq_exp_neg_iff.mpr hux_val, ← WithZero.exp_nsmul, nsmul_eq_mul,
      neg_mul_eq_mul_neg]

/-- On `algebraMap K L x`, the order for `w.discreteNormalization` is `w.ramificationIdx K` times
the order for `v.discreteNormalization`. -/
theorem ord_discreteNormalization_algebraMap (x : K) :
    ord w.discreteNormalization (algebraMap K L x) =
      w.ramificationIdx K * ord v.discreteNormalization x := by
  rw [ord_def, discreteNormalization_algebraMap v w x, WithZero.log_pow, nsmul_eq_mul, ord_def,
    mul_neg]

/-- **Ramification scaling of `intAddVal`.** Restricting `w.intAddVal` along `algebraMap K L`
multiplies `v.intAddVal` by `w.ramificationIdx K`. -/
theorem intAddVal_algebraMap (x : K) :
    w.intAddVal (algebraMap K L x) = w.ramificationIdx K • v.intAddVal x := by
  rw [intAddVal_apply, discreteNormalization_algebraMap v w x, ← map_pow, ← intAddVal_apply,
    AddValuation.map_pow]

/-- **Ramification scaling of `realAddVal`.** Restricting `w.realAddVal` along `algebraMap K L`
multiplies `v.realAddVal` by `w.ramificationIdx K`. -/
theorem realAddVal_algebraMap (x : K) :
    w.realAddVal (algebraMap K L x) = w.ramificationIdx K • v.realAddVal x := by
  rw [realAddVal_eq_map, intAddVal_algebraMap v w x, ← AddValuation.map_pow,
    ← realAddVal_eq_map, AddValuation.map_pow]

/-- A uniformizer of `v` in `K` has normalized integer additive valuation `w.ramificationIdx K` in
`L`. -/
theorem IsUniformizer.intAddVal_algebraMap {v : Valuation K ΓK} [v.IsRankOneDiscrete]
    {w : Valuation L ΓL} [w.IsRankOneDiscrete] [v.HasExtension w] {π : K}
    (hπ : v.IsUniformizer π) :
    w.intAddVal (algebraMap K L π) = w.ramificationIdx K := by
  simp [Valuation.intAddVal_algebraMap v w π, hπ.intAddVal_eq_one]

/-- `w.ramificationIdx K` is uniquely characterized as the natural number `e` for which
`w.intAddVal` restricts to `e • v.intAddVal` on `K`. -/
theorem ramificationIdx_eq_iff_forall_intAddVal {e : ℕ} :
    w.ramificationIdx K = e ↔ ∀ x : K, w.intAddVal (algebraMap K L x) = e • v.intAddVal x := by
  refine ⟨fun h x ↦ h ▸ intAddVal_algebraMap v w x, fun h ↦ ?_⟩
  obtain ⟨r, hr, s, hs, hrs⟩ :=
    (mem_valueGroup_iff_of_comm' (v : K →*₀ ΓK)).mp (IsRankOneDiscrete.generator_mem_valueGroup v)
  rw [coe_toMonoidWithZeroHom] at hr hs hrs
  have hord : ord v.discreteNormalization s = ord v.discreteNormalization r + 1 := by
    rw [v.ord_discreteNormalization_eq_iff hs, ← hrs,
      (v.ord_discreteNormalization_eq_iff hr).mp rfl, zpow_add_one₀ (Units.ne_zero _)]
  have h1 := h r; have h2 := h s
  simp only [intAddVal_algebraMap v w, v.intAddVal_of_map_ne_zero hr, v.intAddVal_of_map_ne_zero hs,
    ← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, hord] at h1 h2
  exact_mod_cast (by linarith : (w.ramificationIdx K : ℤ) = e)

end Scaling

section OrdIndex

variable {K L ΓK ΓL : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
  (w : Valuation L ΓL) [w.IsRankOneDiscrete]

/-- **Comparison with `Valuation.ordIndex`.** For a rank-one discrete valuation `w` on a division
ring `L` over a field `K`,
`w.ramificationIdx K = ordIndex (w.discreteNormalization.comap (algebraMap K L))`.
-/
theorem ramificationIdx_eq_ordIndex :
    w.ramificationIdx K = ordIndex (w.discreteNormalization.comap (algebraMap K L)) := by
  have htop :=
    w.discreteNormalization.valueGroup_eq_top_of_surjective w.discreteNormalization_surjective
  have hg₀ :=
    IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective w.discreteNormalization_surjective
  have hzpow : Subgroup.zpowers (Units.mk0 (WithZero.exp (-1 : ℤ)) (by simp)) = ⊤ := by
    rw [← hg₀, IsRankOneDiscrete.generator_zpowers_eq_valueGroup, htop]
  rw [w.isEquiv_discreteNormalization.symm.ramificationIdx_eq, ramificationIdx_def, htop,
    Subgroup.relIndex_top_right, valueGroup_eq_zpowers_ordIndex,
    Subgroup.index_zpowers_zpow hzpow, orderOf_eq_zero
      (not_isOfFinOrder_of_isMulTorsionFree (hg₀ ▸ IsRankOneDiscrete.generator_ne_one _)),
    Nat.cast_zero, Int.gcd_zero_right, Int.natAbs_natCast]

/-- Normalizing the restriction of `w.discreteNormalization` to `K` recovers
`v.discreteNormalization`. -/
theorem normalization_comap_discreteNormalization (v : Valuation K ΓK) [v.IsRankOneDiscrete]
    [v.HasExtension w] :
    normalization (w.discreteNormalization.comap (algebraMap K L)) = v.discreteNormalization := by
  have := isRankOneDiscrete_comap_discreteNormalization v w
  exact eq_of_isEquiv_of_surjective
    (normalization_surjective _ (ordIndex_ne_zero_of_isNontrivial _))
    v.discreteNormalization_surjective
    ((isEquiv_normalization _).trans ((isEquiv_comap_discreteNormalization v w).trans
      v.isEquiv_discreteNormalization.symm))

end OrdIndex

section ValuationSubring

variable {K L ΓK ΓL : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
  (v : Valuation K ΓK) [v.IsRankOneDiscrete]
  (w : Valuation L ΓL) [w.IsRankOneDiscrete] [v.HasExtension w]

/-- **Maximal-ideal ramification identity.** In the extension of valuation subrings induced by
`v.HasExtension w`, the maximal ideal of `v.valuationSubring` generates the `w.ramificationIdx K`-th
power of the maximal ideal of `w.valuationSubring`. -/
theorem map_maximalIdeal_valuationSubring :
    (IsLocalRing.maximalIdeal v.valuationSubring).map
      (algebraMap v.valuationSubring w.valuationSubring) =
      IsLocalRing.maximalIdeal w.valuationSubring ^ w.ramificationIdx K := by
  obtain ⟨πK, hπK⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial v
  obtain ⟨πL, hπL⟩ := exists_isUniformizer_of_isCyclic_of_nontrivial w
  rw [hπK.is_generator, hπL.is_generator, Ideal.span_singleton_pow, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_eq_span_singleton]
  have hval : w ((algebraMap v.valuationSubring w.valuationSubring πK : L)) =
      w (((πL ^ w.ramificationIdx K : w.valuationSubring) : L)) := by
    apply w.isEquiv_discreteNormalization.eq_iff.mp
    rw [HasExtension.coe_algebraMap_valuationSubring_eq, discreteNormalization_algebraMap v w,
      hπK.discreteNormalization_eq_exp_neg_one, ← hπL.discreteNormalization_eq_exp_neg_one,
      SubmonoidClass.coe_pow,
      map_pow]
  exact associated_of_dvd_dvd
    ((Valuation.valuationSubring.integers w).dvd_iff_le.mpr hval.ge)
    ((Valuation.valuationSubring.integers w).dvd_iff_le.mpr hval.le)

/-- **Agreement of value-group and ideal-theoretic ramification indices.** For rank-one discrete
valuations on a field extension `L / K` with `v.HasExtension w`, `w.ramificationIdx K` equals
`(maximalIdeal w.valuationSubring).ramificationIdx v.valuationSubring`. -/
theorem ramificationIdx_eq_ideal_ramificationIdx :
    w.ramificationIdx K =
      (IsLocalRing.maximalIdeal w.valuationSubring).ramificationIdx v.valuationSubring :=
  (TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow
    (map_maximalIdeal_valuationSubring v w)).symm

end ValuationSubring

section RealAddValOver

section Ring

variable {K L ΓK ΓL ΓL' : Type*} [CommRing K] [Ring L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
  [LinearOrderedCommGroupWithZero ΓL']
  (w : Valuation L ΓL) [w.IsRankOneDiscrete]

/-- The **base-normalized real additive valuation** of `w` on a `K`-algebra `L`: it divides
`w.intAddVal` by `w.ramificationIdx K` (and restricts to `v.realAddVal` when `w` extends `v`). -/
noncomputable def realAddValOver (K : Type*) [CommRing K] [Algebra K L] :
    AddValuation L (WithTop ℝ) :=
  w.intAddVal.map
    { ({ toFun := fun m : ℤ ↦ (m : ℝ) / (w.ramificationIdx K : ℝ)
         map_zero' := by simp
         map_add' := fun a b ↦ by push_cast; exact add_div _ _ _ } : ℤ →+ ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h ↦
        div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Nat.cast_nonneg _) }
    rfl

/-- Pointwise evaluation of `Valuation.realAddValOver`. -/
theorem realAddValOver_apply (y : L) :
    w.realAddValOver K y = (w.intAddVal y).map (fun m : ℤ ↦ (m : ℝ) / (w.ramificationIdx K : ℝ)) :=
  (rfl)

/-- `w.realAddValOver K` is `w.realAddVal` divided pointwise by `w.ramificationIdx K`. -/
theorem realAddValOver_eq_map_realAddVal (y : L) :
    w.realAddValOver K y = (w.realAddVal y).map (fun t : ℝ ↦ t / (w.ramificationIdx K : ℝ)) := by
  cases h : w.intAddVal y <;> simp [realAddValOver_apply, realAddVal_eq_map, h]

/-- Over its own base ring `K`, `v.realAddValOver K` agrees with `v.realAddVal`. -/
@[simp]
theorem realAddValOver_self (v : Valuation K ΓL) [v.IsRankOneDiscrete] :
    v.realAddValOver K = v.realAddVal :=
  AddValuation.ext fun _ ↦ by simp [realAddValOver_apply, realAddVal_eq_map]

/-- `w.realAddValOver K` takes the value `⊤` exactly on the valuation support of `w`. -/
@[simp]
theorem realAddValOver_eq_top_iff {y : L} : w.realAddValOver K y = ⊤ ↔ w y = 0 := by
  rw [realAddValOver_apply, WithTop.map_eq_top_iff, intAddVal_eq_top_iff]

/-- Outside the valuation support, `w.realAddValOver K y` is
`(ord w.discreteNormalization y : ℝ) / w.ramificationIdx K`. -/
theorem realAddValOver_of_map_ne_zero {y : L} (hy : w y ≠ 0) :
    w.realAddValOver K y =
      (((ord w.discreteNormalization y : ℝ) / (w.ramificationIdx K : ℝ)) : WithTop ℝ) := by
  rw [realAddValOver_apply, w.intAddVal_of_map_ne_zero hy, WithTop.map_coe]

/-- Multiplying `w.realAddValOver K` by `w.ramificationIdx K` recovers `w.realAddVal` whenever the
ramification index is positive. -/
theorem ramificationIdx_nsmul_realAddValOver_of_pos (he : 0 < w.ramificationIdx K) (y : L) :
    w.ramificationIdx K • w.realAddValOver K y = w.realAddVal y := by
  rw [realAddValOver_eq_map_realAddVal]
  cases w.realAddVal y with
  | top => rw [WithTop.map_top, WithTop.nsmul_top_of_ne_zero he.ne']
  | coe t =>
    rw [WithTop.map_coe, ← WithTop.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ t (Nat.cast_ne_zero.mpr he.ne')]

/-- When `0 < w.ramificationIdx K`, `w.realAddValOver K` reverses the preorder of `w`. -/
theorem realAddValOver_le_realAddValOver_iff_of_pos (he : 0 < w.ramificationIdx K) {x y : L} :
    w.realAddValOver K x ≤ w.realAddValOver K y ↔ w y ≤ w x := by
  rw [realAddValOver_eq_map_realAddVal, realAddValOver_eq_map_realAddVal,
    (strictMono_div_right_of_pos (Nat.cast_pos.mpr he)).withTop_map.le_iff_le,
    realAddVal_le_realAddVal_iff]

/-- When `0 < w.ramificationIdx K`, `w.realAddValOver K` reverses the strict order of `w`. -/
theorem realAddValOver_lt_realAddValOver_iff_of_pos (he : 0 < w.ramificationIdx K) {x y : L} :
    w.realAddValOver K x < w.realAddValOver K y ↔ w y < w x := by
  rw [← not_le, realAddValOver_le_realAddValOver_iff_of_pos w he, not_le]

/-- When `0 < w.ramificationIdx K`, `0 ≤ w.realAddValOver K y` is equivalent to `w y ≤ 1`. -/
theorem realAddValOver_nonneg_iff_of_pos (he : 0 < w.ramificationIdx K) {y : L} :
    0 ≤ w.realAddValOver K y ↔ w y ≤ 1 := by
  rw [← AddValuation.map_one (w.realAddValOver K),
    realAddValOver_le_realAddValOver_iff_of_pos w he, w.map_one]

/-- When `0 < w.ramificationIdx K`, `0 < w.realAddValOver K y` is equivalent to `w y < 1`. -/
theorem realAddValOver_pos_iff_of_pos (he : 0 < w.ramificationIdx K) {y : L} :
    0 < w.realAddValOver K y ↔ w y < 1 := by
  rw [← AddValuation.map_one (w.realAddValOver K),
    realAddValOver_lt_realAddValOver_iff_of_pos w he, w.map_one]

/-- When `0 < w.ramificationIdx K`, `w.realAddValOver K y = 0` is equivalent to `w y = 1`. -/
theorem realAddValOver_eq_zero_iff_of_pos (he : 0 < w.ramificationIdx K) {y : L} :
    w.realAddValOver K y = 0 ↔ w y = 1 := by
  rw [realAddValOver_eq_map_realAddVal, ← realAddVal_eq_zero_iff]
  cases w.realAddVal y <;> simp [← WithTop.coe_zero, he.ne']

/-- Every uniformizer of `w` has `w.realAddValOver K` equal to `(w.ramificationIdx K)⁻¹`. -/
theorem IsUniformizer.realAddValOver_eq_inv_ramificationIdx
    {w : Valuation L ΓL} [w.IsRankOneDiscrete] {π : L} (hπ : w.IsUniformizer π) :
    w.realAddValOver K π = (((w.ramificationIdx K : ℝ)⁻¹ : ℝ) : WithTop ℝ) := by
  simp [realAddValOver_apply, hπ.intAddVal_eq_one, one_div]

/-- **Equivalent discrete valuations on `L` have the same `realAddValOver` over `K`.** -/
theorem IsEquiv.realAddValOver_eq {w₁ : Valuation L ΓL} {w₂ : Valuation L ΓL'}
    [w₁.IsRankOneDiscrete] [w₂.IsRankOneDiscrete] (h : w₁.IsEquiv w₂) :
    w₁.realAddValOver K = w₂.realAddValOver K := by
  ext y
  rw [realAddValOver_apply, realAddValOver_apply, h.intAddVal_eq, h.ramificationIdx_eq]

/-- **Restriction property of `realAddValOver`.** When `w` extends `v`, `w.realAddValOver K`
restricts on `K` to `v.realAddVal`. -/
theorem realAddValOver_algebraMap (v : Valuation K ΓK) [v.IsRankOneDiscrete]
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] [v.HasExtension w] (x : K) :
    w.realAddValOver K (algebraMap K L x) = v.realAddVal x := by
  have he := HasExtension.ramificationIdx_pos v w
  exact nsmul_right_injective he.ne'
    ((w.ramificationIdx_nsmul_realAddValOver_of_pos he _).trans (realAddVal_algebraMap v w x))

end Ring

section DivisionRing

variable {K L ΓL : Type*} [CommRing K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓL]
  (w : Valuation L ΓL) [w.IsRankOneDiscrete]

/-- On a division ring `L`, `w.realAddValOver K y` equals
`(ord w.discreteNormalization y : ℝ) / w.ramificationIdx K` for every nonzero `y`. -/
theorem realAddValOver_of_ne_zero {y : L} (hy : y ≠ 0) :
    w.realAddValOver K y =
      (((ord w.discreteNormalization y : ℝ) / (w.ramificationIdx K : ℝ)) : WithTop ℝ) :=
  w.realAddValOver_of_map_ne_zero (w.ne_zero_iff.mpr hy)

/-- Every nonzero element of `L` has `w.realAddValOver K` of the form `n / w.ramificationIdx K` for
an integer `n`. -/
theorem exists_div_ramificationIdx_realAddValOver {y : L} (hy : y ≠ 0) :
    ∃ n : ℤ, w.realAddValOver K y = ((n / (w.ramificationIdx K : ℝ) : ℝ) : WithTop ℝ) :=
  ⟨ord w.discreteNormalization y, w.realAddValOver_of_ne_zero hy⟩

/-- **Exact rational range of `w.realAddValOver K`.** When `0 < w.ramificationIdx K`, a rational
number `q` is attained by `w.realAddValOver K` on `L` if and only if `q.den ∣ w.ramificationIdx K`.
-/
theorem exists_realAddValOver_eq_ratCast_iff_of_pos (he : 0 < w.ramificationIdx K) (q : ℚ) :
    (∃ y : L, w.realAddValOver K y = ((q : ℝ) : WithTop ℝ)) ↔ q.den ∣ w.ramificationIdx K := by
  refine ⟨fun ⟨_, hy⟩ ↦ AddValuation.den_dvd_of_map_eq_ratCast
    (fun _ hy0 ↦ w.exists_div_ramificationIdx_realAddValOver hy0) hy, fun hdvd ↦ ?_⟩
  obtain ⟨n, hn⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div he.ne').mp hdvd
  obtain ⟨y, hy⟩ := w.intAddVal_surjective (n : WithTop ℤ)
  refine ⟨y, ?_⟩
  have hq : (q : ℝ) = (n : ℝ) / (w.ramificationIdx K : ℝ) := by exact_mod_cast hn
  rw [realAddValOver_apply, hy, WithTop.map_coe, hq]

end DivisionRing

section FieldBase

variable {K L ΓL : Type*} [Field K] [DivisionRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓL]

/-- For a finite division-ring extension `L / K` over a field `K` and a rank-one discrete
valuation `w` on `L`, if `w.realAddValOver K α = q` for `q : ℚ`, then
`q.den ≤ Module.finrank K L`. -/
theorem den_le_finrank_of_realAddValOver_eq_ratCast [Module.Finite K L]
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] {α : L} {q : ℚ}
    (hα : w.realAddValOver K α = ((q : ℝ) : WithTop ℝ)) :
    q.den ≤ Module.finrank K L :=
  w.le_finrank_of_dvd_ramificationIdx <|
    AddValuation.den_dvd_of_map_eq_ratCast
      (fun _ hy ↦ w.exists_div_ramificationIdx_realAddValOver hy) hα

/-- **Criterion for total ramification from a rational value.** In a finite extension `L / K`, if an
element `α : L` has rational base-normalized valuation `q` with `Module.finrank K L ≤ q.den`, then
`w.ramificationIdx K = Module.finrank K L`. -/
theorem ramificationIdx_eq_finrank_of_realAddValOver_eq_ratCast [Module.Finite K L]
    (w : Valuation L ΓL) [w.IsRankOneDiscrete] {α : L} {q : ℚ}
    (hα : w.realAddValOver K α = ((q : ℝ) : WithTop ℝ)) (hdeg : Module.finrank K L ≤ q.den) :
    w.ramificationIdx K = Module.finrank K L :=
  w.ramificationIdx_eq_finrank_of_dvd
    (AddValuation.den_dvd_of_map_eq_ratCast
      (fun _ hy ↦ w.exists_div_ramificationIdx_realAddValOver hy) hα) hdeg

end FieldBase

end RealAddValOver

section NormalizedExtension

open IsLocalRing IsDedekindDomain

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
  [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]

section Extension

variable (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E]

/-- For a surjective `ℤᵐ⁰`-valued valuation `v` of `F` with henselian valuation ring, the
integral closure of the valuation ring of `v` in a finite extension `E` is a discrete valuation
ring. This is not an instance, because it depends on the surjectivity hypothesis `hv`. -/
theorem isDiscreteValuationRing_integralClosure (hv : Function.Surjective v) :
    IsDiscreteValuationRing (integralClosure v.valuationSubring E) :=
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  TauCeti.integralClosure.isDiscreteValuationRing v.valuationSubring F E

/-- The **normalized extension** of a surjective `ℤᵐ⁰`-valued valuation `v` of `F`, whose
valuation ring is henselian, to a finite extension `E` of `F`: the unique surjective
`ℤᵐ⁰`-valued valuation of `E` that is at most `1` on the valuation ring of `v`
(`Valuation.eq_normalizedExtension_of_forall_le_one`). It is the adic valuation of the integral
closure of the valuation ring of `v` in `E`, which is a discrete valuation ring. -/
noncomputable def normalizedExtension (hv : Function.Surjective v) : Valuation E ℤᵐ⁰ :=
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  (IsDiscreteValuationRing.maximalIdeal (integralClosure v.valuationSubring E)).valuation E

variable (hv : Function.Surjective v)

/-- The normalized extension is the adic valuation of the maximal ideal of the integral closure of
the valuation ring of `v` in `E`. -/
theorem normalizedExtension_def [IsDiscreteValuationRing (integralClosure v.valuationSubring E)]
    [IsFractionRing (integralClosure v.valuationSubring E) E] :
    v.normalizedExtension E hv =
      (IsDiscreteValuationRing.maximalIdeal (integralClosure v.valuationSubring E)).valuation E :=
  (rfl)

/-- The normalized extension is surjective onto `ℤᵐ⁰`. -/
theorem normalizedExtension_surjective : Function.Surjective (v.normalizedExtension E hv) := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  rw [normalizedExtension_def]
  exact HeightOneSpectrum.valuation_surjective E _

/-- The normalized extension is rank-one discrete. -/
instance isRankOneDiscrete_normalizedExtension :
    (v.normalizedExtension E hv).IsRankOneDiscrete :=
  .of_surjective (normalizedExtension_surjective v E hv)

/-- **The valuation ring of the normalized extension is the integral closure** of the valuation
ring of `v` in `E`. -/
theorem normalizedExtension_le_one_iff {x : E} :
    v.normalizedExtension E hv x ≤ 1 ↔ IsIntegral v.valuationSubring x := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  rw [normalizedExtension_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact y.property
  · exact HeightOneSpectrum.valuation_le_one _ (⟨x, h⟩ : integralClosure v.valuationSubring E)

/-- The valuation subring of the normalized extension is the integral closure of the valuation
ring of `v` in `E`. -/
theorem valuationSubring_normalizedExtension :
    (v.normalizedExtension E hv).valuationSubring.toSubring =
      (integralClosure v.valuationSubring E).toSubring := by
  ext x
  exact normalizedExtension_le_one_iff v E hv

/-- **The restriction of the normalized extension to `F` is equivalent to `v`.** -/
theorem isEquiv_comap_normalizedExtension :
    ((v.normalizedExtension E hv).comap (algebraMap F E)).IsEquiv v :=
  isEquiv_iff_val_le_one.mpr fun {a} ↦ by
    rw [comap_apply, normalizedExtension_le_one_iff, isIntegral_algebraMap_iff_le_one]

/-- The normalized extension extends `v` in the sense of `Valuation.HasExtension`. -/
instance hasExtension_normalizedExtension : v.HasExtension (v.normalizedExtension E hv) :=
  ⟨(isEquiv_comap_normalizedExtension v E hv).symm⟩

/-- **On `F`, the order function of the normalized extension is the ramification index times
that of `v`.** The ramification index is positive by
`Valuation.ramificationIdx_normalizedExtension_pos`. -/
theorem ord_normalizedExtension_algebraMap (a : F) :
    ord (v.normalizedExtension E hv) (algebraMap F E a) =
      (v.normalizedExtension E hv).ramificationIdx F * ord v a := by
  have := IsRankOneDiscrete.of_surjective hv
  simpa [discreteNormalization_eq_self_of_surjective hv,
    discreteNormalization_eq_self_of_surjective (normalizedExtension_surjective v E hv)] using
    ord_discreteNormalization_algebraMap v (v.normalizedExtension E hv) a

/-- **The ramification index of the normalized extension is positive.** -/
theorem ramificationIdx_normalizedExtension_pos :
    0 < (v.normalizedExtension E hv).ramificationIdx F :=
  (v.normalizedExtension E hv).ramificationIdx_pos (K := F)

/-- **Uniqueness of the normalized extension.** A surjective `ℤᵐ⁰`-valued valuation of `E` that is
at most `1` on the valuation ring of `v` is the normalized extension. -/
theorem eq_normalizedExtension_of_forall_le_one {w : Valuation E ℤᵐ⁰}
    (hw : Function.Surjective w) (h : ∀ a : F, v a ≤ 1 → w (algebraMap F E a) ≤ 1) :
    w = v.normalizedExtension E hv := by
  have := isDiscreteValuationRing_integralClosure v E hv
  have := integralClosure.isFractionRing_of_finite_extension (A := v.valuationSubring) F E
  have := isNontrivial_of_surjective hw
  -- The ring of integers of `w` is integrally closed in `E` and contains the valuation ring of
  -- `v`, so it contains the integral closure `S` of the latter.
  have hS : ∀ s : integralClosure v.valuationSubring E,
      w (algebraMap (integralClosure v.valuationSubring E) E s) ≤ 1 := fun s ↦
    (Subring.integralClosure_le_iff (R := v.valuationSubring) (T := w.integer).mpr
      fun r ↦ h r r.property) s.property
  -- So `w` is the adic valuation of a height one prime of the discrete valuation ring `S`, and the
  -- maximal ideal is the only one.
  rw [normalizedExtension_def, ← HeightOneSpectrum.eq_maximalIdeal (heightOneSpectrum _ w hS),
    valuation_heightOneSpectrum hw hS]

/-- **Uniqueness of the normalized extension.** A surjective `ℤᵐ⁰`-valued valuation of `E` whose
restriction to `F` is equivalent to `v` is the normalized extension. -/
theorem eq_normalizedExtension_of_isEquiv {w : Valuation E ℤᵐ⁰} (hw : Function.Surjective w)
    (h : (w.comap (algebraMap F E)).IsEquiv v) : w = v.normalizedExtension E hv :=
  eq_normalizedExtension_of_forall_le_one v E hv hw fun _ ha ↦ h.le_one_iff_le_one.mpr ha

end Extension

/-- **The normalized extension of `v` to `F` itself is `v`.** -/
@[simp]
theorem normalizedExtension_self (hv : Function.Surjective v) : v.normalizedExtension F hv = v :=
  (eq_normalizedExtension_of_forall_le_one v F hv hv fun _ ha ↦ by
    rwa [Algebra.algebraMap_self, RingHom.id_apply]).symm

section Tower

variable (K E : Type*) [Field K] [Field E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional F E]
  (hv : Function.Surjective v)

/-- **Normalized extensions in a tower.** For finite extensions `F ⊆ K ⊆ E`, the restriction to
`K` of the normalized extension of `v` to `E` is equivalent to the normalized extension of `v` to
`K`. -/
theorem isEquiv_comap_normalizedExtension_of_isScalarTower :
    ((v.normalizedExtension E hv).comap (algebraMap K E)).IsEquiv (v.normalizedExtension K hv) :=
  isEquiv_iff_val_le_one.mpr fun {x} ↦ by
    rw [comap_apply, normalizedExtension_le_one_iff, normalizedExtension_le_one_iff,
      isIntegral_algebraMap_iff]

/-- In a tower `F ⊆ K ⊆ E` of finite extensions, the normalized extension to `E` extends the
normalized extension to `K` in the sense of `Valuation.HasExtension`. -/
instance hasExtension_normalizedExtension_of_isScalarTower :
    (v.normalizedExtension K hv).HasExtension (v.normalizedExtension E hv) :=
  ⟨(isEquiv_comap_normalizedExtension_of_isScalarTower v K E hv).symm⟩

/-- **Ramification indices multiply in a tower** `F ⊆ K ⊆ E` of finite extensions. -/
theorem ramificationIdx_normalizedExtension_eq_mul :
    (v.normalizedExtension E hv).ramificationIdx F =
      (v.normalizedExtension K hv).ramificationIdx F *
        (v.normalizedExtension E hv).ramificationIdx K :=
  ramificationIdx_tower F (v.normalizedExtension K hv) (v.normalizedExtension E hv)

end Tower

end NormalizedExtension

end Valuation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.RingTheory.HahnSeries.Multiplication
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.HasseDeriv
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Algebra.Lie.TransferInstance

/-!
# Differentiation of Laurent series

This file bundles the coefficientwise formal derivative `D` of Laurent series as a derivation over
any commutative ring, using the Leibniz rule from `LaurentSeries.HasseDeriv`. The bundle allows the
universal property of Kähler differentials to compare it with differentiation of algebraic
functions in a local parameter. Laurent derivations carry the commutator Lie algebra structure
over the coefficient ring, with `[aD, bD] = (a Db - b Da)D` over any commutative ring.

It then records how `D` interacts with the order `ord = HahnSeries.orderTop` and with the
valuation topology of `K⸨X⸩`. The coefficient of `Xⁿ⁻¹` in `D f` is `n` times the coefficient of
`Xⁿ` in `f`, so `D` lowers the order by at most one. The order drops by exactly one when the
leading exponent `r` times the leading coefficient is nonzero, for instance over a field in which
`r` is nonzero. In general the order of `D f` is one less than the first exponent `n` with
`n • f.coeff n ≠ 0`, and `D f = 0` when there is no such exponent. Without additive torsion, as
in characteristic zero, the kernel of `D` is the constants. Over a field, `D` satisfies the
inverse and quotient rules, and it maps the neighbourhood `{f | v f ≤ exp (-m)}` of zero into
`{f | v f ≤ exp (-(m - 1))}`, so it is continuous for the valuation topology.

The underlying linear map is Mathlib's `LaurentSeries.derivative`; no new differentiation
operation is introduced.

## Main results

* `TauCeti.laurentSeriesDerivation` and `TauCeti.laurentSeriesAlgebraDerivation`: `D` as a
  derivation for the coefficientwise and `Algebra.toModule` scalar actions.
* `TauCeti.relativeLaurentSeriesDerivation k R`: `D` as a `k`-derivation of `R⸨X⸩` for a
  `k`-algebra `R`, with the coefficientwise `k`-algebra structure; it commutes with coefficient
  maps (`TauCeti.relativeLaurentSeriesDerivation_mapAlgHom`) and extends the derivative of power
  series (`TauCeti.relativeLaurentSeriesDerivation_ofPowerSeriesAlg`).
* `Derivation.laurentSeries_module_eq_algebraModule`: agreement of the coefficientwise and
  `Algebra.toModule` scalar actions of `R` on `R⸨X⸩`.
* `Derivation.laurentSeriesLieRing` and `Derivation.laurentSeriesLieAlgebra`: the commutator
  Lie structures on Laurent derivations.
* `LaurentSeries.lie_smul_laurentSeriesDerivation`: the coefficient formula for the commutator.
* `LaurentSeries.weightDerivation_intCastAddHom`: the weight derivation of the integer cast is
  the Euler operator `X D`.
* `LaurentSeries.single_one_mul_derivative_eq_zsmul_iff`: without additive torsion, `X D f = n f`
  exactly when `f` is a multiple of `Xⁿ`.
* `LaurentSeries.coeff_neg_one_single_neg_mul_derivative`: `n` times the coefficient of `Xⁿ` in
  `f` is the residue of `X⁻ⁿ D f`.
* `LaurentSeries.coeff_neg_one_eq_of_eq_add_derivative`: Laurent series which differ by a
  derivative have the same residue.
* `LaurentSeries.coeff_iterate_derivative_mul_single`: the coefficients of `Dⁱ (b v X ^ a)`.
* `LaurentSeries.coeff_derivative_order_sub_one`: the coefficient of `X ^ (r - 1)` in `D f` is
  `r` times the leading coefficient of `f`, where `r = f.order`.
* `LaurentSeries.orderTop_le_orderTop_derivative_add_one`: `ord f ≤ ord (D f) + 1`.
* `LaurentSeries.coeff_neg_one_of_mul_eq_derivative`: if `f g = D f` with `f` nonzero, over a ring
  without zero divisors, then the residue of `g` is the order of `f`.
* `LaurentSeries.zero_le_orderTop_derivative`: `D` maps power series to power series.
* `LaurentSeries.zero_le_orderTop_mul_derivative`: if `f` and `g` are power series, so is `f D g`.
* `LaurentSeries.orderTop_derivative_eq_sub_one`: the order of `D f` is one less than the first
  exponent whose coefficient survives differentiation.
* `LaurentSeries.orderTop_derivative_eq_order_sub_one_of_cast_ne_zero`: if the order `r` of
  `f` is nonzero in a ring without zero divisors, then `ord (D f) = r - 1`.
* `LaurentSeries.derivative_eq_zero_iff_exists_C`: without additive torsion the kernel of `D`
  consists of the constants.
* `LaurentSeries.derivative_map_addMonoidHom`: differentiation commutes with applying an additive
  map to the coefficients.
* `LaurentSeries.derivative_mapRingHom`: differentiation commutes with coefficient extension along
  a ring homomorphism.
* `LaurentSeries.derivative_inv` and `LaurentSeries.derivative_div`: the inverse and quotient
  rules over a field.
* `LaurentSeries.continuous_derivative`: `D` is continuous for the valuation topology.
* `LaurentSeries.derivative_expand`: the chain rule for Laurent expansion `X ↦ X ^ d`.
* `LaurentSeries.ratHahnSeriesDerivation_ramifiedEmbedding`: **the chain rule on ramified
  levels**. Under the level-`n` embedding `u ↦ t ^ (1 / n)` into rational-exponent Hahn series,
  the derivative `d/dt` is `(1 / n) u ^ (1 - n) D`.
-/

public section

open HahnSeries Filter Topology
open scoped LaurentSeries

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- Formal Laurent differentiation as a derivation. Its linear map is the existing
coefficientwise derivative. -/
noncomputable def laurentSeriesDerivation :
    Derivation R (LaurentSeries R) (LaurentSeries R) where
  toFun f := _root_.LaurentSeries.derivative R f
  map_add' f g := (_root_.LaurentSeries.derivative R).map_add f g
  map_smul' c f := by
    -- The source uses the algebra action; Mathlib's derivative uses the coefficientwise action.
    rw [Algebra.smul_def, laurentSeries_algebraMap_mul_eq_smul]
    exact map_smul (_root_.LaurentSeries.derivative R) c f
  map_one_eq_zero' := by
    ext n
    suffices n + 1 = 0 → (n : R) + 1 = 0 by
      simpa [_root_.LaurentSeries.derivative_apply, coeff_one]
    intro h
    simpa using congrArg (fun i : ℤ ↦ (i : R)) h
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [_root_.LaurentSeries.derivative_mul]
    ring

/-- The bundled Laurent derivation evaluates as the coefficientwise derivative. -/
@[simp]
theorem laurentSeriesDerivation_apply (f : LaurentSeries R) :
    laurentSeriesDerivation R f = _root_.LaurentSeries.derivative R f := (rfl)

end TauCeti

namespace Derivation

/-- The coefficientwise `R`-module structure on `R⸨X⸩` coincides with `Algebra.toModule`. -/
theorem laurentSeries_module_eq_algebraModule {R : Type*} [CommRing R] :
    (inferInstance : Module R R⸨X⸩) = (inferInstance : Algebra R R⸨X⸩).toModule :=
  Module.ext <| funext fun r ↦ funext fun f ↦
    (TauCeti.laurentSeries_algebraMap_mul_eq_smul r f).symm

end Derivation

namespace TauCeti

/-- `TauCeti.laurentSeriesDerivation` transported along
`Derivation.laurentSeries_module_eq_algebraModule` to the `Algebra.toModule` scalar action on
`R⸨X⸩`, for APIs (such as `Derivation.liftOfRightInverse`, `Derivation.map_trace`, and
`Derivation.leibniz_norm`) that synthesize `Algebra.toModule` on the target. -/
noncomputable def laurentSeriesAlgebraDerivation (R : Type*) [CommRing R] :
    @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule :=
  Derivation.laurentSeries_module_eq_algebraModule (R := R) ▸ laurentSeriesDerivation R

/-- `TauCeti.laurentSeriesAlgebraDerivation` has the same underlying function as
`TauCeti.laurentSeriesDerivation`. -/
@[simp]
theorem coe_laurentSeriesAlgebraDerivation {R : Type*} [CommRing R] :
    ⇑(laurentSeriesAlgebraDerivation R) = ⇑(laurentSeriesDerivation R) := by
  have aux (m : Module R R⸨X⸩) (h : m = Algebra.toModule)
      (δ : @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m) :
      ⇑(h ▸ δ : @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ Algebra.toModule) = ⇑δ := by
    cases h
    rfl
  exact aux _ (Derivation.laurentSeries_module_eq_algebraModule (R := R))
    (laurentSeriesDerivation R)

/-- The `Algebra.toModule`-typed Laurent derivation evaluates as the coefficientwise derivative. -/
theorem laurentSeriesAlgebraDerivation_apply {R : Type*} [CommRing R] (f : R⸨X⸩) :
    laurentSeriesAlgebraDerivation R f = _root_.LaurentSeries.derivative R f := by
  simp

end TauCeti

namespace Derivation

variable {R : Type*} [CommRing R]

/-- The commutator Lie ring on Laurent derivations with their coefficientwise codomain scalars.
The native derivation Lie ring uses the algebra-induced codomain module; these scalar actions
agree. Additive transport keeps the existing additive group on derivations. -/
noncomputable instance laurentSeriesLieRing : LieRing (Derivation R R⸨X⸩ R⸨X⸩) :=
  (@AddEquiv.cast _ (fun m : Module R R⸨X⸩ ↦ @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m)
    (fun m ↦ @Derivation.instAdd R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m)
    (inferInstance : Module R R⸨X⸩) (inferInstance : Algebra R R⸨X⸩).toModule
    (by exact laurentSeries_module_eq_algebraModule)).lieRing

/-- Evaluation of the commutator through the coefficientwise Laurent scalar presentation. -/
theorem laurentSeries_commutator_apply (δ ε : Derivation R R⸨X⸩ R⸨X⸩) (f : R⸨X⸩) :
    ⁅δ, ε⁆ f = δ (ε f) - ε (δ f) := by
  have aux (m : Module R R⸨X⸩) (h : m = (inferInstance : Algebra R R⸨X⸩).toModule)
      (δ ε : @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m) :
      @Bracket.bracket _ _
        (@AddEquiv.cast _
          (fun m : Module R R⸨X⸩ ↦ @Derivation R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m)
          (fun m ↦ @Derivation.instAdd R R⸨X⸩ R⸨X⸩ _ _ _ _ _ m)
          m (inferInstance : Algebra R R⸨X⸩).toModule h).lieRing.toBracket δ ε f =
        δ (ε f) - ε (δ f) := by
    cases h
    rfl
  exact aux _ laurentSeries_module_eq_algebraModule δ ε

/-- Laurent derivations form a Lie algebra over the coefficient ring, retaining the existing
coefficientwise scalar action on derivations. -/
noncomputable instance laurentSeriesLieAlgebra : LieAlgebra R (Derivation R R⸨X⸩ R⸨X⸩) where
  __ := (inferInstance : Module R (Derivation R R⸨X⸩ R⸨X⸩))
  lie_smul r δ ε := by
    ext1 f
    simp only [laurentSeries_commutator_apply, _root_.smul_apply,
      smul_sub]
    congr 1
    -- The input action on a derivation is algebra-induced; its output action is coefficientwise.
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, ← Algebra.smul_def, δ.map_smul]

end Derivation

namespace LaurentSeries

/-- The commutator of Laurent vector fields has coefficient `a D b - b D a`.
This formula uses no characteristic assumption. -/
theorem lie_smul_laurentSeriesDerivation {R : Type*} [CommRing R] (a b : R⸨X⸩) :
    ⁅a • TauCeti.laurentSeriesDerivation R, b • TauCeti.laurentSeriesDerivation R⁆ =
      (a * TauCeti.laurentSeriesDerivation R b - b * TauCeti.laurentSeriesDerivation R a) •
        TauCeti.laurentSeriesDerivation R := by
  ext1 f
  simp only [Derivation.laurentSeries_commutator_apply, _root_.smul_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

section Module

variable {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]

/-- The coefficient of `Xⁿ` in `f'` is `n + 1` times the coefficient of `Xⁿ⁺¹` in `f`. -/
theorem coeff_derivative (f : LaurentSeries V) (n : ℤ) :
    (derivative R f).coeff n = (n + 1) • f.coeff (n + 1) := by
  simp

/-- The coefficient of `Xⁿ⁻¹` in `f'` is `n` times the coefficient of `Xⁿ` in `f`. -/
theorem coeff_derivative_sub_one (f : LaurentSeries V) (n : ℤ) :
    (derivative R f).coeff (n - 1) = n • f.coeff n := by
  simp

/-- The residue of a formal derivative is zero, including for module-valued coefficients. -/
theorem coeff_neg_one_derivative (f : LaurentSeries V) :
    (derivative R f).coeff (-1) = 0 := by
  simp

/-- Laurent series which differ by a derivative have the same residue. -/
theorem coeff_neg_one_eq_of_eq_add_derivative {f g h : LaurentSeries V}
    (hfg : f = g + derivative R h) : f.coeff (-1) = g.coeff (-1) := by
  rw [hfg, coeff_add, coeff_neg_one_derivative, add_zero]

/-- The coefficient of `X ^ (r - 1)` in `f'`, where `r` is the order of `f`, is `r` times the
leading coefficient of `f`. -/
theorem coeff_derivative_order_sub_one (f : LaurentSeries V) :
    (derivative R f).coeff (f.order - 1) = f.order • f.leadingCoeff := by
  rw [coeff_derivative_sub_one, leadingCoeff_eq]

/-- **Differentiation lowers the order by at most one**: `ord f ≤ ord f' + 1`. -/
theorem orderTop_le_orderTop_derivative_add_one (f : LaurentSeries V) :
    f.orderTop ≤ (derivative R f).orderTop + 1 := by
  obtain h | h := eq_or_ne (derivative R f) 0
  · simp [h]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr h)
  have hc := coeff_orderTop_ne hk.symm
  rw [coeff_derivative] at hc
  rw [← hk, ← WithTop.coe_one, ← WithTop.coe_add]
  exact orderTop_le_of_coeff_ne_zero (right_ne_zero_of_smul hc)

/-- **Differentiation preserves power series**: if `f` has no negative powers of `X`, neither has
`f'`. -/
theorem zero_le_orderTop_derivative {f : LaurentSeries V} (hf : 0 ≤ f.orderTop) :
    0 ≤ (derivative R f).orderTop := by
  refine le_orderTop_iff_forall.2 fun n hn ↦ ?_
  have hn : n < 0 := by exact_mod_cast hn
  rw [coeff_derivative]
  obtain hn' | hn' := lt_or_eq_of_le (show n + 1 ≤ 0 by lia)
  · rw [coeff_eq_zero_of_lt_orderTop (hf.trans_lt' (by exact_mod_cast hn')), smul_zero]
  · rw [hn', zero_smul]

/-- If `n` is the first exponent with `n • f.coeff n ≠ 0`, then `f'` has order `n - 1`. -/
theorem orderTop_derivative_eq_sub_one {f : LaurentSeries V} {n : ℤ} (hn : n • f.coeff n ≠ 0)
    (hlt : ∀ m < n, m • f.coeff m = 0) :
    (derivative R f).orderTop = (n - 1 : ℤ) := by
  refine orderTop_eq_of_le (by rwa [mem_support, coeff_derivative_sub_one]) fun m hm ↦ ?_
  by_contra! h
  rw [mem_support, ← add_sub_cancel_right m 1, coeff_derivative_sub_one] at hm
  exact hm (hlt _ (by omega))

/-- If the order `r` of `f` times its leading coefficient is nonzero, then `f'` has order
`r - 1`. -/
theorem orderTop_derivative_eq_order_sub_one {f : LaurentSeries V}
    (h : f.order • f.leadingCoeff ≠ 0) :
    (derivative R f).orderTop = (f.order - 1 : ℤ) := by
  rw [leadingCoeff_eq] at h
  exact orderTop_derivative_eq_sub_one h fun m hm ↦ by rw [coeff_eq_zero_of_lt_order hm, smul_zero]

/-- A Laurent series has derivative zero exactly when `n • f.coeff n = 0` for every exponent
`n`. -/
theorem derivative_eq_zero_iff {f : LaurentSeries V} :
    derivative R f = 0 ↔ ∀ n : ℤ, n • f.coeff n = 0 := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← coeff_derivative_sub_one (R := R), h, coeff_zero]
  · ext n
    rw [coeff_derivative, h, coeff_zero]

/-- Without additive torsion, a Laurent series has derivative zero exactly when it is
constant. -/
theorem derivative_eq_zero_iff_eq_single [IsAddTorsionFree V] {f : LaurentSeries V} :
    derivative R f = 0 ↔ f = single 0 (f.coeff 0) := by
  rw [derivative_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · ext n
    by_cases hn : n = 0
    · simp [hn]
    · simpa [coeff_single_of_ne hn, hn] using h n
  · rw [h]
    by_cases hn : n = 0 <;> simp [hn]

end Module

/-- The coefficient of `Xⁿ` in the `i`-th derivative of `b v X^a` is `(n + 1) ⋯ (n + i)` times the
coefficient of `X^(n + i - a)` in `b`, times `v`. -/
theorem coeff_iterate_derivative_mul_single {R : Type*} [Ring R] (b : R⸨X⸩) (i : ℕ) (a n : ℤ)
    (v : R) : ((derivative R)^[i] (b * single a v)).coeff n =
      b.coeff (n + i - a) * (ascPochhammer R i).eval ((n + 1 : ℤ) : R) * v := by
  have h : (ascPochhammer R i).eval ((n + 1 : ℤ) : R) = ((ascPochhammer ℤ i).eval (n + 1) : ℤ) := by
    rw [← ascPochhammer_map (Int.castRingHom R), Polynomial.eval_intCast_map]
    simp
  rw [derivative_iterate_coeff, ← Polynomial.eval_eq_smeval, descPochhammer_eval_eq_ascPochhammer,
    add_sub_cancel_right, coeff_mul_single, h, ← Int.cast_comm, zsmul_eq_mul, mul_assoc]

/-- Over any ring, the derivative of `X ^ n` vanishes if and only if `n` vanishes in `R`. -/
theorem derivative_single_one_eq_zero_iff {R : Type*} [Ring R] {n : ℤ} :
    derivative R (single n (1 : R)) = 0 ↔ (n : R) = 0 := by
  simp

/-- When `(d : R) ≠ 0`, the derivative of `X ^ d` is nonzero. -/
theorem derivative_single_natCast_one_ne_zero {R : Type*} [Ring R] {d : ℕ} [NeZero (d : R)] :
    derivative R (single (d : ℤ) (1 : R)) ≠ 0 := by
  simpa [derivative_single_one_eq_zero_iff] using NeZero.ne (d : R)

/-- **Vector fields regular at the origin preserve power series**: if `f` and `g` have no
negative powers of `X`, neither has `f g'`. -/
theorem zero_le_orderTop_mul_derivative {R : Type*} [Ring R] {f g : R⸨X⸩} (hf : 0 ≤ f.orderTop)
    (hg : 0 ≤ g.orderTop) : 0 ≤ (f * derivative R g).orderTop :=
  (zero_add (0 : WithTop ℤ)).symm.le.trans
    ((add_le_add hf (zero_le_orderTop_derivative hg)).trans orderTop_add_le_mul)

/-- The Euler operator `X D` multiplies the coefficient of `Xⁿ` by `n`. -/
theorem coeff_single_one_mul_derivative {R : Type*} [Ring R] (f : R⸨X⸩) (n : ℤ) :
    (single (1 : ℤ) (1 : R) * derivative R f).coeff n = n • f.coeff n := by
  rw [coeff_single_mul, one_mul, coeff_derivative_sub_one]

/-- **The eigenvectors of the Euler operator.** Without additive torsion, `X D f = n f` exactly when
`f` is a multiple of `Xⁿ`. -/
theorem single_one_mul_derivative_eq_zsmul_iff {R : Type*} [Ring R] [IsAddTorsionFree R]
    {f : R⸨X⸩} {n : ℤ} :
    single (1 : ℤ) (1 : R) * derivative R f = n • f ↔ f = single n (f.coeff n) := by
  simp only [HahnSeries.ext_iff, funext_iff, coeff_single_one_mul_derivative, coeff_smul]
  refine forall_congr' fun l ↦ ?_
  obtain rfl | hl := eq_or_ne l n
  · simp
  · rw [coeff_single_of_ne hl, ← sub_eq_zero, ← sub_smul,
      IsAddTorsionFree.zsmul_eq_zero_iff_right (sub_ne_zero.2 hl)]

/-- `n` times the coefficient of `Xⁿ` in `f` is the residue, the coefficient of `X⁻¹`, of
`X⁻ⁿ D f`. -/
theorem coeff_neg_one_single_neg_mul_derivative {R : Type*} [Ring R] (f : R⸨X⸩) (n : ℤ) :
    (single (-n) (1 : R) * derivative R f).coeff (-1) = n • f.coeff n := by
  rw [coeff_single_mul, one_mul, show (-1 : ℤ) - -n = n - 1 by ring, coeff_derivative_sub_one]

/-- The weight derivation of the integer cast is the Euler operator `X D`. -/
theorem weightDerivation_intCastAddHom {R : Type*} [CommRing R] (f : R⸨X⸩) :
    weightDerivation (Int.castAddHom R) f = single (1 : ℤ) (1 : R) * derivative R f := by
  ext n
  rw [coeff_weightDerivation, coeff_single_one_mul_derivative, Int.coe_castAddHom, zsmul_eq_mul]

/-- If the order `r` of `f` is nonzero in a ring `R` without zero divisors, for instance a field
in which `r` is nonzero, then `f'` has order `r - 1`. Nonvanishing of `r` forces `f ≠ 0`, because
the zero series has order `0`. -/
theorem orderTop_derivative_eq_order_sub_one_of_cast_ne_zero {R : Type*} [Ring R]
    [NoZeroDivisors R] {f : R⸨X⸩} (h : (f.order : R) ≠ 0) :
    (derivative R f).orderTop = (f.order - 1 : ℤ) :=
  orderTop_derivative_eq_order_sub_one <| by
    rw [zsmul_eq_mul]
    refine mul_ne_zero h (leadingCoeff_ne_zero.mpr ?_)
    rintro rfl
    simp at h

/-- **The residue of a logarithmic derivative is the order.** If `f * g` is the derivative of a
nonzero Laurent series `f` over a ring without zero divisors, then the coefficient of `X⁻¹` in `g`
is the order of `f`. No inverse of `f` is needed. -/
theorem coeff_neg_one_of_mul_eq_derivative {R : Type*} [Ring R] [NoZeroDivisors R] {f g : R⸨X⸩}
    (hf : f ≠ 0) (h : f * g = derivative R f) : g.coeff (-1) = (f.order : R) := by
  -- Differentiation lowers the order by at most one, so `g` has order at least `-1`.
  have hg : -1 ≤ g.order := by
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    have hle := orderTop_le_orderTop_derivative_add_one (R := R) f
    rw [← h, HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hg] at hle
    norm_cast at hle
    omega
  -- Compare the coefficients of `X ^ (f.order - 1)`.
  have hc : (f * g).coeff (f.order + -1) = f.leadingCoeff * g.coeff (-1) := by
    rw [HahnSeries.leadingCoeff_eq]
    exact HahnSeries.coeff_mul_add_of_forall_le
      (fun _ hi ↦ HahnSeries.order_le_of_coeff_ne_zero hi)
      fun _ hj ↦ hg.trans (HahnSeries.order_le_of_coeff_ne_zero hj)
  rw [h, ← sub_eq_add_neg, coeff_derivative_order_sub_one, zsmul_eq_mul,
    (Int.cast_commute _ _).eq] at hc
  exact (mul_left_cancel₀ (HahnSeries.leadingCoeff_ne_zero.2 hf) hc).symm

/-- **The kernel of the derivative.** Over a ring without additive torsion, for instance a field
of characteristic zero, the Laurent series with derivative zero are exactly the constants. -/
theorem derivative_eq_zero_iff_exists_C {R : Type*} [Ring R] [IsAddTorsionFree R] {f : R⸨X⸩} :
    derivative R f = 0 ↔ ∃ c : R, C c = f := by
  rw [derivative_eq_zero_iff_eq_single]
  refine ⟨fun h ↦ ⟨_, by simpa only [C_apply] using h.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  simp

/-- **Coefficient maps commute with differentiation**: differentiation only multiplies
coefficients by integers, so applying an additive map `g : V → W` to the coefficients of `f'`
gives the derivative of the image of `f`, for any scalar rings of `V` and `W`. -/
theorem derivative_map_addMonoidHom {R S V W F : Type*} [Semiring R] [Semiring S]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W] [FunLike F V W]
    [AddMonoidHomClass F V W] (g : F) (f : LaurentSeries V) :
    derivative S (f.map g) = (derivative R f).map g := by
  ext n
  simp only [coeff_derivative, map_coeff, map_zsmul]

/-- **Coefficient extension commutes with differentiation**: for a ring homomorphism
`φ : R →+* S`, applying `φ` to the coefficients of `f'` gives the derivative of the image of `f`. -/
theorem derivative_mapRingHom {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (f : R⸨X⸩) :
    derivative S (mapRingHom φ f) = mapRingHom φ (derivative R f) := by
  simpa only [mapRingHom_apply] using derivative_map_addMonoidHom (R := R) φ f

/-- Coefficient extension along a ring homomorphism commutes with the derivation `d/dX` of Laurent
series. -/
theorem _root_.TauCeti.mapRingHom_laurentSeriesAlgebraDerivation {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (f : R⸨X⸩) :
    mapRingHom φ (TauCeti.laurentSeriesAlgebraDerivation R f) =
      TauCeti.laurentSeriesAlgebraDerivation S (mapRingHom φ f) := by
  rw [TauCeti.laurentSeriesAlgebraDerivation_apply, TauCeti.laurentSeriesAlgebraDerivation_apply,
    derivative_mapRingHom]

/-- The derivation `d/dX` of Laurent series extends that of power series. -/
theorem _root_.TauCeti.laurentSeriesAlgebraDerivation_ofPowerSeries {R : Type*} [CommRing R]
    (f : PowerSeries R) :
    TauCeti.laurentSeriesAlgebraDerivation R (ofPowerSeries ℤ R f) =
      ofPowerSeries ℤ R (PowerSeries.derivative f) := by
  rw [TauCeti.laurentSeriesAlgebraDerivation_apply, PowerSeries.coe_derivative]

section Ramified

/-- **Chain rule for Laurent expansion**: the derivative of `f (X ^ d)` is
`(Df)(X ^ d) * d X ^ (d - 1)`. -/
theorem derivative_expand {R : Type*} [CommRing R] (d : ℕ+) (f : R⸨X⸩) :
    derivative R (expand R d f) =
      expand R d (derivative R f) * derivative R (single (d : ℤ) 1) := by
  have hd : derivative R (single (d : ℤ) (1 : R)) = single ((d : ℤ) - 1) (d : R) := by
    rw [derivative_apply, hasseDeriv_single]
    simp
  ext n
  rw [hd, coeff_derivative, coeff_mul_single]
  by_cases h : (d : ℤ) ∣ n + 1
  · obtain ⟨k, hk⟩ := h
    have hk' : n - ((d : ℤ) - 1) = (d : ℤ) * (k - 1) := by linarith
    rw [hk, coeff_expand_mul, hk', coeff_expand_mul, coeff_derivative]
    simp only [sub_add_cancel, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · have h' : ¬ (d : ℤ) ∣ n - ((d : ℤ) - 1) := by
      intro ⟨k, hk⟩
      exact h ⟨k + 1, by linarith⟩
    rw [coeff_expand_of_not_dvd d f h, coeff_expand_of_not_dvd d _ h', smul_zero, zero_mul]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Chain rule on ramified levels**: under the level-`n` embedding `u ↦ t ^ (1 / n)`, the
derivative `d/dt` of rational-exponent Hahn series is `(1 / n) u ^ (1 - n) d/du`. -/
theorem ratHahnSeriesDerivation_ramifiedEmbedding (n : ℕ+) (f : R⸨X⸩) :
    TauCeti.ratHahnSeriesDerivation R (ramifiedEmbedding R n f) =
      ramifiedEmbedding R n (single (1 - n : ℤ) (algebraMap ℚ R (n : ℚ)⁻¹) * derivative R f) := by
  ext q
  rw [TauCeti.coeff_ratHahnSeriesDerivation]
  by_cases hq : q.den ∣ n
  · obtain ⟨k, rfl⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div n.ne_zero).mp hq
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hk : (k : ℚ) / n + 1 = ((k + n : ℤ) : ℚ) / n := by
      push_cast
      field_simp
    rw [hk, coeff_ramifiedEmbedding_intCast_div, coeff_ramifiedEmbedding_intCast_div,
      coeff_single_mul, coeff_derivative, show k - (1 - n) + 1 = k + n by ring, ← hk,
      Algebra.smul_def, zsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [show (k : ℚ) / n + 1 = (n : ℚ)⁻¹ * ((k + n : ℤ) : ℚ) by field_simp; push_cast; ring,
      map_mul, map_intCast]
  · rw [coeff_ramifiedEmbedding_of_not_den_dvd n _ hq, coeff_ramifiedEmbedding_of_not_den_dvd n,
      smul_zero]
    rwa [← Int.cast_one, Rat.add_intCast_den]

end Ramified

section Field

variable {K : Type*} [Field K]

/-- **The inverse rule**: `(f⁻¹)' = -(f⁻¹ ^ 2 * f')`. -/
theorem derivative_inv (f : K⸨X⸩) :
    derivative K f⁻¹ = -(f⁻¹ ^ 2 * derivative K f) := by
  simpa using (TauCeti.laurentSeriesDerivation K).leibniz_inv f

/-- **The quotient rule**: `(f / g)' = (f' * g - f * g') / g ^ 2`. -/
theorem derivative_div (f g : K⸨X⸩) :
    derivative K (f / g) = (derivative K f * g - f * derivative K g) / g ^ 2 := by
  have h := (TauCeti.laurentSeriesDerivation K).leibniz_div f g
  simp only [TauCeti.laurentSeriesDerivation_apply, smul_eq_mul] at h
  rw [h]
  ring

/-- If `f` vanishes to order at least `m`, then `f'` vanishes to order at least `m - 1`. -/
theorem valuation_derivative_le {m : ℤ} {f : K⸨X⸩} (hf : Valued.v f ≤ WithZero.exp (-m)) :
    Valued.v (derivative K f) ≤ WithZero.exp (-(m - 1)) := by
  rw [valuation_le_iff_coeff_lt_eq_zero] at hf ⊢
  intro n hn
  rw [coeff_derivative, hf _ (by omega), smul_zero]

/-- The derivative of Laurent series is continuous for the valuation topology. -/
theorem continuous_derivative : Continuous (derivative K : K⸨X⸩ → K⸨X⸩) := by
  refine continuous_of_continuousAt_zero (derivative K) ?_
  rw [ContinuousAt, map_zero]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨k, hk⟩ : ∃ k : ℤ, MonoidWithZeroHom.ValueGroup₀.embedding γ.val = WithZero.exp k :=
    ⟨_, (WithZero.exp_log (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)).symm⟩
  -- Series of valuation below `exp (k - 2)` have derivatives of valuation below `exp k`.
  have hU : {x : K⸨X⸩ | Valued.v x < Valued.v (single (2 - k) (1 : K))} ∈ 𝓝 0 :=
    Valued.mem_nhds_zero.mpr ⟨Units.mk0 (Valued.v.restrict (single (2 - k) (1 : K))) (by simp),
      fun _ hx ↦ Valued.v.restrict_lt_iff.mp hx⟩
  refine Filter.mem_map.mpr ?_
  filter_upwards [hU] with x hx
  rw [valuation_single_zpow] at hx
  apply hγ
  rw [Set.mem_ofPred_eq, Valued.v.restrict_lt_iff_lt_embedding]
  refine (valuation_derivative_le hx.le).trans_lt ?_
  rw [hk, WithZero.exp_lt_exp]
  omega

end Field

end LaurentSeries

namespace TauCeti

section Relative

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k R : Type*) [CommRing k] [CommRing R] [Algebra k R]

/-- **The relative derivative** `d/dt` of Laurent series over a `k`-algebra `R`, as a
`k`-derivation of `R⸨X⸩` with its coefficientwise `k`-algebra structure `HahnSeries.instAlgebra`.
It is `R`-linear, so it kills the coefficients `R`. -/
noncomputable def relativeLaurentSeriesDerivation : Derivation k R⸨X⸩ R⸨X⸩ where
  toLinearMap := (_root_.LaurentSeries.derivative R).restrictScalars k
  -- `laurentSeriesDerivation R` uses the default `R`-algebra structure on `R⸨X⸩`, not the local
  -- coefficientwise one, so its `Algebra` argument is left to unification.
  map_one_eq_zero' := @Derivation.map_one_eq_zero _ _ _ _ _ _ (_) _ _ (laurentSeriesDerivation R)
  leibniz' := @Derivation.leibniz _ _ _ _ _ _ (_) _ _ (laurentSeriesDerivation R)

/-- The relative derivative is the coefficientwise derivative. -/
@[simp]
theorem relativeLaurentSeriesDerivation_apply (f : R⸨X⸩) :
    relativeLaurentSeriesDerivation k R f = _root_.LaurentSeries.derivative R f :=
  (rfl)

variable {k R} in
/-- **Coefficient maps commute with the relative derivative**: for a `k`-algebra map
`φ : R → S`, applying `φ` to the coefficients of `f'` gives the derivative of the image of `f`. -/
theorem relativeLaurentSeriesDerivation_mapAlgHom {S : Type*} [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (f : R⸨X⸩) :
    relativeLaurentSeriesDerivation k S (HahnSeries.mapAlgHom φ f) =
      HahnSeries.mapAlgHom φ (relativeLaurentSeriesDerivation k R f) := by
  simpa only [relativeLaurentSeriesDerivation_apply, HahnSeries.mapAlgHom_apply] using
    _root_.LaurentSeries.derivative_map_addMonoidHom (R := R) (S := S) φ f

/-- **The relative derivative extends the derivative of power series**: it commutes with the
inclusion `R⟦X⟧ → R⸨X⸩`. -/
theorem relativeLaurentSeriesDerivation_ofPowerSeriesAlg (f : PowerSeries R) :
    relativeLaurentSeriesDerivation k R (HahnSeries.ofPowerSeriesAlg ℤ k f) =
      HahnSeries.ofPowerSeriesAlg ℤ k (PowerSeries.derivative f) := by
  rw [relativeLaurentSeriesDerivation_apply, HahnSeries.coe_ofPowerSeriesAlg]
  exact (PowerSeries.coe_derivative f).symm

end Relative

end TauCeti

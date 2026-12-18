/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.Algebra.Module.Torsion.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.Quotient.SpanSingleton

/-!
# Regular elements of algebras integral over a central domain

Let `A` be an algebra, not necessarily commutative, over a commutative ring `D`; so `D` acts
centrally on `A`. This file characterises the left and right regular elements of `A` that are
integral over `D`, and relates them to the units of the generic fibre `K ⊗[D] A`, where `K` is the
fraction field of `D`.

If an integral element `x` is left or right regular, then it divides a nonzero element of `D` on
both sides: there are `c ≠ 0` in `D` and `a ∈ A` commuting with `x` such that
`a * x = x * a = c`. Indeed, a monic equation of `x` can be written `x ^ k * g(x) = 0` with
`g(0) ≠ 0`; cancelling `x ^ k` gives `g(x) = 0`, which says `c = g(0)` is a multiple of `x` by a
polynomial in `x`. When `D` is a domain and `A` is torsion-free over `D`, the converse holds, so
for an integral element left and right regularity are equivalent
(`IsIntegral.isLeftRegular_iff_isRightRegular`). Equivalently, the cyclic left module `A ⧸ A x`,
or the cyclic right module `A ⧸ x A`, is a torsion `D`-module
(`IsIntegral.isLeftRegular_iff_isTorsion_quotient`,
`IsIntegral.isRightRegular_iff_isTorsion_quotient`).

Over the fraction field `K` of `D`, the algebra `A` embeds in `V = K ⊗[D] A`
(`Module.IsTorsionFree.mk_one_injective_of_isFractionRing`), and an integral element of `A`
becomes a unit of `V` exactly when it is regular in `A`
(`IsIntegral.isUnit_includeRight_iff_isLeftRegular`,
`IsIntegral.isUnit_includeRight_iff_isRightRegular`). When `A` is finite over `D`, `V` is a
finite-dimensional `K`-algebra (`Module.Finite.base_change`), of dimension the rank of `A` when
`A` is free (`Module.finrank_baseChange`).

When moreover `A` is finite over an infinite domain `D` with finite quotients, such as the power
series ring `𝔽_q⟦T⟧` over a finite field, a finitely generated `D`-module is torsion exactly when
it is a finite set (`Module.isTorsion_iff_finite`). Then `x` is left regular exactly when the
cyclic module `A ⧸ A x` is finite (`TauCeti.isLeftRegular_iff_finite_quotient`), and right regular
exactly when `A ⧸ x A` is (`TauCeti.isRightRegular_iff_finite_quotient`).

This is the linear algebra behind the algebra `V(G/J) = R(Π) ⊗ Ω(G/J)` of Coates, Fukaya, Kato,
Sujatha and Venjakob: there `D = Ω(Π) ≅ 𝔽_p⟦T⟧` is the Iwasawa algebra of a central open copy `Π`
of `ℤ_p` in a finite-by-`ℤ_p` profinite group `G/J`, and `A = Ω(G/J)` is free of finite rank over
it. The equivalence of left and right regularity is the left-right symmetry of their membership
criteria for the canonical Ore set.

## Main results

* `IsLeftRegular.exists_commute_mul_eq_algebraMap`,
  `IsRightRegular.exists_commute_mul_eq_algebraMap`: a regular integral element divides a nonzero
  element of `D`, by an element commuting with it.
* `IsIntegral.isLeftRegular_iff_exists_mul_eq_algebraMap`,
  `IsIntegral.isRightRegular_iff_exists_mul_eq_algebraMap`: over a domain, with `A` torsion-free,
  these divisibilities characterise regularity.
* `IsIntegral.isLeftRegular_iff_isRightRegular`: left and right regularity agree for integral
  elements.
* `IsIntegral.isLeftRegular_iff_isTorsion_quotient`,
  `IsIntegral.isRightRegular_iff_isTorsion_quotient`: `x` is left regular exactly when `A ⧸ A x` is
  a torsion `D`-module, and right regular exactly when `A ⧸ x A` is.
* `IsIntegral.isUnit_includeRight_iff_isLeftRegular`,
  `IsIntegral.isUnit_includeRight_iff_isRightRegular`: a regular integral element becomes a unit
  of the generic fibre `K ⊗[D] A`, and only a regular one does.
* `TauCeti.isLeftRegular_iff_finite_quotient`, `TauCeti.isRightRegular_iff_finite_quotient`: for
  `A` finite and torsion-free over an infinite domain with finite quotients, `x` is left regular
  exactly when `A ⧸ A x` is finite, and right regular exactly when `A ⧸ x A` is.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The `GL₂` main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2, equation (6) and
  Lemmas 2.1–2.2.
-/

public section

open Polynomial
open scoped TensorProduct

variable {D A : Type*} [CommRing D] [Ring A] [Algebra D A]

namespace TauCeti

/-- The common step of `IsLeftRegular.exists_commute_mul_eq_algebraMap` and
`IsRightRegular.exists_commute_mul_eq_algebraMap`. Write a monic equation of the integral element
`x` as `x ^ k * g(x) = 0` with `g(0) ≠ 0`. If `x ^ k` can be cancelled against the polynomial
`g(x)` in `x`, then `g(x) = 0`, and `g(0) = -(g / X)(x) * x`. -/
private theorem exists_commute_mul_eq_algebraMap_of_cancel [Nontrivial D] {x : A}
    (hx : IsIntegral D x) (hcancel : ∀ (k : ℕ) (y : A), Commute y x → x ^ k * y = 0 → y = 0) :
    ∃ c : D, c ≠ 0 ∧ ∃ a : A, Commute a x ∧ a * x = algebraMap D A c := by
  have hcomm (q : D[X]) : Commute (aeval x q) x := by
    simpa using ((commute_X q).map (aeval x)).symm
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨g, hg⟩ : X ^ f.natTrailingDegree ∣ f :=
    X_pow_dvd_iff.mpr fun _ hd ↦ coeff_eq_zero_of_lt_natTrailingDegree hd
  rw [← aeval_def, hg, map_mul, map_pow, aeval_X] at hfx
  have hgx : aeval x g = 0 := hcancel _ _ (hcomm g) hfx
  refine ⟨g.coeff 0, ?_, -aeval x g.divX, (hcomm _).neg_left, ?_⟩
  · -- The constant coefficient of `g` is the trailing coefficient of `f`, nonzero as `f` is monic.
    have h := congrArg (fun q : D[X] ↦ q.coeff f.natTrailingDegree) hg
    simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h
    rw [← h]
    exact mt trailingCoeff_eq_zero.mp hf.ne_zero
  · have h := congrArg (aeval x) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hgx] at h
    rw [neg_mul, neg_eq_iff_add_eq_zero, h]

end TauCeti

/-- **A left regular integral element divides a nonzero scalar.** If `x ∈ A` is integral over a
nontrivial commutative ring `D` and left regular, there are `c ≠ 0` in `D` and `a ∈ A`
commuting with `x` such that `a * x = c`; hence also `x * a = c`. -/
theorem IsLeftRegular.exists_commute_mul_eq_algebraMap [Nontrivial D] {x : A}
    (hreg : IsLeftRegular x) (hx : IsIntegral D x) :
    ∃ c : D, c ≠ 0 ∧ ∃ a : A, Commute a x ∧ a * x = algebraMap D A c :=
  TauCeti.exists_commute_mul_eq_algebraMap_of_cancel hx fun k _ _ h ↦
    (hreg.pow k) (h.trans (mul_zero _).symm)

/-- **A right regular integral element divides a nonzero scalar.** If `x ∈ A` is integral over a
nontrivial commutative ring `D` and right regular, there are `c ≠ 0` in `D` and `a ∈ A`
commuting with `x` such that `a * x = c`; hence also `x * a = c`. -/
theorem IsRightRegular.exists_commute_mul_eq_algebraMap [Nontrivial D] {x : A}
    (hreg : IsRightRegular x) (hx : IsIntegral D x) :
    ∃ c : D, c ≠ 0 ∧ ∃ a : A, Commute a x ∧ a * x = algebraMap D A c :=
  TauCeti.exists_commute_mul_eq_algebraMap_of_cancel hx fun k _ hy h ↦
    (hreg.pow k) (((hy.pow_right k).eq.trans h).trans (zero_mul _).symm)

namespace IsIntegral

variable [IsDomain D] [Module.IsTorsionFree D A] {x : A}

/-- **Left regularity of an integral element.** Over a domain `D`, with `A` torsion-free over `D`,
an integral element `x` is left regular exactly when some nonzero `c ∈ D` is a left multiple
`a * x` of `x`. -/
theorem isLeftRegular_iff_exists_mul_eq_algebraMap (hx : IsIntegral D x) :
    IsLeftRegular x ↔ ∃ c : D, c ≠ 0 ∧ ∃ a : A, a * x = algebraMap D A c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, a, hax⟩ y z hyz ↦ ?_⟩
  · obtain ⟨c, hc, a, -, hax⟩ := h.exists_commute_mul_eq_algebraMap hx
    exact ⟨c, hc, a, hax⟩
  · refine Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr hc) ?_
    simp only [Algebra.smul_def, ← hax, mul_assoc]
    exact congrArg (a * ·) hyz

/-- **Right regularity of an integral element.** Over a domain `D`, with `A` torsion-free over
`D`, an integral element `x` is right regular exactly when some nonzero `c ∈ D` is a right
multiple `x * a` of `x`. -/
theorem isRightRegular_iff_exists_mul_eq_algebraMap (hx : IsIntegral D x) :
    IsRightRegular x ↔ ∃ c : D, c ≠ 0 ∧ ∃ a : A, x * a = algebraMap D A c := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, a, hxa⟩ y z hyz ↦ ?_⟩
  · obtain ⟨c, hc, a, hcomm, hax⟩ := h.exists_commute_mul_eq_algebraMap hx
    exact ⟨c, hc, a, hcomm.eq ▸ hax⟩
  · refine Module.IsTorsionFree.isSMulRegular (isRegular_iff_ne_zero.mpr hc) ?_
    have h : y * x * a = z * x * a := congrArg (· * a) hyz
    calc c • y = y * (x * a) := by rw [hxa, Algebra.smul_def, Algebra.commutes]
      _ = z * (x * a) := by rw [← mul_assoc, h, mul_assoc]
      _ = c • z := by rw [hxa, Algebra.smul_def, Algebra.commutes]

/-- **Left and right regularity agree** for an element integral over a domain `D`, in an algebra
torsion-free over `D`. -/
theorem isLeftRegular_iff_isRightRegular (hx : IsIntegral D x) :
    IsLeftRegular x ↔ IsRightRegular x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc, a, hcomm, hax⟩ := h.exists_commute_mul_eq_algebraMap hx
    exact hx.isRightRegular_iff_exists_mul_eq_algebraMap.mpr ⟨c, hc, a, hcomm.eq ▸ hax⟩
  · obtain ⟨c, hc, a, -, hax⟩ := h.exists_commute_mul_eq_algebraMap hx
    exact hx.isLeftRegular_iff_exists_mul_eq_algebraMap.mpr ⟨c, hc, a, hax⟩

/-- **Regularity and torsion cyclic modules.** Over a domain `D`, with `A` torsion-free over `D`,
an integral element `x` is left regular exactly when the cyclic left `A`-module `A ⧸ A x` is a
torsion `D`-module. -/
theorem isLeftRegular_iff_isTorsion_quotient (hx : IsIntegral D x) :
    IsLeftRegular x ↔ Module.IsTorsion D (A ⧸ Submodule.span A {x}) := by
  rw [hx.isLeftRegular_iff_exists_mul_eq_algebraMap]
  refine ⟨fun ⟨c, hc, a, hax⟩ m ↦ ?_, fun h ↦ ?_⟩
  · -- `c` kills `A ⧸ A x`, since `c • y = y * c = (y * a) * x`.
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩,
      Submodule.Quotient.smul_mk_eq_zero_span_singleton_iff.mpr ?_⟩
    exact ⟨y * a, by
      rw [Submonoid.mk_smul, smul_eq_mul, mul_assoc, hax, Algebra.smul_def, Algebra.commutes]⟩
  · -- Conversely, a scalar killing the class of `1` is a left multiple of `x`.
    obtain ⟨⟨c, hc⟩, hc1⟩ := @h (Submodule.Quotient.mk 1)
    obtain ⟨a, hax⟩ := Submodule.Quotient.smul_mk_eq_zero_span_singleton_iff.mp hc1
    exact ⟨c, nonZeroDivisors.ne_zero hc, a,
      by rw [← smul_eq_mul, hax, Submonoid.mk_smul, Algebra.algebraMap_eq_smul_one]⟩

/-- **Right regularity and torsion cyclic modules.** Over a domain `D`, with `A` torsion-free over
`D`, an integral element `x` is right regular exactly when the cyclic right `A`-module `A ⧸ x A`
is a torsion `D`-module. -/
theorem isRightRegular_iff_isTorsion_quotient (hx : IsIntegral D x) :
    IsRightRegular x ↔ Module.IsTorsion D (A ⧸ Submodule.span Aᵐᵒᵖ {x}) := by
  rw [hx.isRightRegular_iff_exists_mul_eq_algebraMap]
  refine ⟨fun ⟨c, hc, a, hxa⟩ m ↦ ?_, fun h ↦ ?_⟩
  · -- `c` kills `A ⧸ x A`, since `c • y = c * y = x * (a * y)`.
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩,
      Submodule.Quotient.smul_mk_eq_zero_span_singleton_iff.mpr ?_⟩
    exact ⟨MulOpposite.op (a * y), by
      rw [Submonoid.mk_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, ← mul_assoc, hxa,
        Algebra.smul_def]⟩
  · -- Conversely, a scalar killing the class of `1` is a right multiple of `x`.
    obtain ⟨⟨c, hc⟩, hc1⟩ := @h (Submodule.Quotient.mk 1)
    obtain ⟨a, hxa⟩ := Submodule.Quotient.smul_mk_eq_zero_span_singleton_iff.mp hc1
    exact ⟨c, nonZeroDivisors.ne_zero hc, a.unop,
      by rw [← MulOpposite.smul_eq_mul_unop, hxa, Submonoid.mk_smul,
        Algebra.algebraMap_eq_smul_one]⟩

end IsIntegral

namespace IsIntegral

open Algebra.TensorProduct in
/-- **Units of the generic fibre and left regularity.** Let `K` be a fraction field of `D`, which
makes `D` a domain, and `A` a torsion-free `D`-algebra. An integral element `x` of `A` becomes a
unit of `K ⊗[D] A` exactly when it is left regular in `A`. -/
theorem isUnit_includeRight_iff_isLeftRegular (K : Type*) [Field K] [Algebra D K]
    [IsFractionRing D K] [Module.IsTorsionFree D A] {x : A} (hx : IsIntegral D x) :
    IsUnit (includeRight x : K ⊗[D] A) ↔ IsLeftRegular x := by
  have : IsDomain D :=
    (IsFractionRing.isDomain_iff_isField (R := D) (K := K)).mpr (Field.toIsField K)
  have hinj : Function.Injective (includeRight : A →ₐ[D] K ⊗[D] A) :=
    Module.IsTorsionFree.mk_one_injective_of_isFractionRing K
  refine ⟨fun hu y z hyz ↦ hinj (hu.isRegular.left ?_), fun h ↦ ?_⟩
  · simp only [← map_mul, hyz]
  · -- `a * x = c` with `c ≠ 0`, and `c` becomes a unit of `K`.
    obtain ⟨c, hc, a, hcomm, hax⟩ := h.exists_commute_mul_eq_algebraMap hx
    have hcK : IsUnit (algebraMap D K c) :=
      (map_ne_zero_iff _ (IsFractionRing.injective D K)).mpr hc |>.isUnit
    have hu : IsUnit (includeRight a * includeRight x : K ⊗[D] A) := by
      rw [← map_mul, hax, AlgHom.commutes, IsScalarTower.algebraMap_apply D K]
      exact hcK.map _
    exact ((hcomm.map includeRight).isUnit_mul_iff.mp hu).2

open Algebra.TensorProduct in
/-- **Units of the generic fibre and right regularity.** Let `K` be a fraction field of `D`, which
makes `D` a domain, and `A` a torsion-free `D`-algebra. An integral element `x` of `A` becomes a
unit of `K ⊗[D] A` exactly when it is right regular in `A`. -/
theorem isUnit_includeRight_iff_isRightRegular (K : Type*) [Field K] [Algebra D K]
    [IsFractionRing D K] [Module.IsTorsionFree D A] {x : A} (hx : IsIntegral D x) :
    IsUnit (includeRight x : K ⊗[D] A) ↔ IsRightRegular x := by
  have : IsDomain D :=
    (IsFractionRing.isDomain_iff_isField (R := D) (K := K)).mpr (Field.toIsField K)
  rw [hx.isUnit_includeRight_iff_isLeftRegular K, hx.isLeftRegular_iff_isRightRegular]

end IsIntegral

namespace TauCeti

variable {A : Type*} [Ring A]

/-- **Left regularity and finite cyclic quotients.** Let `A` be finite and torsion-free over an
infinite domain `D` with finite quotients, such as `𝔽_q⟦T⟧`. An element `x` of `A` is left regular
exactly when the cyclic left `A`-module `A ⧸ A x` is finite. -/
theorem isLeftRegular_iff_finite_quotient (D : Type*) [CommRing D] [IsDomain D] [Infinite D]
    [Ring.HasFiniteQuotients D] [Algebra D A] [Module.Finite D A] [Module.IsTorsionFree D A]
    (x : A) : IsLeftRegular x ↔ Finite (A ⧸ Submodule.span A {x}) := by
  rw [(IsIntegral.of_finite D x).isLeftRegular_iff_isTorsion_quotient, Module.isTorsion_iff_finite]

/-- **Right regularity and finite cyclic quotients.** Let `A` be finite and torsion-free over an
infinite domain `D` with finite quotients, such as `𝔽_q⟦T⟧`. An element `x` of `A` is right
regular exactly when the cyclic right `A`-module `A ⧸ x A` is finite. -/
theorem isRightRegular_iff_finite_quotient (D : Type*) [CommRing D] [IsDomain D] [Infinite D]
    [Ring.HasFiniteQuotients D] [Algebra D A] [Module.Finite D A] [Module.IsTorsionFree D A]
    (x : A) : IsRightRegular x ↔ Finite (A ⧸ Submodule.span Aᵐᵒᵖ {x}) := by
  rw [(IsIntegral.of_finite D x).isRightRegular_iff_isTorsion_quotient, Module.isTorsion_iff_finite]

end TauCeti

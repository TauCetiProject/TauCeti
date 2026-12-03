/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities

/-!
# Local factorization and separation of roots for standard étale pairs

Let `P = (f, g)` be a `StandardEtalePair` over a commutative ring `R`, and let `S` be an
`R`-algebra with a prime ideal `m`. Suppose `y ∈ S` is a root of `f`, `x ∈ S` is congruent to `y`
modulo `m`, and `g` does not vanish modulo `m` at `y` or at `x`. By the binomial expansion of `f`
at `x`, `f(x) = r * (x - y)` with `r ≡ f'(x) (mod m)`, and the standard étale relation
`f' * p₁ + f * p₂ = g ^ n` forces `r ∉ m` (`StandardEtalePair.exists_notMem_aeval_f_eq_mul_sub`).

Consequently, on a principal open neighbourhood `D(a)` of `m` (`a ∉ m`), `g(y)` and `g(x)` are
units and `f(x)` is associated to `x - y` (`StandardEtalePair.exists_notMem_associated_aeval_f`,
`StandardEtalePair.exists_notMem_hasMap_and_associated`). If `x` is also a root of `f`, then `x`
and `y` agree on a principal open neighbourhood of `m`
(`StandardEtalePair.exists_notMem_mul_sub_eq_zero`) and in `Localization.AtPrime m`
(`StandardEtalePair.algebraMap_localization_eq_of_aeval_f_eq_zero`). Over a local ring `S`, these
yield global statements modulo `IsLocalRing.maximalIdeal S`
(`StandardEtalePair.associated_aeval_f_of_sub_mem_maximalIdeal`,
`StandardEtalePair.eq_of_aeval_f_eq_zero_of_sub_mem_maximalIdeal`).

## References

* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE) (standard étale algebras).
* Mathlib's `Mathlib.RingTheory.Etale.StandardEtale`, for `StandardEtalePair` and `HasMap`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`exists_eq_add_mul_and_sub_derivative_mem`,
`exists_notMem_of_rootPairs`).
-/

public section

namespace StandardEtalePair

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Near a prime ideal `m` of an `R`-algebra `S`, if `y` is a root of `P.f`, `x - y ∈ m`, and
`P.g` lies outside `m` at `y` or at `x`, then `P.f(x) = r * (x - y)` for some `r ∉ m` with
`r - P.f'(x) ∈ m`. -/
theorem exists_notMem_aeval_f_eq_mul_sub (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, Polynomial.aeval x P.f = r * (x - y) ∧
      r - Polynomial.aeval x P.f.derivative ∈ m := by
  obtain ⟨k, hk⟩ := (P.f.map (algebraMap R S)).binomExpansion x (y - x)
  rw [add_sub_cancel, Polynomial.eval_map_algebraMap, hy, Polynomial.eval_map_algebraMap,
    Polynomial.derivative_map, Polynomial.eval_map_algebraMap] at hk
  refine ⟨Polynomial.aeval x P.f.derivative - k * (x - y), fun hr ↦ ?_,
    by linear_combination -hk, by simpa using m.neg_mem (m.mul_mem_left k hxy)⟩
  have hgx : Polynomial.aeval x P.g ∉ m := hg.elim (fun hgy hgx ↦ hgy <| by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact (m.sub_mem_iff_right hgx).mp (hc ▸ m.mul_mem_right c hxy)) id
  obtain ⟨p₁, p₂, n, hcond⟩ := P.cond
  have hderiv : Polynomial.aeval x P.f.derivative ∈ m := by
    simpa using m.add_mem hr (m.mul_mem_left k hxy)
  have hf : Polynomial.aeval x P.f ∈ m := by
    have heq : Polynomial.aeval x P.f =
        (Polynomial.aeval x P.f.derivative - k * (x - y)) * (x - y) := by linear_combination -hk
    exact heq ▸ m.mul_mem_left _ hxy
  apply hgx
  refine Ideal.IsPrime.mem_of_pow_mem inferInstance n ?_
  rw [← map_pow, ← hcond, map_add, map_mul, map_mul]
  exact m.add_mem (m.mul_mem_right _ hderiv) (m.mul_mem_right _ hf)

/-- Near a prime ideal `m` of an `R`-algebra `S`, if `y` is a root of `P.f`, `x - y ∈ m`, and
`P.g` lies outside `m` at `y` or at `x`, then there is `a ∉ m` such that along every ring
homomorphism `φ` inverting `a`, `φ (P.g(y))` and `φ (P.g(x))` are units and `φ (P.f(x))` is
associated to `φ x - φ y`. -/
theorem exists_notMem_associated_aeval_f (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] (φ : S →+* T), IsUnit (φ a) →
      IsUnit (φ (Polynomial.aeval y P.g)) ∧ IsUnit (φ (Polynomial.aeval x P.g)) ∧
        Associated (φ (Polynomial.aeval x P.f)) (φ x - φ y) := by
  obtain ⟨r, hr_notMem, hr_eq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  have hg_sub : Polynomial.aeval x P.g - Polynomial.aeval y P.g ∈ m := by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.g.map (algebraMap R S))
    rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hc
    exact hc ▸ m.mul_mem_right c hxy
  obtain ⟨hgy, hgx⟩ : Polynomial.aeval y P.g ∉ m ∧ Polynomial.aeval x P.g ∉ m := hg.elim
    (fun h ↦ ⟨h, fun h' ↦ h ((m.sub_mem_iff_right h').mp hg_sub)⟩)
    (fun h ↦ ⟨fun h' ↦ h ((m.sub_mem_iff_left h').mp hg_sub), h⟩)
  refine ⟨Polynomial.aeval y P.g * Polynomial.aeval x P.g * r,
    Ideal.IsPrime.mul_notMem inferInstance
      (Ideal.IsPrime.mul_notMem inferInstance hgy hgx) hr_notMem, fun φ ha ↦ ?_⟩
  simp only [map_mul, IsUnit.mul_iff] at ha
  obtain ⟨⟨huy, hux⟩, hur⟩ := ha
  refine ⟨huy, hux, ?_⟩
  rw [hr_eq, map_mul, map_sub]
  exact associated_unit_mul_left (φ x - φ y) (φ r) hur

/-- `R`-algebra version of `StandardEtalePair.exists_notMem_associated_aeval_f`: along every
`R`-algebra homomorphism `φ` inverting `a`, `φ y` gives a map out of `P.Ring`, `P.g(φ x)` is a
unit, and `P.f(φ x)` is associated to `φ x - φ y`. -/
theorem exists_notMem_hasMap_and_associated (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ a ∉ m, ∀ {T : Type*} [CommRing T] [Algebra R T] (φ : S →ₐ[R] T), IsUnit (φ a) →
      P.HasMap (φ y) ∧ IsUnit (Polynomial.aeval (φ x) P.g) ∧
        Associated (Polynomial.aeval (φ x) P.f) (φ x - φ y) := by
  obtain ⟨a, ha, h⟩ := P.exists_notMem_associated_aeval_f hy hxy hg
  refine ⟨a, ha, fun φ hφ ↦ ?_⟩
  obtain ⟨huy, hux, hassoc⟩ := h φ.toRingHom hφ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [Polynomial.aeval_algHom_apply] using congrArg φ hy
  · simpa [Polynomial.aeval_algHom_apply] using huy
  · simpa [Polynomial.aeval_algHom_apply] using hux
  · simpa [Polynomial.aeval_algHom_apply] using hassoc

/-- Two roots of `P.f` congruent modulo a prime ideal `m`, with `P.g ∉ m` at one of them, are
annihilated by an element outside `m`. -/
theorem exists_notMem_mul_sub_eq_zero (P : StandardEtalePair R) {m : Ideal S} [m.IsPrime]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hx : Polynomial.aeval x P.f = 0)
    (hxy : x - y ∈ m) (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    ∃ r ∉ m, r * (x - y) = 0 := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy hg
  exact ⟨r, hr, heq.symm.trans hx⟩

/-- Two roots of `P.f` congruent modulo a prime ideal `m`, with `P.g ∉ m` at one of them, become
equal in the localization `Localization.AtPrime m`. -/
theorem algebraMap_localization_eq_of_aeval_f_eq_zero (P : StandardEtalePair R)
    {m : Ideal S} [m.IsPrime] {x y : S} (hy : Polynomial.aeval y P.f = 0)
    (hx : Polynomial.aeval x P.f = 0) (hxy : x - y ∈ m)
    (hg : Polynomial.aeval y P.g ∉ m ∨ Polynomial.aeval x P.g ∉ m) :
    algebraMap S (Localization.AtPrime m) x = algebraMap S (Localization.AtPrime m) y := by
  obtain ⟨r, hr, hmul⟩ := P.exists_notMem_mul_sub_eq_zero hy hx hxy hg
  exact (IsLocalization.eq_iff_exists m.primeCompl _).mpr
    ⟨⟨r, hr⟩, by simpa [mul_sub, sub_eq_zero] using hmul⟩

/-- Over a local ring `S`, if `y` is a root of `P.f`, `x - y` lies in the maximal ideal, and
`P.g` is a unit at `y` or at `x`, then `P.f(x)` is associated to `x - y`. -/
theorem associated_aeval_f_of_sub_mem_maximalIdeal (P : StandardEtalePair R) [IsLocalRing S]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hxy : x - y ∈ IsLocalRing.maximalIdeal S)
    (hg : IsUnit (Polynomial.aeval y P.g) ∨ IsUnit (Polynomial.aeval x P.g)) :
    Associated (Polynomial.aeval x P.f) (x - y) := by
  obtain ⟨r, hr, heq, -⟩ := P.exists_notMem_aeval_f_eq_mul_sub hy hxy
    (hg.imp (IsLocalRing.notMem_maximalIdeal.mpr ·) (IsLocalRing.notMem_maximalIdeal.mpr ·))
  rw [heq]
  exact associated_unit_mul_left (x - y) r (IsLocalRing.notMem_maximalIdeal.mp hr)

/-- Over a local ring `S`, two roots of `P.f` congruent modulo the maximal ideal, with `P.g` a
unit at one of them, are equal. -/
theorem eq_of_aeval_f_eq_zero_of_sub_mem_maximalIdeal (P : StandardEtalePair R) [IsLocalRing S]
    {x y : S} (hy : Polynomial.aeval y P.f = 0) (hx : Polynomial.aeval x P.f = 0)
    (hxy : x - y ∈ IsLocalRing.maximalIdeal S)
    (hg : IsUnit (Polynomial.aeval y P.g) ∨ IsUnit (Polynomial.aeval x P.g)) :
    x = y := by
  obtain ⟨r, hr, hmul⟩ := P.exists_notMem_mul_sub_eq_zero hy hx hxy
    (hg.imp (IsLocalRing.notMem_maximalIdeal.mpr ·) (IsLocalRing.notMem_maximalIdeal.mpr ·))
  exact sub_eq_zero.mp (((IsLocalRing.notMem_maximalIdeal.mp hr).mul_right_eq_zero).mp hmul)

end StandardEtalePair
